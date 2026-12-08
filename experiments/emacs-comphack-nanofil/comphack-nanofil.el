;;; comphack-nanofil.el --- Comphack's LIMPLE as nanofil IR -*- lexical-binding: t -*-

;; Author: mbrock
;; Package-Requires: ((emacs "28.1"))

;;; Commentary:

;; Comphack turns LIMPLE into C, and a C compiler turns that into an ELN.
;; This file turns the same LIMPLE into nanofil's IR instead, so nanofil's
;; backend makes the ELN without any C frontend.  It keeps everything else
;; of Comphack: the LIMPLE extraction, the anonymous function names, the
;; relocation tables, the freloc link table's layout and the data blobs,
;; so the loader in comp.c sees the same symbols either way.
;;
;; Frame slots are 8-byte stack objects, as the C frontend makes them from
;; Comphack's locals; nanofil's promotion turns them into registers except
;; in functions with a handler, whose setjmp keeps them in memory.
;;
;; Main entry point:
;;   (comphack-nanofil-module MINIMAL)   ; IR text
;;   (comphack-nanofil-compile-minimal-to-eln MINIMAL ELN)

;;; Code:

(require 'cl-lib)
(require 'map)
(require 'subr-x)
(require 'comp)
(require 'comphack)
(require 'comphack-codegen)

(defvar comphack-nanofil-backend (or (getenv "NANOFIL_BACKEND") "nanofil-backend")
  "The `nanofil-backend' program, used when libnanofil is not loaded.")

(defvar comphack-nanofil-as (or (getenv "NANOFIL_AS") "as")
  "GNU as, which assembles the backend's output.")

(defvar comphack-nanofil-command "compile-allocated"
  "The backend command: compile, compile-promoted or compile-allocated.")

(defvar comphack-nanofil-keep-ir nil
  "When a directory, copy each unit's IR text there.")

;;; Emission state, bound per function.

(defvar cnf--n 0)
(defvar cnf--label nil "The IR block being written, or nil after a jump.")
(defvar cnf--insns nil "The current block's instructions, last first.")
(defvar cnf--blocks nil "The function's finished blocks, last first.")
(defvar cnf--entry nil "Allocations for the entry block, last first.")
(defvar cnf--slots nil "Frame slot -> the temp holding its address.")
(defvar cnf--fn nil "The temp holding the freloc link table.")
(defvar cnf--fixed nil)
(defvar cnf--args-slot nil)
(defvar cnf--argv nil "The temp of the function's shared argument array.")
(defvar cnf--argv-size 0)
(defvar cnf--phis nil "Predecessor block -> its phi copies, in order.")
(defvar cnf--bb nil "The LIMPLE block being translated.")

;;; Unit state.

(defvar cnf--consts nil "The header constants of `comp--header-constants'.")
(defvar cnf--table nil "Freloc field name -> (OFFSET . ARITY-OR-PROTOTYPE).")
(defvar cnf--handler nil "The offsets of `comp--handler-struct-offsets'.")

(defun cnf--k (key) (plist-get cnf--consts key))

;;; Text.

(defun cnf--atom (x)
  "X as a quoted Prolog atom."
  (let ((s (if (symbolp x) (symbol-name x) (format "%s" x))))
    (concat "'" (replace-regexp-in-string "['\\\\]" (lambda (m) (concat "\\" m)) s t t)
            "'")))

(defun cnf--c (n) (format "const(%d)" n))
(defun cnf--tmp () (format "tmp(v%d)" (cl-incf cnf--n)))
(defun cnf--new-label () (format "nfL%d" (cl-incf cnf--n)))
(defun cnf--emit (s) (push s cnf--insns))

(defun cnf--let (class op args)
  (let ((d (cnf--tmp)))
    (cnf--emit (format "let(%s, %s, %s, [%s])" d class op (string-join args ", ")))
    d))

(defun cnf--start (label) (setq cnf--label label cnf--insns nil))

(defun cnf--end (jump)
  (push (format "    block(%s, [], [\n%s\n    ], %s)"
                (cnf--atom cnf--label)
                (mapconcat (lambda (i) (concat "        " i)) (reverse cnf--insns) ",\n")
                jump)
        cnf--blocks)
  (setq cnf--label nil cnf--insns nil))

(defun cnf--goto (l) (format "goto(%s)" (cnf--atom l)))
(defun cnf--branch (c a b) (format "branch(%s, %s, %s)" c (cnf--atom a) (cnf--atom b)))

;;; Memory, slots and constants.

(defun cnf--load (addr &optional class)
  (let ((k (or class "p")))
    (cnf--let (if (member k '("uw" "sw")) "w" k) (format "load(%s)" k) (list addr))))

(defun cnf--store (val addr &optional width)
  (cnf--emit (format "store(%s, %s, %s)" (or width "p") val addr)))

(defun cnf--add (p off) (cnf--let "p" "add" (list p (cnf--c off))))
(defun cnf--global (name) (cnf--let "p" "copy" (list (format "global(%s)" (cnf--atom name)))))
(defun cnf--int (op) (cnf--let "l" "ptoi" (list op)))

(defun cnf--slot (s)
  "The temp holding the address of frame slot S, allocated on first use."
  (or (gethash s cnf--slots)
      (let ((d (cnf--tmp)))
        (push (format "let(%s, p, alloc(8), [const(8)])" d) cnf--entry)
        (puthash s d cnf--slots))))

(defun cnf--slot-of (mvar)
  (pcase mvar
    ((pred integerp) mvar)
    ('scratch 'scratch)
    (`(mvar . ,plist) (plist-get plist :slot))))

(defun cnf--operand (mvar)
  "The value of MVAR, a frame slot or an immediate."
  (let ((s (cnf--slot-of mvar)))
    (if s
        (cnf--load (cnf--slot s))
      (cnf--imm (if (eq (car-safe mvar) 'mvar) (plist-get (cdr mvar) :val) mvar)))))

(defun cnf--set (dst val)
  (when (and dst val)
    (cnf--store val (cnf--slot (cnf--slot-of dst)))))

(defun cnf--fixnum (n) (cnf--c (+ (* n (ash 1 (cnf--k :inttypebits))) (cnf--k :lisp-int0))))

(defun cnf--reloc (array idx)
  (cnf--load (cnf--add (cnf--global array) (* 8 idx))))

(defun cnf--imm (val)
  "The IR value of the immediate VAL, as `compc-immediate-to-c' finds it."
  (cond
   ((null val) (cnf--c (cnf--k :qnil)))
   ((eq val t) (cnf--c (cnf--k :qt)))
   ((eq (car-safe val) 'direct-call) (cnf--direct-call (cadr val) (cddr val) t))
   (t
    (let ((bare (comphack--strip-positions val)) idx)
      (cond
       ((and compc--d-default-idx (setq idx (gethash bare compc--d-default-idx)))
        (cnf--reloc "d_reloc" idx))
       ((and compc--d-impure-idx (setq idx (gethash bare compc--d-impure-idx)))
        (cnf--reloc "d_reloc_imp" idx))
       ((and compc--d-ephemeral-idx (setq idx (gethash bare compc--d-ephemeral-idx)))
        (cnf--reloc "d_reloc_eph" idx))
       ((integerp bare) (cnf--fixnum bare))
       ;; The C path's intern_c_string is a stub that gives nil.
       ((symbolp bare) (cnf--c (cnf--k :qnil)))
       (t (error "Immediate not found in any reloc idx: %S" val)))))))

;;; Calls.

(defun cnf--build-table ()
  "Map each freloc field to its byte offset and its arity or prototype.
The table is the helpers, then `comp-subr-list', one pointer each, as
`compc-generate-freloc-struct' lays it out."
  (let ((h (make-hash-table :test #'equal)) (i 0))
    (dolist (sym (compc--runtime-helper-symbols))
      (puthash (symbol-name sym)
               (cons (* 8 i) (or (alist-get sym compc--helper-prototypes)
                                 (error "Missing helper prototype for %s" sym)))
               h)
      (cl-incf i))
    (dolist (subr comp-subr-list)
      (let ((name (subr-name subr)))
        (unless (gethash name h)
          (puthash name (cons (* 8 i) (subr-arity subr)) h)))
      (cl-incf i))
    h))

(defun cnf--ctype-class (ctype)
  (pcase (string-trim ctype)
    ("void" nil)
    ((or "int" "bool") "w")
    (_ "p")))

(defun cnf--call (ret callee args)
  "Call CALLEE with ARGS, (CLASS . VALUE) pairs; its result of class RET."
  (let ((d (and ret (cnf--tmp))))
    (cnf--emit (format "call(%s, %s, [%s])"
                       (if d (format "result(%s, %s)" d ret) "void")
                       callee
                       (mapconcat (lambda (a) (format "arg(%s, %s)" (car a) (cdr a)))
                                  args ", ")))
    d))

(defun cnf--argv-of (ops)
  "Store OPS in the function's argument array and return the array."
  (if (null ops)
      (cnf--c 0)
    (setq cnf--argv-size (max cnf--argv-size (length ops)))
    (let ((i 0))
      (dolist (o ops)
        (cnf--store o (if (zerop i) cnf--argv (cnf--add cnf--argv (* 8 i))))
        (cl-incf i)))
    cnf--argv))

(defun cnf--field (name)
  (let ((entry (or (gethash name cnf--table)
                   (error "No freloc entry for %s" name))))
    (cons (cnf--load (cnf--add cnf--fn (car entry))) (cdr entry))))

(defun cnf--freloc-call (func-name ops)
  "Call the primitive or helper FUNC-NAME through the freloc link table.
OPS are the argument values.  Return the result, or nil for a void helper."
  (let* ((name (compc--canonicalize-func-name func-name))
         (ops (if (and (equal name "set_internal") (= (length ops) 2))
                  (append ops (list (cnf--c (cnf--k :qnil)) (cnf--c 0)))
                ops))
         (field (cnf--field name))
         (f (car field))
         (spec (cdr field)))
    (if (stringp (car spec))
        ;; A runtime helper, typed by its prototype.
        (let* ((params (split-string (substring (cadr spec) 1 -1) "," t " "))
               (classes (delq nil (mapcar #'cnf--ctype-class params))))
          (unless (= (length classes) (length ops))
            (error "Helper %s takes %d arguments, given %d"
                   name (length classes) (length ops)))
          (cnf--call (cnf--ctype-class (car spec)) f (cl-mapcar #'cons classes ops)))
      (let ((max (cdr spec)) (n (length ops)))
        (cond
         ((and (numberp max) (= n max))
          (cnf--call "p" f (mapcar (lambda (o) (cons "p" o)) ops)))
         ((memq max '(many unevalled))
          (cnf--call "p" f (list (cons "l" (cnf--c n)) (cons "p" (cnf--argv-of ops)))))
         (t (error "Primitive %s of arity %S called with %d arguments" name spec n)))))))

(defun cnf--direct-call (c-name args value)
  "Call the unit's function C-NAME with ARGS, fixed arity.
Return its value when VALUE is non-nil."
  (let ((ops (mapcar #'cnf--operand args)))
    (cnf--call (and value "p")
               (format "global(%s)" (cnf--atom (compc--mapped-c-name c-name)))
               (mapcar (lambda (o) (cons "p" o)) ops))))

(defun cnf--direct-callref (c-name args)
  (let ((ops (mapcar #'cnf--operand args)))
    (cnf--call "p"
               (format "global(%s)" (cnf--atom (compc--mapped-c-name
                                               (if (symbolp c-name) (symbol-name c-name)
                                                 (format "%s" c-name)))))
               (list (cons "l" (cnf--c (length ops)))
                     (cons "p" (cnf--argv-of ops))))))

(defun cnf--fix-register (args)
  "ARGS of comp--register-subr, its max cleared for an ARGS_MANY function."
  (let* ((val (lambda (a) (and (listp a) (eq (car a) 'mvar) (plist-get (cdr a) :val))))
         (fun-sym (compc--name->symbol (funcall val (nth 0 args))))
         (min-val (funcall val (nth 2 args)))
         (max-val (funcall val (nth 3 args)))
         (needs-many (or (and fun-sym (gethash fun-sym compc--args-many-functions))
                         (and (integerp max-val) (> max-val 8)))))
    (if (and needs-many (not (consp min-val)))
        (let ((copy (copy-sequence args)))
          (setf (nth 3 copy) '(mvar :val nil))
          copy)
      args)))

;;; Inline primitives, as `compc--emit-optimized-call'.

(defun cnf--tag-test (i tag mask)
  (let* ((s (cnf--let "l" "sub" (list i (cnf--c tag))))
         (a (cnf--let "l" "and" (list s (cnf--c mask)))))
    (cnf--let "w" "cmp(eq, l)" (list a (cnf--c 0)))))

(defun cnf--fixnump (i)
  (cnf--tag-test i (cnf--k :lisp-int0) (1- (ash 1 (cnf--k :inttypebits)))))

(defun cnf--consp (i)
  (cnf--tag-test i (cnf--k :lisp-cons) (1- (ash 1 (cnf--k :gctypebits)))))

(defun cnf--bool (c)
  (cnf--let "p" "itop"
            (list (cnf--let "l" "select" (list c (cnf--c (cnf--k :qt)) (cnf--c (cnf--k :qnil)))))))

(defun cnf--diamond (c fast slow dst)
  "Branch on C to FAST or SLOW, each a function giving DST's value."
  (let ((lf (cnf--new-label)) (ls (cnf--new-label)) (lj (cnf--new-label)))
    (cnf--end (cnf--branch c lf ls))
    (cnf--start lf) (cnf--set dst (funcall fast)) (cnf--end (cnf--goto lj))
    (cnf--start ls) (cnf--set dst (funcall slow)) (cnf--end (cnf--goto lj))
    (cnf--start lj)))

(defun cnf--cons-field (cell offset)
  (cnf--add cell (- offset (cnf--k :lisp-cons))))

(defun cnf--optimized (fname args dst)
  "Emit FNAME inline when Comphack's C path does; return non-nil if so."
  (let ((arg1 (car args)) (arg2 (cadr args)))
    (cl-flet ((sure (mvar type) (compc--mvar-has-type mvar type)))
      (pcase fname
        ((or "add1" "sub1")
         (let* ((tmp (cnf--operand arg1)) (i (cnf--int tmp))
                (limit (if (equal fname "add1") (cnf--k :most-positive-fixnum)
                         (cnf--k :most-negative-fixnum)))
                (ne (cnf--let "w" "cmp(ne, l)"
                              (list i (cnf--c (+ (* limit 4) (cnf--k :lisp-int0))))))
                (c (if (sure arg1 'fixnum) ne
                     (cnf--let "w" "and" (list (cnf--fixnump i) ne)))))
           (cnf--diamond c
                         (lambda () (cnf--let "p" "itop"
                                              (list (cnf--let "l" "add"
                                                              (list i (cnf--c (if (equal fname "add1") 4 -4)))))))
                         (lambda () (cnf--freloc-call fname (list tmp)))
                         dst)
           t))
        ("negate"
         (let* ((tmp (cnf--operand arg1)) (i (cnf--int tmp))
                (ne (cnf--let "w" "cmp(ne, l)"
                              (list i (cnf--c (+ (* (cnf--k :most-negative-fixnum) 4)
                                                 (cnf--k :lisp-int0))))))
                (c (if (sure arg1 'fixnum) ne
                     (cnf--let "w" "and" (list (cnf--fixnump i) ne)))))
           ;; -(x) as a fixnum is (2 * LISP_INT0) - i.
           (cnf--diamond c
                         (lambda () (cnf--let "p" "itop"
                                              (list (cnf--let "l" "sub"
                                                              (list (cnf--c (* 2 (cnf--k :lisp-int0))) i)))))
                         (lambda () (cnf--freloc-call "-" (list tmp)))
                         dst)
           t))
        ("consp"
         (cnf--set dst (if (sure arg1 'cons) (cnf--c (cnf--k :qt))
                         (cnf--bool (cnf--consp (cnf--int (cnf--operand arg1))))))
         t)
        ((or "numberp" "integerp")
         (if (sure arg1 'fixnum)
             (cnf--set dst (cnf--c (cnf--k :qt)))
           (let ((tmp (cnf--operand arg1)))
             (cnf--diamond (cnf--fixnump (cnf--int tmp))
                           (lambda () (cnf--c (cnf--k :qt)))
                           (lambda () (cnf--freloc-call fname (list tmp)))
                           dst)))
         t)
        ((or "car" "cdr")
         (let* ((tmp (cnf--operand arg1))
                (off (cnf--k (if (equal fname "car") :cons-car-offset :cons-cdr-offset)))
                (fast (lambda () (cnf--load (cnf--cons-field tmp off)))))
           (if (sure arg1 'cons)
               (cnf--set dst (funcall fast))
             (cnf--diamond (cnf--consp (cnf--int tmp)) fast
                           (lambda () (cnf--freloc-call fname (list tmp)))
                           dst))
           t))
        ((or "setcar" "setcdr")
         (let* ((cell (cnf--operand arg1)) (new (cnf--operand arg2))
                (off (cnf--k (if (equal fname "setcar") :cons-car-offset :cons-cdr-offset)))
                (fast
                 (lambda ()
                   (let* ((ptr (cnf--cons-field cell 0))
                          (base (cnf--load (cnf--load (cnf--global "pure_reloc"))))
                          (delta (cnf--let "l" "sub" (list (cnf--int ptr) (cnf--int base))))
                          (pure (cnf--let "w" "cmp(ule, l)" (list delta (cnf--c (cnf--k :pure-size)))))
                          (lp (cnf--new-label)) (ls (cnf--new-label)))
                     (cnf--end (cnf--branch pure lp ls))
                     (cnf--start lp)
                     (cnf--freloc-call "pure_write_error" (list cell))
                     (cnf--end (cnf--goto ls))
                     (cnf--start ls)
                     (cnf--store new (cnf--cons-field cell off))
                     new))))
           (if (sure arg1 'cons)
               (cnf--set dst (funcall fast))
             (cnf--diamond (cnf--consp (cnf--int cell)) fast
                           (lambda () (cnf--freloc-call fname (list cell new)))
                           dst))
           t))
        ("comp-maybe-gc-or-quit"
         (let* ((g (cnf--global "comphack_nanofil_quitcounter"))
                (c (cnf--let "w" "add" (list (cnf--load g "uw") (cnf--c 1))))
                (lq (cnf--new-label)) (lj (cnf--new-label)))
           (cnf--store c g "w")
           (cnf--end (cnf--branch (cnf--let "w" "shr" (list c (cnf--c 9))) lq lj))
           (cnf--start lq)
           (cnf--store (cnf--c 0) (cnf--global "comphack_nanofil_quitcounter") "w")
           (cnf--freloc-call "maybe_gc" nil)
           (cnf--freloc-call "maybe_quit" nil)
           (cnf--end (cnf--goto lj))
           (cnf--start lj)
           (cnf--set dst (cnf--c (cnf--k :qnil)))
           t))
        (_ nil)))))

;;; Handlers.

(defun cnf--handlerlist-addr ()
  (let* ((reloc (cnf--load (cnf--global "current_thread_reloc")))
         (thread (cnf--load reloc)))
    (cnf--add thread (nth 3 cnf--handler))))

;;; Instructions.

(defun cnf--phi-map (blocks)
  "Map each predecessor's name to the copies its successors' phis need."
  (let ((map (make-hash-table :test #'equal)))
    (dolist (block blocks map)
      (dolist (insn (plist-get block :insns))
        (when (eq (car-safe insn) 'phi)
          (let ((dst (nth 1 insn)))
            (dolist (arg (cddr insn))
              (let ((val (car arg)) (pred (cadr arg)))
                (unless (equal (compc-mvar-to-c dst) (compc-mvar-to-c val))
                  (push (cons dst val) (gethash pred map)))))))))))

(defun cnf--phi-copies ()
  (dolist (copy (reverse (gethash cnf--bb cnf--phis)))
    (cnf--set (car copy) (cnf--operand (cdr copy)))))

(defun cnf--cmp-val (cmp)
  (cond ((null cmp) nil)
        ((comp-mvar-p cmp) (comp-mvar-const cmp))
        ((and (listp cmp) (eq (car cmp) 'mvar)) (plist-get (cdr cmp) :val))
        (t cmp)))

(defun cnf--do-call (func args dst)
  (let ((fname (if (symbolp func) (symbol-name func) (format "%s" func))))
    (unless (cnf--optimized fname args dst)
      (when (equal fname "comp--register-subr")
        (setq args (cnf--fix-register args)))
      (let ((r (cnf--freloc-call fname (mapcar #'cnf--operand args))))
        (when dst (cnf--set dst (or r (cnf--c (cnf--k :qnil)))))))))

(defun cnf--insn (insn)
  (unless cnf--label (cnf--start (cnf--new-label)))
  (pcase insn
    (`(comment . ,_) nil)
    (`(phi . ,_) nil)
    (`(assume . ,_) nil)
    (`(setimm ,dst ,val) (cnf--set dst (cnf--imm val)))
    (`(set ,dst (,(or 'callref 'call) ,func . ,args)) (cnf--do-call func args dst))
    (`(set ,dst (direct-callref ,c-name . ,args))
     (cnf--set dst (cnf--direct-callref c-name args)))
    (`(set ,dst ,src) (cnf--set dst (cnf--operand src)))
    (`(,(or 'callref 'call) ,func . ,args) (cnf--do-call func args nil))
    (`(direct-callref ,c-name . ,args) (cnf--direct-callref c-name args))
    (`(direct-call ,c-name . ,args) (cnf--direct-call c-name args nil))
    (`(return ,val)
     (cnf--phi-copies)
     (cnf--end (format "ret(%s)" (cnf--operand val))))
    (`(jump ,label)
     (cnf--phi-copies)
     (cnf--end (cnf--goto label)))
    (`(cond-jump ,test ,cmp ,true-bb ,false-bb)
     (cnf--phi-copies)
     (let* ((cmp-val (cnf--cmp-val cmp))
            (v (cnf--operand test))
            (c (if (null cmp-val)
                   (cnf--let "w" "cmp(eq, l)" (list (cnf--int v) (cnf--c (cnf--k :qnil))))
                 ;; Lisp `eq', as the C path calls it.
                 (let ((r (cnf--freloc-call "eq" (list v (cnf--imm cmp-val)))))
                   (cnf--let "w" "cmp(ne, l)" (list (cnf--int r) (cnf--c (cnf--k :qnil))))))))
       (cnf--end (cnf--branch c true-bb false-bb))))
    (`(set-par-to-local ,dst ,n)
     (when cnf--fixed (cnf--set dst (format "tmp(a%d)" n))))
    (`(set-args-to-local ,dst)
     (cnf--set dst (cnf--load (cnf--load cnf--args-slot))))
    (`(inc-args)
     (unless cnf--fixed
       (cnf--store (cnf--add (cnf--load cnf--args-slot) 8) cnf--args-slot)))
    (`(set-rest-args-to-local ,dst)
     (let* ((slot (cnf--slot-of dst))
            (n (cnf--let "l" "sub" (list "tmp(nargs)" (cnf--c slot))))
            (f (car (cnf--field "list"))))
       (cnf--set dst (cnf--call "p" f (list (cons "l" n)
                                            (cons "p" (cnf--load cnf--args-slot)))))))
    (`(cond-jump-narg-leq ,n ,true-bb ,false-bb)
     (cnf--phi-copies)
     (cnf--end (cnf--branch (cnf--let "w" "cmp(sle, l)" (list "tmp(nargs)" (cnf--c n)))
                            true-bb false-bb)))
    (`(unreachable) (cnf--end "unreachable"))
    (`(push-handler ,type ,handler-num ,handler-bb ,guarded-bb)
     (cnf--phi-copies)
     (let* ((h (cnf--freloc-call "push_handler"
                                 (list (cnf--operand handler-num)
                                       (cnf--c (if (eq type 'condition-case) 1 0)))))
            (r (cnf--let "w" "setjmp('_setjmp')"
                         (list (cnf--add h (nth 2 cnf--handler)) (cnf--c 0))))
            (c (cnf--let "w" "cmp(eq, w)" (list r (cnf--c 0)))))
       (cnf--end (cnf--branch c guarded-bb handler-bb))))
    (`(pop-handler)
     (let* ((addr (cnf--handlerlist-addr))
            (h (cnf--load addr)))
       (cnf--store (cnf--load (cnf--add h (nth 1 cnf--handler))) addr)))
    (`(fetch-handler ,dst)
     (let* ((addr (cnf--handlerlist-addr))
            (h (cnf--load addr)))
       (cnf--store (cnf--load (cnf--add h (nth 1 cnf--handler))) addr)
       (cnf--set dst (cnf--load (cnf--add h (nth 0 cnf--handler))))))
    (_ (error "Unknown instruction: %S" insn))))

;;; Functions.

(defun cnf--func (func)
  "The IR text of FUNC, one `func/5' clause."
  (pcase-let* (((map :c-name :blocks) func)
               (name (compc--mapped-c-name c-name))
               (info (compc--function-arity-info func))
               (max-args (plist-get info :max))
               (fixed (and (numberp max-args) (<= max-args 8)
                           (not (plist-get info :rest)))))
    (let* ((cnf--n 0) (cnf--blocks nil) (cnf--entry nil) (cnf--insns nil)
           (cnf--label nil) (cnf--slots (make-hash-table :test #'eql))
           (cnf--fixed fixed) (cnf--args-slot nil)
           (cnf--fn (cnf--tmp)) (cnf--argv (cnf--tmp)) (cnf--argv-size 0)
           (cnf--phis (cnf--phi-map blocks)) (cnf--bb nil)
           (params (if fixed
                       (mapcar (lambda (i) (format "param(p, tmp(a%d))" i))
                               (number-sequence 0 (1- max-args)))
                     (list "param(l, tmp(nargs))" "param(p, tmp(args0))")))
           (first (plist-get (car blocks) :name)))
      (unless fixed (setq cnf--args-slot (cnf--slot 'args)))
      ;; As the C path: an ARGS_MANY function of numeric arity reads its
      ;; parameters into their slots before its first block.
      (cnf--start "nf_prelude")
      (when (and (not fixed) (numberp max-args) (> max-args 0))
        (dotimes (i max-args)
          (let ((lin (cnf--new-label)) (lout (cnf--new-label)) (lj (cnf--new-label)))
            (cnf--end (cnf--branch (cnf--let "w" "cmp(sgt, l)" (list "tmp(nargs)" (cnf--c i)))
                                   lin lout))
            (cnf--start lin)
            (cnf--store (cnf--load (cnf--add "tmp(args0)" (* 8 i))) (cnf--slot i))
            (cnf--end (cnf--goto lj))
            (cnf--start lout)
            (cnf--store (cnf--c (cnf--k :qnil)) (cnf--slot i))
            (cnf--end (cnf--goto lj))
            (cnf--start lj))))
      (cnf--end (cnf--goto first))
      (let ((rest blocks))
        (while rest
          (let ((block (pop rest)))
            (setq cnf--bb (plist-get block :name))
            (cnf--start cnf--bb)
            (dolist (insn (plist-get block :insns))
              (cnf--insn insn))
            ;; A block without a jump falls into the next, as in C.
            (when cnf--label
              (cnf--end (if rest (cnf--goto (plist-get (car rest) :name)) "unreachable"))))))
      (let ((entry (append
                    (reverse cnf--entry)
                    (when (> cnf--argv-size 0)
                      (list (format "let(%s, p, alloc(8), [const(%d)])"
                                    cnf--argv (* 8 cnf--argv-size))))
                    (list (format "let(tmp(nf_fl), p, copy, [global(freloc_link_table)])")
                          (format "let(%s, p, load(p), [tmp(nf_fl)])" cnf--fn))
                    (unless fixed
                      (list (format "store(p, tmp(args0), %s)" cnf--args-slot))))))
        (concat
         (format "func(%s, export, p, [%s], [\n" (cnf--atom name) (string-join params ", "))
         (format "    block(nf_start, [], [\n%s\n    ], goto(nf_prelude)),\n"
                 (mapconcat (lambda (i) (concat "        " i)) entry ",\n"))
         (mapconcat #'identity (reverse cnf--blocks) ",\n")
         "\n]).\n")))))

;;; Data.

(defun cnf--str (bytes)
  "BYTES, a unibyte string, as the payload of an IR `str'."
  (mapconcat (lambda (b)
               (cond ((eq b ?\") "\\\"")
                     ((eq b ?\\) "\\\\")
                     ((and (>= b 32) (<= b 126)) (string b))
                     ;; In a `str', \xHH\ is the byte HH itself, not UTF-8.
                     (t (format "\\x%x\\" b))))
             bytes ""))

(defun cnf--blob (name obj)
  "The data of DEFBLOB (NAME, OBJ) in the C path's layout."
  (let* ((serialized (let ((print-length nil) (print-level nil) (print-circle t)
                           (print-gensym t) (print-escape-newlines t)
                           (print-escape-multibyte t) (print-escape-nonascii t))
                       (prin1-to-string (compc--make-data-readable obj))))
         (bytes (encode-coding-string serialized 'utf-8 t))
         (n (length bytes))
         (size (* 8 (ceiling (+ 8 n 1) 8))))
    (concat
     (format "data(%s, export, 8, [item(l, const(%d)), item(b, str(\"%s\")), zero(%d)]).\n"
             (cnf--atom (concat name "_blob")) (1+ n) (cnf--str bytes) (- size 8 n))
     (format "data(%s, local, 8, [item(p, sym(%s, 0))]).\n"
             (cnf--atom name) (cnf--atom (concat name "_blob"))))))

;;;###autoload
(defun comphack-nanofil-module (minimal)
  "Return the nanofil IR text of the compilation unit MINIMAL."
  (pcase-let (((map :functions :d-default :d-impure :d-ephemeral
                    :d-default-idx :d-impure-idx :d-ephemeral-idx
                    :function-docs :speed :debug)
               minimal))
    (let* ((compc--d-default-idx d-default-idx)
           (compc--d-impure-idx d-impure-idx)
           (compc--d-ephemeral-idx d-ephemeral-idx)
           (compc--args-many-functions (compc--make-args-many-table functions))
           (compc--c-name-map nil)
           (cnf--consts (compc--header-constants))
           (cnf--handler (comp--handler-struct-offsets))
           (cnf--table (cnf--build-table)))
      (setq compc--c-name-map (compc--make-c-name-map functions))
      (with-temp-buffer
        (dolist (f functions)
          (insert (cnf--func f)))
        (dolist (a `(("d_reloc" . ,d-default) ("d_reloc_imp" . ,d-impure)
                     ("d_reloc_eph" . ,d-ephemeral)))
          (insert (format "data(%s, export, 8, [zero(%d)]).\n"
                          (car a) (* 8 (max 1 (length (cdr a)))))))
        (dolist (e '("comp_unit" "current_thread_reloc" "f_symbols_with_pos_enabled_reloc"
                     "pure_reloc" "freloc_link_table"))
          (insert (format "data(%s, export, 8, [zero(8)]).\n" e)))
        (insert "data(comphack_nanofil_quitcounter, local, 4, [zero(4)]).\n")
        (insert (cnf--blob "freloc_hash" comp-abi-hash))
        (insert (cnf--blob "text_data_reloc_eph" d-ephemeral))
        (insert (cnf--blob "text_data_reloc_imp" d-impure))
        (insert (cnf--blob "text_data_reloc" d-default))
        (insert (cnf--blob "text_data_fdoc" function-docs))
        (insert (cnf--blob "text_optim_qly"
                           (list (cons 'native-comp-speed (or speed 2))
                                 (cons 'native-comp-debug (or debug 0)))))
        (buffer-string)))))

;;; Compilation.

(defvar comphack-nanofil-times nil
  "Per-unit timings: (ELN IR-SECONDS BACKEND-SECONDS AS-SECONDS LINK-SECONDS).")

(defun cnf--run (program args &optional stdout)
  (with-temp-buffer
    (let ((status (apply #'call-process program nil
                              (list (if stdout (list :file stdout) t) t) nil args)))
      (unless (eq status 0)
        (error "%s failed (%s):\n%s" program status
               (buffer-substring (point-min) (min (point-max) 4000)))))))

(defvar comphack-nanofil-in-process t
  "Non-nil: compile with libnanofil in this process when its module is loaded.
Then libnanofil assembles and links the ELN itself (shared-allocated),
and no program runs.  Otherwise run `comphack-nanofil-backend', as and cc.")

(declare-function comphack-nanofil-module-compile "comphack-nanofil-module")
(declare-function comp-mvar-const "comp")

(defun cnf--compile-in-process (minimal eln-file)
  (let* ((t0 (float-time))
         (ir (comphack-nanofil-module minimal))
         (t1 (float-time))
         (image (comphack-nanofil-module-compile 3 ir))
         (t2 (float-time))
         (tmp (progn (make-directory (file-name-directory eln-file) t)
                     (make-temp-file (expand-file-name ".comphack-" (file-name-directory eln-file))
                                     nil ".eln"))))
    (when comphack-nanofil-keep-ir
      (let ((coding-system-for-write 'utf-8-unix))
        (write-region ir nil (expand-file-name (concat (file-name-base eln-file) ".ir")
                                               comphack-nanofil-keep-ir)
                      nil 'silent)))
    (unwind-protect
        (progn
          (let ((coding-system-for-write 'no-conversion))
            (write-region image nil tmp nil 'silent))
          (set-file-modes tmp #o755)
          (rename-file tmp eln-file t))
      (when (file-exists-p tmp) (ignore-errors (delete-file tmp))))
    (push (list eln-file (- t1 t0) (- t2 t1) 0.0 (- (float-time) t2))
          comphack-nanofil-times)
    eln-file))

;;;###autoload
(defun comphack-nanofil-compile-minimal-to-eln (minimal eln-file)
  "Compile MINIMAL to ELN-FILE with nanofil, without a C frontend."
  (if (and comphack-nanofil-in-process (fboundp 'comphack-nanofil-module-compile))
      (cnf--compile-in-process minimal (expand-file-name eln-file))
    (cnf--compile-with-programs minimal eln-file)))

(defun cnf--compile-with-programs (minimal eln-file)
  (let* ((eln-file (expand-file-name eln-file))
         (dir (make-temp-file "emacs-comphack-nanofil-" t))
         (ir (expand-file-name "unit.ir" dir))
         (asm (expand-file-name "unit.s" dir))
         (obj (expand-file-name "unit.o" dir))
         (t0 (float-time)) t1 t2 t3)
    (unwind-protect
        (progn
          (let ((coding-system-for-write 'utf-8-unix))
            (write-region (comphack-nanofil-module minimal) nil ir nil 'silent))
          (when comphack-nanofil-keep-ir
            (copy-file ir (expand-file-name (concat (file-name-base eln-file) ".ir")
                                            comphack-nanofil-keep-ir)
                       t))
          (setq t1 (float-time))
          (cnf--run comphack-nanofil-backend (list comphack-nanofil-command ir) asm)
          (setq t2 (float-time))
          (cnf--run comphack-nanofil-as (list "-o" obj asm))
          (setq t3 (float-time))
          (make-directory (file-name-directory eln-file) t)
          (let ((tmp (make-temp-file (expand-file-name ".comphack-" (file-name-directory eln-file))
                                     nil ".eln")))
            (unwind-protect
                (progn
                  (comphack--call-compiler
                   (append '("-shared") comphack-linker-flags (list "-o" tmp obj)))
                  (rename-file tmp eln-file t))
              (when (file-exists-p tmp) (ignore-errors (delete-file tmp)))))
          (push (list eln-file (- t1 t0) (- t2 t1) (- t3 t2) (- (float-time) t3))
                comphack-nanofil-times)
          eln-file)
      (ignore-errors (delete-directory dir t)))))

(provide 'comphack-nanofil)
;;; comphack-nanofil.el ends here
