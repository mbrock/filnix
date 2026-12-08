;;; drive.el --- run.sh's commands, inside Fil-C Emacs  -*- lexical-binding: t -*-

;; emacs --batch -Q -l drive.el compile MODE FILE.el DIR
;;   Compile FILE.el to DIR/FILE.eln.  MODE is c1 (Comphack's C, one
;;   clang job), nf (nanofil IR, then nanofil-backend, as and cc) or nl
;;   (nanofil IR, then libnanofil in this process).  Prints a RESULT line.
;; emacs --batch -Q -l drive.el test MODE NAME
;;   Load NAME's ELN from $CNF_WORK/corpus/MODE (MODE base loads none)
;;   and run NAME-tests.el.  Prints a TEST line per test.
;; emacs --batch -Q -l drive.el time MODE
;;   Load MODE's ELNs of the libraries below and time the workloads.
;;
;; CNF_WORK is the work directory, CNF_SRC the Emacs source tree,
;; CNF_EMITTER an ELN of comphack-nanofil.el (else the .el is loaded),
;; and CNF_MODULE the module of comphack-nanofil-module.c, for nl.

(require 'cl-lib)
(defvar drive-dir (file-name-directory load-file-name))
(defvar drive-work (getenv "CNF_WORK"))
(defvar drive-src (getenv "CNF_SRC"))

(defun drive-out (fmt &rest args)
  (princ (apply #'format fmt args) #'external-debugging-output))

(defun drive-load-emitter ()
  (require 'comphack)
  (let ((eln (getenv "CNF_EMITTER")))
    (if (and eln (not (string-empty-p eln)))
        (progn (native-elisp-load eln) (provide 'comphack-nanofil))
      (load (expand-file-name "comphack-nanofil.el" drive-dir) nil t))))

(defun drive-compile (mode src dir)
  (drive-load-emitter)
  (when (equal mode "nl")
    (module-load (getenv "CNF_MODULE")))
  (let* ((src (expand-file-name src))
         (eln (expand-file-name (concat (file-name-base src) ".eln") dir))
         (t0 (float-time))
         (minimal (comphack--simplify-ctxt (comphack--extract-limple src)))
         (t1 (float-time))
         (ok t))
    (condition-case err
        (if (member mode '("nf" "nl"))
            (let ((comphack-nanofil-in-process (equal mode "nl")))
              (comphack-nanofil-compile-minimal-to-eln minimal eln))
          (let ((native-comp-comphack-jobs 1))
            (comphack--compile-minimal-to-eln minimal (comphack-codegen-ensure-freloc-h) eln)))
      (error (setq ok nil)
             (drive-out "FAIL %s %s %s\n" mode (file-name-base src)
                        (replace-regexp-in-string "\n" " | " (error-message-string err)))))
    (drive-out "RESULT %s %s %s limple=%.3f backend=%.3f size=%s %s\n"
               mode (file-name-base src) (if ok "ok" "fail") (- t1 t0) (- (float-time) t1)
               (and ok (file-attribute-size (file-attributes eln)))
               (if (member mode '("nf" "nl")) (cdr (car comphack-nanofil-times)) ""))))

(defun drive-test (mode name)
  (require 'ert)
  (require (intern name) nil t)
  (unless (equal mode "base")
    (native-elisp-load (expand-file-name (format "corpus/%s/%s.eln" mode name) drive-work)))
  (load (expand-file-name (format "test/lisp/emacs-lisp/%s-tests.el" name) drive-src) nil t)
  (let ((stats (ert-run-tests-batch t)))
    (dolist (test (append (ert--stats-tests stats) nil))
      (let ((r (ert-test-most-recent-result test)))
        (drive-out "TEST %s %s %s %s\n" mode name (ert-test-name test)
                   (cond ((ert-test-passed-p r) "passed")
                         ((ert-test-skipped-p r) "skipped")
                         ((ert-test-failed-p r) "failed")
                         (t "other")))))))

(defun drive-time (mode)
  (require 'bytecomp) (require 'cl-macs) (require 'cl-seq) (require 'cl-extra)
  (require 'seq) (require 'subr-x) (require 'map) (require 'rx)
  (dolist (l '("macroexp" "cconv" "byte-opt" "bytecomp" "cl-macs" "cl-seq" "cl-extra"
               "seq" "subr-x" "map" "rx" "gv" "pcase" "bench-lib"))
    (cond ((not (equal mode "base"))
           (native-elisp-load (expand-file-name (format "corpus/%s/%s.eln" mode l) drive-work)))
          ((equal l "bench-lib")
           (native-elisp-load (expand-file-name "corpus/c1/bench-lib.eln" drive-work)))))
  (let ((byte-compile-warnings nil) (inhibit-message t)
        (srcs (mapcar (lambda (f) (expand-file-name (concat "lisp/emacs-lisp/" f) drive-src))
                      '("seq.el" "cl-seq.el" "rx.el" "map.el" "ring.el" "pp.el" "cl-extra.el")))
        (out (make-temp-file "drive-elc" t))
        (nums (let ((r nil) (x 7))
                (dotimes (_ 200000)
                  (setq x (% (+ (* x 1103515245) 12345) 2147483648))
                  (push x r))
                r)))
    (dolist (w `(("byte-compile"
                  . ,(lambda ()
                       (dolist (s srcs)
                         (let ((byte-compile-dest-file-function
                                (lambda (f) (expand-file-name (concat (file-name-base f) ".elc") out))))
                           (byte-compile-file s)))))
                 ("cl-sort" . ,(lambda () (dotimes (_ 3) (cl-sort (copy-sequence nums) #'<))))
                 ("seq" . ,(lambda ()
                             (dotimes (_ 3)
                               (seq-uniq (seq-filter #'cl-evenp (seq-map (lambda (x) (% x 5000)) nums))))))
                 ("cl-seq" . ,(lambda ()
                                (dotimes (_ 3)
                                  (cl-remove-duplicates (cl-mapcar #'+ nums nums) :test #'eql :end 3000))))
                 ("rx" . ,(lambda ()
                            (dotimes (i 3000)
                              (rx-to-string `(seq bol (or "foo" "bar" ,(format "x%d" i))
                                                  (+ digit) (? (any "a-z")) eol)))))
                 ("fib" . ,(lambda () (bl-fib 30)))
                 ("loop" . ,(lambda () (bl-loop 20000000)))
                 ("list" . ,(lambda () (bl-list 3000000)))
                 ("assq" . ,(lambda () (bl-assoc 1000000)))
                 ("catch" . ,(lambda () (bl-catch 200000)))
                 ("string" . ,(lambda () (bl-string 200000)))))
      (garbage-collect)
      (let ((t0 (float-time)))
        (funcall (cdr w))
        (drive-out "TIME %s %s %.4f\n" mode (car w) (- (float-time) t0))))
    (delete-directory out t)))

(let ((command (pop command-line-args-left))
      (args command-line-args-left))
  (setq command-line-args-left nil)
  (pcase command
    ("compile" (apply #'drive-compile args))
    ("test" (apply #'drive-test args))
    ("time" (apply #'drive-time args))
    (_ (error "Unknown command %s" command))))
