# NoNewPrivs belongs to each thread. A task can exit between the shell's
# expansion of the path and awk opening it. Other read errors must fail.
BEGINFILE {
    if (ERRNO == "No such file or directory") nextfile
    if (ERRNO != "") { print FILENAME, ERRNO; bad++; nextfile }
    kernel = nnp = name = ""
}
/^Name:/       { name = substr($0, 7) }
/^Kthread:/    { kernel = $2 }
/^NoNewPrivs:/ { nnp = $2 }
ENDFILE {
    if (kernel != "1") {
        count++
        if (nnp != "1") {
            print FILENAME, name, "NoNewPrivs:", nnp
            bad++
        }
    }
}
END {
    printf "%d userspace threads checked, %d failures\n", count, bad
    if (!count || bad) exit 1
}
