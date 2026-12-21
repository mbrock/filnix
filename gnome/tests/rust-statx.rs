use std::{env, fs};

fn main() {
    let mut args = env::args().skip(1);
    let path = args.next().unwrap();
    let errno = args.next().unwrap().parse().unwrap();
    assert_eq!(fs::metadata(path).unwrap_err().raw_os_error(), Some(errno));
    assert!(fs::symlink_metadata("link").unwrap().is_symlink());
    assert_eq!(fs::metadata("link").unwrap().len(), 5);
    assert_eq!(fs::File::open("file").unwrap().metadata().unwrap().len(), 5);
}
