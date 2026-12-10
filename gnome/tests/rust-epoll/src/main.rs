// Registers a pipe with epoll under a key, through libc, two rustix
// versions and mio (tokio's event loop), and reads the key back from
// epoll_wait. Under Fil-C
// glibc the event is 16 bytes with its key at offset 8; a packed Rust
// struct puts it at offset 4, so the key comes back wrong.
use std::os::fd::{AsFd, AsRawFd};

const KEY: u64 = 0x1234_5678_9abc_def0;

fn via_libc() -> u64 {
    let (r, w) = rustix::pipe::pipe().unwrap();
    rustix::io::write(&w, b"x").unwrap();
    unsafe {
        let ep = libc::epoll_create1(0);
        assert!(ep >= 0);
        let mut ev = libc::epoll_event { events: libc::EPOLLIN as u32, u64: KEY };
        assert_eq!(libc::epoll_ctl(ep, libc::EPOLL_CTL_ADD, r.as_raw_fd(), &mut ev), 0);
        let mut out = [libc::epoll_event { events: 0, u64: 0 }; 4];
        assert_eq!(libc::epoll_wait(ep, out.as_mut_ptr(), 4, 1000), 1);
        libc::close(ep);
        out[0].u64
    }
}

fn via_rustix() -> u64 {
    use rustix::event::epoll;
    let (r, w) = rustix::pipe::pipe().unwrap();
    rustix::io::write(&w, b"x").unwrap();
    let ep = epoll::create(epoll::CreateFlags::CLOEXEC).unwrap();
    epoll::add(&ep, r.as_fd(), epoll::EventData::new_u64(KEY), epoll::EventFlags::IN).unwrap();
    let mut out = Vec::with_capacity(4);
    epoll::wait(&ep, rustix::buffer::spare_capacity(&mut out), None).unwrap();
    assert_eq!(out.len(), 1);
    out[0].data.u64()
}

fn via_rustix038() -> u64 {
    use rustix038::event::epoll;
    let (r, w) = rustix038::pipe::pipe().unwrap();
    rustix038::io::write(&w, b"x").unwrap();
    let ep = epoll::create(epoll::CreateFlags::CLOEXEC).unwrap();
    epoll::add(&ep, r.as_fd(), epoll::EventData::new_u64(KEY), epoll::EventFlags::IN).unwrap();
    let mut out = epoll::EventVec::with_capacity(4);
    epoll::wait(&ep, &mut out, 1000).unwrap();
    let ev = out.iter().next().unwrap();
    ev.data.u64()
}

fn via_mio() -> u64 {
    use std::io::Write;
    let mut poll = mio::Poll::new().unwrap();
    let (mut w, mut r) = mio::unix::pipe::new().unwrap();
    let token = mio::Token(KEY as usize);
    poll.registry().register(&mut r, token, mio::Interest::READABLE).unwrap();
    w.write_all(b"x").unwrap();
    let mut events = mio::Events::with_capacity(4);
    poll.poll(&mut events, Some(std::time::Duration::from_secs(1))).unwrap();
    let ev = events.iter().next().unwrap();
    ev.token().0 as u64
}

fn main() {
    let mut ok = true;
    for (name, key) in [("libc", via_libc()), ("rustix 1.1", via_rustix()), ("rustix 0.38", via_rustix038()), ("mio", via_mio())] {
        println!("{name} key {key:#x}");
        ok &= key == KEY;
    }
    std::process::exit(if ok { 0 } else { 1 });
}
