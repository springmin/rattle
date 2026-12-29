-- SPDX-License-Identifier: Apache-2.0
import Arm64
import Arm64User.Linux.Abi

namespace Arm64User.Linux

/-- Decoded AArch64 Linux syscall (x8 = number, x0..x5 = arguments). -/
inductive Syscall where
  | eventfd2 (initval flags : UInt64)
  | epollCreate1 (flags : UInt64)
  | epollCtl (epfd op fd event : UInt64)
  | epollPwait (epfd events maxevents timeout sigmask sigsetsize : UInt64)
  | epollPwait2 (epfd events maxevents timeout sigmask sigsetsize : UInt64)
  | ppoll (fds nfds timeout sigmask sigsetsize : UInt64)
  | pselect6 (nfds readfds writefds exceptfds timeout sigmask : UInt64)
  | statx (dirfd path flags mask statxbuf : UInt64)
  | setxattr (path name value size flags : UInt64)
  | lsetxattr (path name value size flags : UInt64)
  | fsetxattr (fd name value size flags : UInt64)
  | getxattr (path name value size : UInt64)
  | lgetxattr (path name value size : UInt64)
  | fgetxattr (fd name value size : UInt64)
  | listxattr (path list size : UInt64)
  | llistxattr (path list size : UInt64)
  | flistxattr (fd list size : UInt64)
  | removexattr (path name : UInt64)
  | lremovexattr (path name : UInt64)
  | fremovexattr (fd name : UInt64)
  | memfdCreate (name flags : UInt64)
  | memfdSecret (flags : UInt64)
  | mincore (addr len vec : UInt64)
  | mremap (oldAddr oldSize newSize flags newAddr : UInt64)
  | processMadvise (pidfd iov iovcnt advice flags : UInt64)
  | getrlimit (resource rlim : UInt64)
  | setrlimit (resource rlim : UInt64)
  | futexWaitv (waiters nr flags timeout clockid : UInt64)
  | futexWake (uaddr nrWake flags : UInt64)
  | futexWait (uaddr val mask flags timeout clockid : UInt64)
  | futexRequeue (waiters flags nrWake nrRequeue : UInt64)
  | statmount (req buf bufsize flags : UInt64)
  | listmount (req ids nrMntIds flags : UInt64)
  | lsmGetSelfAttr (attr ctx size flags : UInt64)
  | lsmSetSelfAttr (attr ctx size flags : UInt64)
  | lsmListModules (ids size flags : UInt64)
  | processMrelease (pidfd flags : UInt64)
  | setMempolicyHomeNode (start len homeNode flags : UInt64)
  | cachestat (fd rangePtr statPtr flags : UInt64)
  | mapShadowStack (addr size flags : UInt64)
  | mbind (addr len mode nodemask maxnode flags : UInt64)
  | getMempolicy (modePtr nodemaskPtr maxnode addr flags : UInt64)
  | setMempolicy (mode nodemask maxnode : UInt64)
  | landlockCreateRuleset (attr size flags : UInt64)
  | landlockAddRule (rulesetFd ruleType ruleAttr flags : UInt64)
  | landlockRestrictSelf (rulesetFd flags : UInt64)
  | ioUringSetup (entries params : UInt64)
  | ioUringEnter (fd toSubmit minComplete flags sig sigsz : UInt64)
  | ioUringRegister (fd opcode arg nrArgs : UInt64)
  | openTree (dirfd pathPtr flags : UInt64)
  | moveMount (fromDfd fromPathPtr toDfd toPathPtr flags : UInt64)
  | fsopen (fsNamePtr flags : UInt64)
  | fsconfig (fd cmd keyPtr valuePtr aux : UInt64)
  | fsmount (fd flags msFlags : UInt64)
  | fspick (dirfd pathPtr flags : UInt64)
  | mountSetattr (dirfd pathPtr flags uattr usize : UInt64)
  | statfs (path buf : UInt64)
  | fstatfs (fd buf : UInt64)
  | socket (domain type protocol : UInt64)
  | socketpair (domain type protocol sv : UInt64)
  | bind (fd addr addrlen : UInt64)
  | listen (fd backlog : UInt64)
  | accept (fd addr addrlen : UInt64)
  | accept4 (fd addr addrlen flags : UInt64)
  | connect (fd addr addrlen : UInt64)
  | sendto (fd buf len flags addr addrlen : UInt64)
  | recvfrom (fd buf len flags addr addrlen : UInt64)
  | sendmsg (fd msg flags : UInt64)
  | recvmsg (fd msg flags : UInt64)
  | sendmmsg (fd msgvec vlen flags : UInt64)
  | recvmmsg (fd msgvec vlen flags timeout : UInt64)
  | getsockname (fd addr addrlen : UInt64)
  | getpeername (fd addr addrlen : UInt64)
  | setsockopt (fd level optname optval optlen : UInt64)
  | getsockopt (fd level optname optval optlen : UInt64)
  | shutdown (fd how : UInt64)
  | fcntl (fd cmd arg : UInt64)
  | ioctl (fd request arg : UInt64)
  | truncate (path length : UInt64)
  | ftruncate (fd length : UInt64)
  | fallocate (fd mode offset len : UInt64)
  | fsync (fd : UInt64)
  | fdatasync (fd : UInt64)
  | read (fd buf count : UInt64)
  | write (fd buf count : UInt64)
  | writev (fd iov iovcnt : UInt64)
  | readv (fd iov iovcnt : UInt64)
  | pread64 (fd buf count offset : UInt64)
  | pwrite64 (fd buf count offset : UInt64)
  | preadv (fd iov iovcnt offset : UInt64)
  | pwritev (fd iov iovcnt offset : UInt64)
  | preadv2 (fd iov iovcnt offset flags : UInt64)
  | pwritev2 (fd iov iovcnt offset flags : UInt64)
  | sendfile (outFd inFd offsetPtr count : UInt64)
  | copyFileRange (fdIn offIn fdOut offOut len flags : UInt64)
  | flock (fd operation : UInt64)
  | processVmReadv (pid localIov liovcnt remoteIov riovcnt flags : UInt64)
  | processVmWritev (pid localIov liovcnt remoteIov riovcnt flags : UInt64)
  | sync
  | syncfs (fd : UInt64)
  | syncFileRange (fd offset nbytes flags : UInt64)
  | readahead (fd offset count : UInt64)
  | fadvise64 (fd offset len advice : UInt64)
  | close (fd : UInt64)
  | closeRange (first last flags : UInt64)
  | dup (oldfd : UInt64)
  | dup3 (oldfd newfd flags : UInt64)
  | pipe2 (fds flags : UInt64)
  | lseek (fd offset whence : UInt64)
  | openat (dirfd path flags mode : UInt64)
  | openat2 (dirfd path how size : UInt64)
  | getcwd (buf size : UInt64)
  | chdir (path : UInt64)
  | fchdir (fd : UInt64)
  | fchmod (fd mode : UInt64)
  | fchown (fd owner group : UInt64)
  | fchownat (dirfd path owner group flags : UInt64)
  | vmsplice (fd iov iovcnt flags : UInt64)
  | splice (fdIn offIn fdOut offOut len flags : UInt64)
  | tee (fdIn fdOut len flags : UInt64)
  | fchmodat (dirfd path mode : UInt64)
  | fchmodat2 (dirfd path mode flags : UInt64)
  | fstat (fd statbuf : UInt64)
  | faccessat (dirfd path mode : UInt64)
  | faccessat2 (dirfd path mode flags : UInt64)
  | mkdirat (dirfd path mode : UInt64)
  | unlinkat (dirfd path flags : UInt64)
  | renameat (olddirfd oldpath newdirfd newpath : UInt64)
  | renameat2 (olddirfd oldpath newdirfd newpath flags : UInt64)
  | symlinkat (target newdirfd linkpath : UInt64)
  | getdents64 (fd dirp count : UInt64)
  | readlinkat (dirfd path buf bufsiz : UInt64)
  | fstatat (dirfd path statbuf flags : UInt64)
  | clone (flags childStack parentTid childTid tls : UInt64)
  | setpgid (pid pgid : UInt64)
  | getpgid (pid : UInt64)
  | getsid (pid : UInt64)
  | setsid
  | setregid (rgid egid : UInt64)
  | setgid (gid : UInt64)
  | setreuid (ruid euid : UInt64)
  | setuid (uid : UInt64)
  | setresuid (ruid euid suid : UInt64)
  | getresuid (ruid euid suid : UInt64)
  | setresgid (rgid egid sgid : UInt64)
  | getresgid (rgid egid sgid : UInt64)
  | setfsuid (fsuid : UInt64)
  | setfsgid (fsgid : UInt64)
  | getgroups (size list : UInt64)
  | setgroups (size list : UInt64)
  | futex (uaddr op val timeout uaddr2 val3 : UInt64)
  | gettid
  | setTidAddress (addr : UInt64)
  | setRobustList (head len : UInt64)
  | getRobustList (pid head len : UInt64)
  | rseq (area len flags sig : UInt64)
  | membarrier (cmd flags : UInt64)
  | getrandom (buf count flags : UInt64)
  | brk (addr : UInt64)
  | mmap (addr len prot flags fd offset : UInt64)
  | munmap (addr len : UInt64)
  | mprotect (addr len prot : UInt64)
  | msync (addr len flags : UInt64)
  | madvise (addr len advice : UInt64)
  | mlock (addr len : UInt64)
  | munlock (addr len : UInt64)
  | mlockall (flags : UInt64)
  | munlockall
  | mlock2 (addr len flags : UInt64)
  | uname (buf : UInt64)
  | sethostname (ptr len : UInt64)
  | setdomainname (ptr len : UInt64)
  | execve (path argv envp : UInt64)
  | execveat (dirfd path argv envp flags : UInt64)
  | clone3 (argsPtr size : UInt64)
  | pidfdOpen (targetPid flags : UInt64)
  | pidfdGetfd (pidfd targetFd flags : UInt64)
  | pidfdSendSignal (pidfd signo info flags : UInt64)
  | getpid
  | getppid
  | schedSetparam (pid param : UInt64)
  | schedSetscheduler (pid policy param : UInt64)
  | schedGetscheduler (pid : UInt64)
  | schedGetparam (pid param : UInt64)
  | schedSetaffinity (pid len mask : UInt64)
  | schedGetaffinity (pid len mask : UInt64)
  | schedYield
  | schedGetPriorityMax (policy : UInt64)
  | schedGetPriorityMin (policy : UInt64)
  | schedRrGetInterval (pid interval : UInt64)
  | schedSetattr (pid attr flags : UInt64)
  | schedGetattr (pid attr size flags : UInt64)
  | setpriority (which who prio : UInt64)
  | getpriority (which who : UInt64)
  | getcpu (cpu node cache : UInt64)
  | prctl (option arg2 arg3 arg4 arg5 : UInt64)
  | getuid
  | geteuid
  | getgid
  | getegid
  | kill (pid signo : UInt64)
  | tkill (tid signo : UInt64)
  | tgkill (tgid tid signo : UInt64)
  | rtSigaction (signo act oldact : UInt64)
  | sigaltstack (ss oldss : UInt64)
  | rtSigqueueinfo (pid signo uinfo : UInt64)
  | rtTgsigqueueinfo (tgid tid signo uinfo : UInt64)
  | rtSigprocmask (how set oldset : UInt64)
  | rtSigsuspend (mask sigsetsize : UInt64)
  | rtSigpending (set sigsetsize : UInt64)
  | rtSigtimedwait (set info timeout sigsetsize : UInt64)
  | rtSigreturn
  | gettimeofday (tv tz : UInt64)
  | nanosleep (req rem : UInt64)
  | getitimer (which curr : UInt64)
  | setitimer (which newValue oldValue : UInt64)
  | umask (mask : UInt64)
  | getrusage (who usage : UInt64)
  | sysinfo (info : UInt64)
  | times (buf : UInt64)
  | inotifyInit1 (flags : UInt64)
  | inotifyAddWatch (fd path mask : UInt64)
  | inotifyRmWatch (fd wd : UInt64)
  | clockSettime (clockid ts : UInt64)
  | settimeofday (tv tz : UInt64)
  | clockGettime (clockid ts : UInt64)
  | clockGetres (clockid res : UInt64)
  | clockNanosleep (clockid flags req rem : UInt64)
  | exit (code : UInt64)
  | exitGroup (code : UInt64)
  | wait4 (pid status options rusage : UInt64)
  | waitid (idtype id infop options rusage : UInt64)
  | signalfd4 (fd mask sizemask flags : UInt64)
  | timerfdCreate (clockid flags : UInt64)
  | timerfdSettime (fd flags newValue oldValue : UInt64)
  | timerfdGettime (fd currValue : UInt64)
  | timerCreate (clockid sevp timerid : UInt64)
  | timerSettime (timerid flags newValue oldValue : UInt64)
  | timerGettime (timerid currValue : UInt64)
  | timerGetoverrun (timerid : UInt64)
  | timerDelete (timerid : UInt64)
  | prlimit64 (pid resource newLimit oldLimit : UInt64)
  | unknown (nr : UInt64) (arg0 arg1 arg2 arg3 arg4 arg5 : UInt64)
deriving DecidableEq, Repr, Inhabited

def decodeSyscall (s : Arm64.State) : Syscall :=
  let nr := s.getReg (Arm64.x 8)
  let a0 := s.getReg (Arm64.x 0)
  let a1 := s.getReg (Arm64.x 1)
  let a2 := s.getReg (Arm64.x 2)
  let a3 := s.getReg (Arm64.x 3)
  let a4 := s.getReg (Arm64.x 4)
  let a5 := s.getReg (Arm64.x 5)
  match nr with
  | 5 => .setxattr a0 a1 a2 a3 a4
  | 6 => .lsetxattr a0 a1 a2 a3 a4
  | 7 => .fsetxattr a0 a1 a2 a3 a4
  | 8 => .getxattr a0 a1 a2 a3
  | 9 => .lgetxattr a0 a1 a2 a3
  | 10 => .fgetxattr a0 a1 a2 a3
  | 11 => .listxattr a0 a1 a2
  | 12 => .llistxattr a0 a1 a2
  | 13 => .flistxattr a0 a1 a2
  | 14 => .removexattr a0 a1
  | 15 => .lremovexattr a0 a1
  | 16 => .fremovexattr a0 a1
  | 19 => .eventfd2 a0 a1
  | 20 => .epollCreate1 a0
  | 21 => .epollCtl a0 a1 a2 a3
  | 22 => .epollPwait a0 a1 a2 a3 a4 a5
  | 441 => .epollPwait2 a0 a1 a2 a3 a4 a5
  | 73 => .ppoll a0 a1 a2 a3 a4
  | 72 => .pselect6 a0 a1 a2 a3 a4 a5
  | 75 => .vmsplice a0 a1 a2 a3
  | 76 => .splice a0 a1 a2 a3 a4 a5
  | 77 => .tee a0 a1 a2 a3
  | 291 => .statx a0 a1 a2 a3 a4
  | 279 => .memfdCreate a0 a1
  | 447 => .memfdSecret a0
  | 232 => .mincore a0 a1 a2
  | 216 => .mremap a0 a1 a2 a3 a4
  | 440 => .processMadvise a0 a1 a2 a3 a4
  | 43 => .statfs a0 a1
  | 44 => .fstatfs a0 a1
  | 198 => .socket a0 a1 a2
  | 199 => .socketpair a0 a1 a2 a3
  | 200 => .bind a0 a1 a2
  | 201 => .listen a0 a1
  | 202 => .accept a0 a1 a2
  | 242 => .accept4 a0 a1 a2 a3
  | 203 => .connect a0 a1 a2
  | 206 => .sendto a0 a1 a2 a3 a4 a5
  | 207 => .recvfrom a0 a1 a2 a3 a4 a5
  | 211 => .sendmsg a0 a1 a2
  | 212 => .recvmsg a0 a1 a2
  | 269 => .sendmmsg a0 a1 a2 a3
  | 243 => .recvmmsg a0 a1 a2 a3 a4
  | 204 => .getsockname a0 a1 a2
  | 205 => .getpeername a0 a1 a2
  | 208 => .setsockopt a0 a1 a2 a3 a4
  | 209 => .getsockopt a0 a1 a2 a3 a4
  | 210 => .shutdown a0 a1
  | 25 => .fcntl a0 a1 a2
  | 29 => .ioctl a0 a1 a2
  | 45 => .truncate a0 a1
  | 46 => .ftruncate a0 a1
  | 47 => .fallocate a0 a1 a2 a3
  | 82 => .fsync a0
  | 83 => .fdatasync a0
  | 63 => .read a0 a1 a2
  | 64 => .write a0 a1 a2
  | 65 => .readv a0 a1 a2
  | 66 => .writev a0 a1 a2
  | 67 => .pread64 a0 a1 a2 a3
  | 68 => .pwrite64 a0 a1 a2 a3
  | 69 => .preadv a0 a1 a2 a3
  | 70 => .pwritev a0 a1 a2 a3
  | 71 => .sendfile a0 a1 a2 a3
  | 285 => .copyFileRange a0 a1 a2 a3 a4 a5
  | 32 => .flock a0 a1
  | 270 => .processVmReadv a0 a1 a2 a3 a4 a5
  | 271 => .processVmWritev a0 a1 a2 a3 a4 a5
  | 286 =>
      let rwf := if a5 != 0 then a5 else a4
      .preadv2 a0 a1 a2 a3 rwf
  | 287 =>
      let rwf := if a5 != 0 then a5 else a4
      .pwritev2 a0 a1 a2 a3 rwf
  | 81 => .sync
  | 267 => .syncfs a0
  | 84 => .syncFileRange a0 a1 a2 a3
  | 213 => .readahead a0 a1 a2
  | 223 => .fadvise64 a0 a1 a2 a3
  | 57 => .close a0
  | 436 => .closeRange a0 a1 a2
  | 23 => .dup a0
  | 24 => .dup3 a0 a1 a2
  | 59 => .pipe2 a0 a1
  | 62 => .lseek a0 a1 a2
  | 56 => .openat a0 a1 a2 a3
  | 437 => .openat2 a0 a1 a2 a3
  | 17 => .getcwd a0 a1
  | 49 => .chdir a0
  | 50 => .fchdir a0
  | 52 => .fchmod a0 a1
  | 54 => .fchownat a0 a1 a2 a3 a4
  | 55 => .fchown a0 a1 a2
  | 53 => .fchmodat a0 a1 a2
  | 452 => .fchmodat2 a0 a1 a2 a3
  | 80 => .fstat a0 a1
  | 48 => .faccessat a0 a1 a2
  | 439 => .faccessat2 a0 a1 a2 a3
  | 34 => .mkdirat a0 a1 a2
  | 35 => .unlinkat a0 a1 a2
  | 38 => .renameat a0 a1 a2 a3
  | 276 => .renameat2 a0 a1 a2 a3 a4
  | 36 => .symlinkat a0 a1 a2
  | 61 => .getdents64 a0 a1 a2
  | 78 => .readlinkat a0 a1 a2 a3
  | 79 => .fstatat a0 a1 a2 a3
  | 98 => .futex a0 a1 a2 a3 a4 a5
  | 96 => .setTidAddress a0
  | 99 => .setRobustList a0 a1
  | 100 => .getRobustList a0 a1 a2
  | 293 => .rseq a0 a1 a2 a3
  | 283 => .membarrier a0 a1
  | 278 => .getrandom a0 a1 a2
  | 214 => .brk a0
  | 222 => .mmap a0 a1 a2 a3 a4 a5
  | 215 => .munmap a0 a1
  | 226 => .mprotect a0 a1 a2
  | 227 => .msync a0 a1 a2
  | 233 => .madvise a0 a1 a2
  | 228 => .mlock a0 a1
  | 229 => .munlock a0 a1
  | 230 => .mlockall a0
  | 231 => .munlockall
  | 284 => .mlock2 a0 a1 a2
  | 160 => .uname a0
  | 161 => .sethostname a0 a1
  | 162 => .setdomainname a0 a1
  | 220 => .clone a0 a1 a2 a3 a4
  | 154 => .setpgid a0 a1
  | 155 => .getpgid a0
  | 156 => .getsid a0
  | 157 => .setsid
  | 143 => .setregid a0 a1
  | 144 => .setgid a0
  | 145 => .setreuid a0 a1
  | 146 => .setuid a0
  | 147 => .setresuid a0 a1 a2
  | 148 => .getresuid a0 a1 a2
  | 149 => .setresgid a0 a1 a2
  | 150 => .getresgid a0 a1 a2
  | 151 => .setfsuid a0
  | 152 => .setfsgid a0
  | 158 => .getgroups a0 a1
  | 159 => .setgroups a0 a1
  | 221 => .execve a0 a1 a2
  | 281 => .execveat a0 a1 a2 a3 a4
  | 435 => .clone3 a0 a1
  | 434 => .pidfdOpen a0 a1
  | 438 => .pidfdGetfd a0 a1 a2
  | 424 => .pidfdSendSignal a0 a1 a2 a3
  | 172 => .getpid
  | 178 => .gettid
  | 173 => .getppid
  | 118 => .schedSetparam a0 a1
  | 119 => .schedSetscheduler a0 a1 a2
  | 120 => .schedGetscheduler a0
  | 121 => .schedGetparam a0 a1
  | 122 => .schedSetaffinity a0 a1 a2
  | 123 => .schedGetaffinity a0 a1 a2
  | 124 => .schedYield
  | 125 => .schedGetPriorityMax a0
  | 126 => .schedGetPriorityMin a0
  | 127 => .schedRrGetInterval a0 a1
  | 274 => .schedSetattr a0 a1 a2
  | 275 => .schedGetattr a0 a1 a2 a3
  | 140 => .setpriority a0 a1 a2
  | 141 => .getpriority a0 a1
  | 168 => .getcpu a0 a1 a2
  | 167 => .prctl a0 a1 a2 a3 a4
  | 174 => .getuid
  | 175 => .geteuid
  | 176 => .getgid
  | 177 => .getegid
  | 129 => .kill a0 a1
  | 130 => .tkill a0 a1
  | 131 => .tgkill a0 a1 a2
  | 132 => .sigaltstack a0 a1
  | 134 => .rtSigaction a0 a1 a2
  | 135 => .rtSigprocmask a0 a1 a2
  | 138 => .rtSigqueueinfo a0 a1 a2
  | 240 => .rtTgsigqueueinfo a0 a1 a2 a3
  | 133 => .rtSigsuspend a0 a1
  | 136 => .rtSigpending a0 a1
  | 137 => .rtSigtimedwait a0 a1 a2 a3
  | 139 => .rtSigreturn
  | 101 => .nanosleep a0 a1
  | 169 => .gettimeofday a0 a1
  | 170 => .settimeofday a0 a1
  | 102 => .getitimer a0 a1
  | 103 => .setitimer a0 a1 a2
  | 166 => .umask a0
  | 165 => .getrusage a0 a1
  | 179 => .sysinfo a0
  | 153 => .times a0
  | 26 => .inotifyInit1 a0
  | 27 => .inotifyAddWatch a0 a1 a2
  | 28 => .inotifyRmWatch a0 a1
  | 112 => .clockSettime a0 a1
  | 113 => .clockGettime a0 a1
  | 114 => .clockGetres a0 a1
  | 115 => .clockNanosleep a0 a1 a2 a3
  | 93 => .exit a0
  | 94 => .exitGroup a0
  | 260 => .wait4 a0 a1 a2 a3
  | 95 => .waitid a0 a1 a2 a3 a4
  | 74 => .signalfd4 a0 a1 a2 a3
  | 85 => .timerfdCreate a0 a1
  | 86 => .timerfdSettime a0 a1 a2 a3
  | 87 => .timerfdGettime a0 a1
  | 107 => .timerCreate a0 a1 a2
  | 108 => .timerGettime a0 a1
  | 109 => .timerGetoverrun a0
  | 110 => .timerSettime a0 a1 a2 a3
  | 111 => .timerDelete a0
  | 261 => .prlimit64 a0 a1 a2 a3
  | 163 => .getrlimit a0 a1
  | 449 => .futexWaitv a0 a1 a2 a3 a4
  | 454 => .futexWake a0 a1 a2
  | 455 => .futexWait a0 a1 a2 a3 a4 a5
  | 456 => .futexRequeue a0 a1 a2 a3
  | 457 => .statmount a0 a1 a2 a3
  | 458 => .listmount a0 a1 a2 a3
  | 459 => .lsmGetSelfAttr a0 a1 a2 a3
  | 460 => .lsmSetSelfAttr a0 a1 a2 a3
  | 461 => .lsmListModules a0 a1 a2
  | 448 => .processMrelease a0 a1
  | 450 => .setMempolicyHomeNode a0 a1 a2 a3
  | 451 => .cachestat a0 a1 a2 a3
  | 453 => .mapShadowStack a0 a1 a2
  | 235 => .mbind a0 a1 a2 a3 a4 a5
  | 236 => .getMempolicy a0 a1 a2 a3 a4
  | 237 => .setMempolicy a0 a1 a2
  | 444 => .landlockCreateRuleset a0 a1 a2
  | 445 => .landlockAddRule a0 a1 a2 a3
  | 446 => .landlockRestrictSelf a0 a1
  | 425 => .ioUringSetup a0 a1
  | 426 => .ioUringEnter a0 a1 a2 a3 a4 a5
  | 427 => .ioUringRegister a0 a1 a2 a3
  | 428 => .openTree a0 a1 a2
  | 429 => .moveMount a0 a1 a2 a3 a4
  | 430 => .fsopen a0 a1
  | 431 => .fsconfig a0 a1 a2 a3 a4
  | 432 => .fsmount a0 a1 a2
  | 433 => .fspick a0 a1 a2
  | 442 => .mountSetattr a0 a1 a2 a3 a4
  | 164 => .setrlimit a0 a1
  | 403 => .clockGettime a0 a1
  | 404 => .clockSettime a0 a1
  | 406 => .clockGetres a0 a1
  | 407 => .clockNanosleep a0 a1 a2 a3
  | 408 => .timerGettime a0 a1
  | 409 => .timerSettime a0 a1 a2 a3
  | 410 => .timerfdGettime a0 a1
  | 411 => .timerfdSettime a0 a1 a2 a3
  | 413 => .pselect6 a0 a1 a2 a3 a4 a5
  | 414 => .ppoll a0 a1 a2 a3 a4
  | 417 => .recvmmsg a0 a1 a2 a3 a4
  | 421 => .rtSigtimedwait a0 a1 a2 a3
  | 422 => .futex a0 a1 a2 a3 a4 a5
  | 423 => .schedRrGetInterval a0 a1
  | _ => .unknown nr a0 a1 a2 a3 a4 a5

end Arm64User.Linux
