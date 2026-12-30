-- SPDX-License-Identifier: Apache-2.0
namespace Arm64User.Linux

/-- AArch64 Linux (asm-generic) syscall numbers. -/
abbrev sysGetcwd : UInt64 := 17
abbrev sysEventfd2 : UInt64 := 19
abbrev sysEpollCreate1 : UInt64 := 20
abbrev sysEpollCtl : UInt64 := 21
abbrev sysEpollPwait : UInt64 := 22
abbrev sysEpollPwait2 : UInt64 := 441
abbrev sysStatx : UInt64 := 291
abbrev sysSocket : UInt64 := 198
abbrev sysSocketpair : UInt64 := 199
abbrev sysBind : UInt64 := 200
abbrev sysListen : UInt64 := 201
abbrev sysAccept : UInt64 := 202
abbrev sysConnect : UInt64 := 203
abbrev sysSendto : UInt64 := 206
abbrev sysRecvfrom : UInt64 := 207
abbrev sysSendmsg : UInt64 := 211
abbrev sysRecvmsg : UInt64 := 212
abbrev sysVmsplice : UInt64 := 75
abbrev sysSplice : UInt64 := 76
abbrev sysTee : UInt64 := 77
abbrev spliceFMove : UInt64 := 1
abbrev spliceFNonblock : UInt64 := 2
abbrev spliceFMore : UInt64 := 4
abbrev spliceFGift : UInt64 := 8
abbrev spliceSupportedFlagsMask : UInt64 := 15
abbrev sysSendmmsg : UInt64 := 269
abbrev sysRecvmmsg : UInt64 := 243
abbrev mmsghdrSize : Nat := 64
abbrev mmsghdrMsgLenOffset : Nat := 56
abbrev sysGetsockname : UInt64 := 204
abbrev sysGetpeername : UInt64 := 205
abbrev sysSetsockopt : UInt64 := 208
abbrev sysGetsockopt : UInt64 := 209
abbrev sysShutdown : UInt64 := 210
abbrev sysAccept4 : UInt64 := 242
abbrev sysDup : UInt64 := 23
abbrev sysDup3 : UInt64 := 24
abbrev sysFcntl : UInt64 := 25
abbrev sysIoctl : UInt64 := 29
abbrev sysFaccessat : UInt64 := 48
abbrev sysChdir : UInt64 := 49
abbrev sysFchdir : UInt64 := 50
abbrev sysFchmod : UInt64 := 52
abbrev sysFchmodat : UInt64 := 53
abbrev sysFstat : UInt64 := 80
abbrev sysFchownat : UInt64 := 54
abbrev sysFchown : UInt64 := 55
abbrev sysFaccessat2 : UInt64 := 439
abbrev sysMkdirat : UInt64 := 34
abbrev sysUnlinkat : UInt64 := 35
abbrev sysRenameat : UInt64 := 38
abbrev sysRenameat2 : UInt64 := 276
abbrev sysSymlinkat : UInt64 := 36
abbrev sysTruncate : UInt64 := 45
abbrev sysFtruncate : UInt64 := 46
abbrev sysOpenat : UInt64 := 56
abbrev sysOpenat2 : UInt64 := 437
abbrev sysGetdents64 : UInt64 := 61
abbrev sysFsync : UInt64 := 82
abbrev sysFdatasync : UInt64 := 83
abbrev sysClose : UInt64 := 57
abbrev sysPipe2 : UInt64 := 59
abbrev sysLseek : UInt64 := 62
abbrev sysRead : UInt64 := 63
abbrev sysWrite : UInt64 := 64
abbrev sysReadv : UInt64 := 65
abbrev sysWritev : UInt64 := 66
abbrev sysPread64 : UInt64 := 67
abbrev sysPwrite64 : UInt64 := 68
abbrev sysPreadv : UInt64 := 69
abbrev sysPwritev : UInt64 := 70
abbrev sysPreadv2 : UInt64 := 286
abbrev sysPwritev2 : UInt64 := 287
abbrev rwfHipri : UInt64 := 0x1
abbrev rwfDsync : UInt64 := 0x2
abbrev rwfSync : UInt64 := 0x4
abbrev rwfNowait : UInt64 := 0x8
abbrev rwfAppend : UInt64 := 0x10
abbrev rwfSupportedMask : UInt64 := 0x1F
abbrev sysSendfile : UInt64 := 71
abbrev sysCopyFileRange : UInt64 := 285
abbrev sysProcessVmReadv : UInt64 := 270
abbrev sysProcessVmWritev : UInt64 := 271
abbrev sysSync : UInt64 := 81
abbrev sysSyncfs : UInt64 := 267
abbrev sysSyncFileRange : UInt64 := 84
abbrev syncFileRangeWaitBefore : UInt64 := 1
abbrev syncFileRangeWrite : UInt64 := 2
abbrev syncFileRangeWaitAfter : UInt64 := 4
abbrev syncFileRangeSupportedFlagsMask : UInt64 := 7
abbrev sysReadahead : UInt64 := 213
abbrev sysFadvise64 : UInt64 := 223
abbrev fadvNormal : UInt64 := 0
abbrev fadvRandom : UInt64 := 1
abbrev fadvSequential : UInt64 := 2
abbrev fadvWillneed : UInt64 := 3
abbrev fadvDontneed : UInt64 := 4
abbrev fadvNoreuse : UInt64 := 5
abbrev sysSetxattr : UInt64 := 5
abbrev sysLsetxattr : UInt64 := 6
abbrev sysFsetxattr : UInt64 := 7
abbrev sysGetxattr : UInt64 := 8
abbrev sysLgetxattr : UInt64 := 9
abbrev sysFgetxattr : UInt64 := 10
abbrev sysListxattr : UInt64 := 11
abbrev sysLlistxattr : UInt64 := 12
abbrev sysFlistxattr : UInt64 := 13
abbrev sysRemovexattr : UInt64 := 14
abbrev sysLremovexattr : UInt64 := 15
abbrev sysFremovexattr : UInt64 := 16
abbrev xattrCreate : UInt64 := 1
abbrev xattrReplace : UInt64 := 2
abbrev xattrSupportedFlagsMask : UInt64 := 3
abbrev xattrNameMaxLen : Nat := 255
abbrev xattrValueMaxLen : Nat := 65536
abbrev sysReadlinkat : UInt64 := 78
abbrev sysNewfstatat : UInt64 := 79
abbrev sysExit : UInt64 := 93
abbrev sysExitGroup : UInt64 := 94
abbrev sysSignalfd4 : UInt64 := 74
abbrev sysWaitid : UInt64 := 95
abbrev sysWait4 : UInt64 := 260
abbrev sysSetTidAddress : UInt64 := 96
abbrev sysFutex : UInt64 := 98
abbrev sysSetRobustList : UInt64 := 99
abbrev sysGetRobustList : UInt64 := 100
abbrev sysClockSettime : UInt64 := 112
abbrev sysClockGettime : UInt64 := 113
abbrev sysSettimeofday : UInt64 := 170
abbrev sysClockGetres : UInt64 := 114
abbrev sysClockNanosleep : UInt64 := 115
abbrev sysRtSigaction : UInt64 := 134
abbrev sysRtSigreturn : UInt64 := 139
abbrev sysRtSigprocmask : UInt64 := 135
abbrev sysRtSigqueueinfo : UInt64 := 138
abbrev sysRtTgsigqueueinfo : UInt64 := 240
abbrev sysUname : UInt64 := 160
abbrev sysGetpid : UInt64 := 172
abbrev sysGetppid : UInt64 := 173
abbrev sysGetuid : UInt64 := 174
abbrev sysGeteuid : UInt64 := 175
abbrev sysGetgid : UInt64 := 176
abbrev sysGetegid : UInt64 := 177
abbrev sysBrk : UInt64 := 214
abbrev sysMunmap : UInt64 := 215
abbrev sysExecve : UInt64 := 221
abbrev sysExecveat : UInt64 := 281
abbrev sysClone3 : UInt64 := 435
abbrev sysPidfdOpen : UInt64 := 434
abbrev sysFlock : UInt64 := 32
abbrev lockSh : UInt64 := 1
abbrev lockEx : UInt64 := 2
abbrev lockNb : UInt64 := 4
abbrev lockUn : UInt64 := 8
abbrev flockModeMask : UInt64 := 11
abbrev flockSupportedMask : UInt64 := 15
abbrev sysPidfdGetfd : UInt64 := 438
abbrev sysPidfdSendSignal : UInt64 := 424
abbrev clone3ArgsSizeVer0 : UInt64 := 64
abbrev clone3ArgsSizeVer1 : UInt64 := 80
abbrev clone3ArgsSizeVer2 : UInt64 := 88
abbrev clone3ArgsMaxSize : UInt64 := 4096

abbrev sysMmap : UInt64 := 222
abbrev sysMprotect : UInt64 := 226
abbrev sysMsync : UInt64 := 227
abbrev sysMlock : UInt64 := 228
abbrev sysMunlock : UInt64 := 229
abbrev sysMlockall : UInt64 := 230
abbrev sysMunlockall : UInt64 := 231
abbrev sysMlock2 : UInt64 := 284
abbrev mlockOnfault : UInt64 := 1
abbrev mclCurrent : UInt64 := 1
abbrev mclFuture : UInt64 := 2
abbrev mclOnfault : UInt64 := 4
abbrev mclSupportedFlagsMask : UInt64 := 7
abbrev sysProcessMadvise : UInt64 := 440
abbrev sysMadvise : UInt64 := 233
abbrev madvNormal : UInt64 := 0
abbrev madvDontneed : UInt64 := 4
abbrev madvFree : UInt64 := 8
abbrev madvWillneed : UInt64 := 16
abbrev madvCold : UInt64 := 20
abbrev madvPageout : UInt64 := 21
abbrev madvDontneedLocked : UInt64 := 24
abbrev madvCollapse : UInt64 := 25
abbrev madviseMaxLen : UInt64 := 16777216
def madviseAdviceValid (advice : UInt64) : Bool :=
  advice <= 24 && advice != 5 && advice != 6 && advice != 7 && advice != 9
def processMadviseAdviceValid (advice : UInt64) : Bool :=
  advice == madvNormal || advice == madvDontneed || advice == madvWillneed ||
  advice == madvCold || advice == madvPageout || advice == madvCollapse
abbrev msAsync : UInt64 := 1
abbrev msInvalidate : UInt64 := 2
abbrev msSync : UInt64 := 4
abbrev msyncSupportedFlagsMask : UInt64 := 7
abbrev sysPrlimit64 : UInt64 := 261
abbrev sysGetrlimit : UInt64 := 163
abbrev sysSetrlimit : UInt64 := 164
abbrev sysGetrandom : UInt64 := 278
abbrev sysRseq : UInt64 := 293

/-- `mmap`/`mprotect` protection bits. -/
abbrev protRead : UInt64 := 1
abbrev protWrite : UInt64 := 2
abbrev protExec : UInt64 := 4

/-- `mmap` flags used by the initial user-machine model. -/
abbrev mapShared : UInt64 := 1
abbrev mapPrivate : UInt64 := 2
abbrev mapFixed : UInt64 := 0x10
abbrev mapAnonymous : UInt64 := 0x20

abbrev sysGettid : UInt64 := 178
abbrev sysClone : UInt64 := 220
abbrev sysSetpgid : UInt64 := 154
abbrev sysGetpgid : UInt64 := 155
abbrev sysGetsid : UInt64 := 156
abbrev sysSetsid : UInt64 := 157
abbrev sysTgkill : UInt64 := 131
abbrev sysTkill : UInt64 := 130

/-- wait4/waitid option flags. -/
abbrev waitNohang : UInt64 := 1
abbrev waitUntraced : UInt64 := 2
abbrev waitExited : UInt64 := 4
abbrev waitContinued : UInt64 := 8
abbrev waitNowait : UInt64 := 0x01000000

/-- waitid idtype values and the modeled option mask. -/
abbrev waitidPAll : UInt64 := 0
abbrev waitidPPid : UInt64 := 1
abbrev waitidPPgid : UInt64 := 2
abbrev waitidPPidfd : UInt64 := 3
abbrev waitidSupportedOptionsMask : UInt64 := waitNohang ||| waitExited ||| waitNowait

/-- waitid child selector: P_ALL matches any child, P_PID one pid,
    and P_PGID children in the selected process group. -/
def waitidMatches (idtype selectId childPid childPgid : UInt64) : Bool :=
  if idtype == waitidPAll then true
  else if idtype == waitidPPid then selectId == childPid
  else if idtype == waitidPPgid then selectId == childPgid
  else false

/-- Linux futex operations and flags. -/
abbrev futexWait : UInt64 := 0
abbrev futexWake : UInt64 := 1
abbrev futexWaitBitset : UInt64 := 9
abbrev futexWakeBitset : UInt64 := 10
abbrev futexPrivateFlag : UInt64 := 128
abbrev futexClockRealtime : UInt64 := 256
abbrev sysFutexWaitv : UInt64 := 449
abbrev sysLandlockCreateRuleset : UInt64 := 444
abbrev sysLandlockAddRule : UInt64 := 445
abbrev sysLandlockRestrictSelf : UInt64 := 446
abbrev landlockCreateRulesetVersion : UInt64 := 1
abbrev landlockCreateRulesetErrata : UInt64 := 2
abbrev landlockCreateRulesetFlagsMask : UInt64 := 3
abbrev landlockRulePathBeneath : UInt64 := 1
abbrev landlockRulesetAttrMinSize : UInt64 := 8
abbrev landlockRulesetAttrMaxSize : UInt64 := 16
abbrev landlockAccessFsSupportedMask : UInt64 := 0x7FFF
abbrev landlockAccessNetSupportedMask : UInt64 := 3
abbrev landlockAbiVersion : UInt64 := 1
abbrev landlockErrataMask : UInt64 := 15
abbrev enomsg : UInt64 := 42
abbrev ebadfd : UInt64 := 77
abbrev sysIoUringSetup : UInt64 := 425
abbrev sysIoUringEnter : UInt64 := 426
abbrev sysIoUringRegister : UInt64 := 427
abbrev ioUringMaxEntries : UInt64 := 32768
abbrev ioUringSetupCqsize : UInt64 := 8
abbrev ioUringSetupDisabled : UInt64 := 64
abbrev ioUringSetupSupportedFlagsMask : UInt64 := 0x1FFFF
abbrev ioUringFeatures : UInt64 := 1
abbrev ioUringEnterGetevents : UInt64 := 1
abbrev ioUringEnterSqWakup : UInt64 := 2
abbrev ioUringEnterSqWait : UInt64 := 4
abbrev ioUringEnterExtArg : UInt64 := 8
abbrev ioUringEnterSupportedFlagsMask : UInt64 := 15
abbrev ioUringMaxRegistered : UInt64 := 1024
abbrev ioUringRegisterBuffers : UInt64 := 0
abbrev ioUringUnregisterBuffers : UInt64 := 1
abbrev ioUringRegisterFiles : UInt64 := 2
abbrev ioUringUnregisterFiles : UInt64 := 3
abbrev ioUringRegisterEventfd : UInt64 := 4
abbrev ioUringUnregisterEventfd : UInt64 := 5
abbrev sysOpenTree : UInt64 := 428
abbrev sysMoveMount : UInt64 := 429
abbrev sysFsopen : UInt64 := 430
abbrev sysFsconfig : UInt64 := 431
abbrev sysFsmount : UInt64 := 432
abbrev sysFspick : UInt64 := 433
abbrev sysMountSetattr : UInt64 := 442
abbrev openTreeClone : UInt64 := 1
abbrev openTreeCloexec : UInt64 := 0x80000
abbrev atNoAutomount : UInt64 := 0x800
abbrev atRecursive : UInt64 := 0x8000
abbrev openTreeSupportedFlagsMask : UInt64 :=
  openTreeClone ||| openTreeCloexec ||| 0x1000 ||| atNoAutomount ||| atRecursive
abbrev moveMountFSymlinks : UInt64 := 1
abbrev moveMountFAutomounts : UInt64 := 2
abbrev moveMountFEmptyPath : UInt64 := 4
abbrev moveMountTSymlinks : UInt64 := 0x10
abbrev moveMountTAutomounts : UInt64 := 0x20
abbrev moveMountTEmptyPath : UInt64 := 0x40
abbrev moveMountSetGroup : UInt64 := 0x100
abbrev moveMountBeneath : UInt64 := 0x200
abbrev moveMountSupportedFlagsMask : UInt64 := 0x377
abbrev fsopenCloexec : UInt64 := 1
abbrev fsopenSupportedFlagsMask : UInt64 := 1
abbrev fspickCloexec : UInt64 := 1
abbrev fspickSymlinkNofollow : UInt64 := 2
abbrev fspickNoAutomount : UInt64 := 4
abbrev fspickEmptyPath : UInt64 := 8
abbrev fspickSupportedFlagsMask : UInt64 := 15
abbrev fsconfigSetFlag : UInt64 := 0
abbrev fsconfigSetString : UInt64 := 1
abbrev fsconfigSetBinary : UInt64 := 2
abbrev fsconfigSetPath : UInt64 := 3
abbrev fsconfigSetPathEmpty : UInt64 := 4
abbrev fsconfigSetFd : UInt64 := 5
abbrev fsconfigCmdCreate : UInt64 := 6
abbrev fsconfigCmdReconfigure : UInt64 := 7
abbrev fsconfigCmdCreateExcl : UInt64 := 8
abbrev fsconfigMaxCmd : UInt64 := 8
abbrev fsmountCloexec : UInt64 := 1
abbrev fsmountSupportedFlagsMask : UInt64 := 1
abbrev mountAttrRdonly : UInt64 := 1
abbrev mountAttrNosuid : UInt64 := 2
abbrev mountAttrNodev : UInt64 := 4
abbrev mountAttrNoexec : UInt64 := 8
abbrev mountAttrAtimeMask : UInt64 := 0x70
abbrev mountAttrNoatime : UInt64 := 0x10
abbrev mountAttrStrictatime : UInt64 := 0x20
abbrev mountAttrNodiratime : UInt64 := 0x80
abbrev mountAttrIdmap : UInt64 := 0x100000
abbrev mountAttrNosymfollow : UInt64 := 0x200000
abbrev mountAttrSupportedMask : UInt64 :=
  mountAttrRdonly ||| mountAttrNosuid ||| mountAttrNodev ||| mountAttrNoexec |||
  mountAttrAtimeMask ||| mountAttrNodiratime ||| mountAttrNosymfollow
abbrev mountSetattrSizeVer0 : UInt64 := 32
abbrev mountSetattrSupportedFlagsMask : UInt64 := 0x1000 ||| atRecursive
abbrev msUnbindable : UInt64 := 0x20000
abbrev msPrivate : UInt64 := 0x40000
abbrev msSlave : UInt64 := 0x80000
abbrev msShared : UInt64 := 0x100000
abbrev futexWaitvMax : UInt64 := 128
abbrev futexWaitvSize : Nat := 24
abbrev futex2SizeMask : UInt64 := 3
abbrev futex2SizeU32 : UInt64 := 2
abbrev futex2Private : UInt64 := 128
abbrev futex2SupportedFlagsMask : UInt64 := futex2SizeMask ||| futex2Private
abbrev sysFutexWake : UInt64 := 454
abbrev sysFutexWait : UInt64 := 455
abbrev sysFutexRequeue : UInt64 := 456
abbrev futex2RequeueWaiters : Nat := 2
abbrev sysStatmount : UInt64 := 457
abbrev sysListmount : UInt64 := 458
abbrev mntIdReqSizeVer0 : UInt64 := 24
abbrev lsmtRoot : UInt64 := 0xFFFFFFFFFFFFFFFF
abbrev statmountSbBasic : UInt64 := 1
abbrev statmountMntBasic : UInt64 := 2
abbrev statmountPropagateFrom : UInt64 := 4
abbrev statmountMntRoot : UInt64 := 8
abbrev statmountMntPoint : UInt64 := 16
abbrev statmountFsType : UInt64 := 32
abbrev statmountSupportedMask : UInt64 := 63
abbrev statmountStructSize : Nat := 512
abbrev statmountStrOffset : Nat := 512
abbrev statmountFsTypeOffset : Nat := 36
abbrev statmountMntRootOffset : Nat := 104
abbrev statmountMntPointOffset : Nat := 108
abbrev listmountReverse : UInt64 := 1
abbrev eoverflow : UInt64 := 75
abbrev sysLsmGetSelfAttr : UInt64 := 459
abbrev sysLsmSetSelfAttr : UInt64 := 460
abbrev sysLsmListModules : UInt64 := 461
abbrev lsmIdCapability : UInt64 := 100
abbrev lsmIdLandlock : UInt64 := 110
abbrev lsmAttrCurrent : UInt64 := 100
abbrev lsmAttrExec : UInt64 := 101
abbrev lsmAttrFscreate : UInt64 := 102
abbrev lsmAttrKeycreate : UInt64 := 103
abbrev lsmAttrPrev : UInt64 := 104
abbrev lsmAttrSockcreate : UInt64 := 105
abbrev lsmAttrMin : UInt64 := 100
abbrev lsmAttrMax : UInt64 := 105
abbrev lsmFlagSingle : UInt64 := 1
abbrev lsmCtxHeaderSize : Nat := 32
abbrev lsmCtxEntrySize : Nat := 48
abbrev lsmListModulesSize : Nat := 16
abbrev sysProcessMrelease : UInt64 := 448
abbrev sysSetMempolicyHomeNode : UInt64 := 450
abbrev sysCachestat : UInt64 := 451
abbrev sysMapShadowStack : UInt64 := 453
abbrev mempolicyMaxNode : UInt64 := 64
abbrev cachestatPageSize : UInt64 := 4096
abbrev cachestatRangeSize : Nat := 16
abbrev cachestatSize : Nat := 40
abbrev shadowStackSetToken : UInt64 := 1
abbrev shadowStackSetMarker : UInt64 := 2
abbrev shadowStackSupportedFlagsMask : UInt64 := 3
abbrev sysMbind : UInt64 := 235
abbrev sysGetMempolicy : UInt64 := 236
abbrev sysSetMempolicy : UInt64 := 237
abbrev mpolDefault : UInt64 := 0
abbrev mpolPreferred : UInt64 := 1
abbrev mpolBind : UInt64 := 2
abbrev mpolInterleave : UInt64 := 3
abbrev mpolLocal : UInt64 := 4
abbrev mpolPreferredMany : UInt64 := 5
abbrev mpolMax : UInt64 := 6
abbrev mpolFStaticNodes : UInt64 := 0x8000
abbrev mpolFRelativeNodes : UInt64 := 0x4000
abbrev mpolFNumaBalancing : UInt64 := 0x2000
abbrev mpolModeFlagsMask : UInt64 := 0xE000
abbrev mpolMFStrict : UInt64 := 1
abbrev mpolMFMove : UInt64 := 2
abbrev mpolMFMoveAll : UInt64 := 4
abbrev mpolMFSupportedFlagsMask : UInt64 := 7
abbrev sysIoprioSet : UInt64 := 30
abbrev sysIoprioGet : UInt64 := 31
abbrev ioprioClassShift : UInt64 := 13
abbrev ioprioClassMask : UInt64 := 7
abbrev ioprioPrioMask : UInt64 := 8191
abbrev ioprioClassNone : UInt64 := 0
abbrev ioprioClassRt : UInt64 := 1
abbrev ioprioClassBe : UInt64 := 2
abbrev ioprioClassIdle : UInt64 := 3
abbrev ioprioWhoProcess : UInt64 := 1
abbrev ioprioWhoPgrp : UInt64 := 2
abbrev ioprioWhoUser : UInt64 := 3
abbrev ioprioLevelMask : UInt64 := 7
abbrev ioprioDefault : UInt64 := 16388
abbrev sysCapget : UInt64 := 90
abbrev sysCapset : UInt64 := 91
abbrev capVersion1 : UInt64 := 0x19980330
abbrev capVersion2 : UInt64 := 0x20071026
abbrev capVersion3 : UInt64 := 0x20080522
abbrev capabilityFullMask : UInt64 := 0x1FFFFFFFFFF
abbrev sysPersonality : UInt64 := 92
abbrev personalityGet : UInt64 := 0xFFFFFFFF
abbrev personalitySupportedMask : UInt64 := 0x0FFE00FF
abbrev sysClockGettime64 : UInt64 := 403
abbrev sysClockSettime64 : UInt64 := 404
abbrev sysClockGetresTime64 : UInt64 := 406
abbrev sysClockNanosleepTime64 : UInt64 := 407
abbrev sysTimerGettime64 : UInt64 := 408
abbrev sysTimerSettime64 : UInt64 := 409
abbrev sysTimerfdGettime64 : UInt64 := 410
abbrev sysTimerfdSettime64 : UInt64 := 411
abbrev sysPselect6Time64 : UInt64 := 413
abbrev sysPpollTime64 : UInt64 := 414
abbrev sysRecvmmsgTime64 : UInt64 := 417
abbrev sysRtSigtimedwaitTime64 : UInt64 := 421
abbrev sysFutexTime64 : UInt64 := 422
abbrev sysSchedRrGetIntervalTime64 : UInt64 := 423
abbrev sysVhangup : UInt64 := 58
abbrev sysUnshare : UInt64 := 97
abbrev sysReboot : UInt64 := 142
abbrev sysSwapon : UInt64 := 224
abbrev sysSwapoff : UInt64 := 225
abbrev sysSeccomp : UInt64 := 277
abbrev sysPkeyMprotect : UInt64 := 288
abbrev sysPkeyAlloc : UInt64 := 289
abbrev sysPkeyFree : UInt64 := 290
abbrev cloneNewTime : UInt64 := 0x80
abbrev cloneNewNs : UInt64 := 0x00020000
abbrev cloneNewCgroup : UInt64 := 0x02000000
abbrev cloneNewUts : UInt64 := 0x04000000
abbrev cloneNewIpc : UInt64 := 0x08000000
abbrev cloneNewUser : UInt64 := 0x10000000
abbrev cloneNewPid : UInt64 := 0x20000000
abbrev cloneNewNet : UInt64 := 0x40000000
abbrev unshareSupportedNsMask : UInt64 := 0x7E020080
abbrev seccompSetModeStrict : UInt64 := 0
abbrev seccompSetModeFilter : UInt64 := 1
abbrev seccompFilterFlagsMask : UInt64 := 63
abbrev pkeyDisableAccess : UInt64 := 1
abbrev pkeyDisableWrite : UInt64 := 2
abbrev pkeyAccessMask : UInt64 := 3
abbrev pkeyDefault : UInt64 := 0
abbrev pkeyMax : UInt64 := 15
abbrev rebootMagic1 : UInt64 := 0xFEE1DEAD
abbrev rebootMagic2 : UInt64 := 672274793
abbrev rebootMagic2A : UInt64 := 85072278
abbrev rebootMagic2B : UInt64 := 369367448
abbrev rebootMagic2C : UInt64 := 537993216
abbrev rebootCmdRestart : UInt64 := 0x01234567
abbrev rebootCmdHalt : UInt64 := 0xCDEF0123
abbrev rebootCmdCadOn : UInt64 := 0x89ABCDEF
abbrev rebootCmdCadOff : UInt64 := 0
abbrev rebootCmdPowerOff : UInt64 := 0x4321FEDC
abbrev rebootCmdRestart2 : UInt64 := 0xA1B2C3D4
abbrev rebootCmdSwSuspend : UInt64 := 0xD000FCE2
abbrev rebootCmdKexec : UInt64 := 0x45584543
abbrev swapFlagPrefer : UInt64 := 0x8000
abbrev swapFlagPrioMask : UInt64 := 0x7FFF
abbrev swapFlagDiscard : UInt64 := 0x10000
abbrev swapFlagDiscardOnce : UInt64 := 0x20000
abbrev swapFlagDiscardPages : UInt64 := 0x40000
abbrev swapSupportedFlagsMask : UInt64 := 0x7FFFF
abbrev enospc : UInt64 := 28
abbrev sysMknodat : UInt64 := 33
abbrev sysLinkat : UInt64 := 37
abbrev sysNfsservctl : UInt64 := 42
abbrev sysUtimensat : UInt64 := 88
abbrev sysAcct : UInt64 := 89
abbrev sysRemapFilePages : UInt64 := 234
abbrev sysMigratePages : UInt64 := 238
abbrev sysArchSpecificSyscall : UInt64 := 244
abbrev sysUtimensatTime64 : UInt64 := 412
abbrev atSymlinkFollow : UInt64 := 0x400
abbrev linkatSupportedFlagsMask : UInt64 := 0x1400
abbrev utimensatSupportedFlagsMask : UInt64 := 0x1100
abbrev utimeNow : UInt64 := 0x3FFFFFFF
abbrev utimeOmit : UInt64 := 0x3FFFFFFE
abbrev statSIFMT : UInt32 := 0xF000
abbrev statSIFIfo : UInt32 := 0x1000
abbrev statSIFChr : UInt32 := 0x2000
abbrev statSIFBlk : UInt32 := 0x6000
abbrev statSIFSock : UInt32 := 0xC000
abbrev sysIoSetup : UInt64 := 0
abbrev sysIoDestroy : UInt64 := 1
abbrev sysIoSubmit : UInt64 := 2
abbrev sysIoCancel : UInt64 := 3
abbrev sysIoGetevents : UInt64 := 4
abbrev sysIoPgetevents : UInt64 := 292
abbrev sysIoPgeteventsTime64 : UInt64 := 416
abbrev aioMaxEvents : UInt64 := 65536
abbrev iocbCmdPread : UInt64 := 0
abbrev iocbCmdPwrite : UInt64 := 1
abbrev iocbCmdFsync : UInt64 := 2
abbrev iocbCmdFdsync : UInt64 := 3
abbrev iocbCmdPoll : UInt64 := 5
abbrev iocbCmdNoop : UInt64 := 6
abbrev iocbCmdPreadv : UInt64 := 7
abbrev iocbCmdPwritev : UInt64 := 8
abbrev iocbFlagResfd : UInt64 := 1
abbrev iocbFlagIoprio : UInt64 := 2
abbrev iocbSupportedFlagsMask : UInt64 := 3
abbrev aioEventSize : UInt64 := 32
abbrev sysLookupDcookie : UInt64 := 18
abbrev sysUmount2 : UInt64 := 39
abbrev sysMount : UInt64 := 40
abbrev sysRestartSyscall : UInt64 := 128
abbrev sysClockAdjtime : UInt64 := 266
abbrev sysClockAdjtime64 : UInt64 := 405
abbrev sysKcmp : UInt64 := 272
abbrev mountLegacySupportedFlagsMask : UInt64 := 52431935
abbrev mountRemountFlag : UInt64 := 32
abbrev umount2SupportedFlagsMask : UInt64 := 15
abbrev kcmpFile : UInt64 := 0
abbrev kcmpVm : UInt64 := 1
abbrev kcmpFiles : UInt64 := 2
abbrev kcmpFs : UInt64 := 3
abbrev kcmpSighand : UInt64 := 4
abbrev kcmpIo : UInt64 := 5
abbrev kcmpSysvsem : UInt64 := 6
abbrev kcmpEpollTfd : UInt64 := 7
abbrev adjOffset : UInt64 := 1
abbrev adjFrequency : UInt64 := 2
abbrev adjMaxerror : UInt64 := 4
abbrev adjEsterror : UInt64 := 8
abbrev adjStatus : UInt64 := 16
abbrev adjTimeconst : UInt64 := 32
abbrev adjTai : UInt64 := 128
abbrev adjSetoffset : UInt64 := 256
abbrev adjMicro : UInt64 := 4096
abbrev adjNano : UInt64 := 8192
abbrev adjTick : UInt64 := 16384
abbrev adjOffsetSingleshot : UInt64 := 32769
abbrev adjOffsetSsRead : UInt64 := 40961
abbrev adjBasicModesMask : UInt64 := 29119
abbrev sysAdjtimex : UInt64 := 171
abbrev sysAddKey : UInt64 := 217
abbrev sysRequestKey : UInt64 := 218
abbrev sysKeyctl : UInt64 := 219
abbrev sysNameToHandleAt : UInt64 := 264
abbrev sysOpenByHandleAt : UInt64 := 265
abbrev keyMaxPayload : UInt64 := 32767
abbrev keyctlUpdate : UInt64 := 2
abbrev keyctlRevoke : UInt64 := 3
abbrev keyctlClear : UInt64 := 7
abbrev keyctlLink : UInt64 := 8
abbrev keyctlUnlink : UInt64 := 9
abbrev keyctlRead : UInt64 := 11
abbrev enokey : UInt64 := 126
abbrev ekeyrevoked : UInt64 := 128
abbrev nameToHandleSupportedFlagsMask : UInt64 := 0x1600
abbrev maxHandleSz : UInt64 := 128
abbrev fileHandleType : UInt64 := 1
abbrev fileHandleRequiredSize : UInt64 := 8
abbrev estale : UInt64 := 116
abbrev etimedout : UInt64 := 110

def futexCmd (op : UInt64) : UInt64 :=
  op &&& ~~~(futexPrivateFlag ||| futexClockRealtime)

/-- Linux clone flags modelled by the thread-group slice. -/
abbrev cloneVm : UInt64 := 0x100
abbrev cloneFs : UInt64 := 0x200
abbrev cloneFiles : UInt64 := 0x400
abbrev cloneSighand : UInt64 := 0x800
abbrev cloneThread : UInt64 := 0x10000
abbrev cloneSetTls : UInt64 := 0x80000
abbrev cloneParentSetTid : UInt64 := 0x100000
abbrev cloneChildClearTid : UInt64 := 0x200000
abbrev cloneChildSetTid : UInt64 := 0x1000000

abbrev sysSigaltstack : UInt64 := 132

/-- Signal action/default constants used by the signal syscall model. -/
abbrev sigDfl : UInt64 := 0
abbrev sigIgn : UInt64 := 1
abbrev saOnStack : UInt64 := 0x08000000
abbrev saRestart : UInt64 := 0x10000000
abbrev saNodefer : UInt64 := 0x40000000
abbrev saResethand : UInt64 := 0x80000000
abbrev ssOnStack : UInt64 := 1
abbrev ssDisable : UInt64 := 2

/-- set_robust_list/get_robust_list ABI and rseq registration constants. -/
abbrev robustListHeadSize : UInt64 := 24
abbrev rseqAreaSize : UInt64 := 32
abbrev rseqFlagUnregister : UInt64 := 1
abbrev rseqSig : UInt64 := 0x53053053
abbrev sysMembarrier : UInt64 := 283
abbrev membarrierCmdQuery : UInt64 := 0
abbrev membarrierCmdGlobal : UInt64 := 1
abbrev membarrierCmdGlobalExpedited : UInt64 := 2
abbrev membarrierCmdRegisterGlobalExpedited : UInt64 := 4
abbrev membarrierCmdPrivateExpedited : UInt64 := 8
abbrev membarrierCmdRegisterPrivateExpedited : UInt64 := 16
abbrev membarrierCmdPrivateExpeditedSyncCore : UInt64 := 32
abbrev membarrierCmdRegisterPrivateExpeditedSyncCore : UInt64 := 64
abbrev membarrierCmdPrivateExpeditedRseq : UInt64 := 128
abbrev membarrierCmdRegisterPrivateExpeditedRseq : UInt64 := 256
abbrev membarrierCmdGetRegistrations : UInt64 := 512
abbrev membarrierCmdFlagCpu : UInt64 := 1
abbrev membarrierQueryMask : UInt64 := 0x3FF

/-- File-descriptor / pipe2 / dup3 ABI constants. -/
abbrev oCloexec : UInt64 := 0x80000
abbrev oNonblock : UInt64 := 0x800
abbrev oRdonly : UInt64 := 0
abbrev oWronly : UInt64 := 1
abbrev oRdwr : UInt64 := 2
abbrev oAccmode : UInt64 := 3
abbrev oCreat : UInt64 := 0x40
abbrev oTrunc : UInt64 := 0x200
abbrev oAppend : UInt64 := 0x400
abbrev oDirectory : UInt64 := 0x4000
abbrev openatSupportedFlagsMask : UInt64 := oAccmode ||| oCloexec ||| oCreat ||| oTrunc ||| oDirectory ||| oAppend
abbrev openHowSize : Nat := 24
abbrev resolveNoXdev : UInt64 := 0x01
abbrev resolveNoMagiclinks : UInt64 := 0x02
abbrev resolveNoSymlinks : UInt64 := 0x04
abbrev resolveBeneath : UInt64 := 0x08
abbrev resolveInRoot : UInt64 := 0x10
abbrev resolveCached : UInt64 := 0x20
abbrev resolveSupportedFlagsMask : UInt64 := 0x3F
abbrev atRemoveDir : UInt64 := 0x200
abbrev atSymlinkNofollow : UInt64 := 0x100
abbrev renameNoreplace : UInt64 := 1
abbrev renameExchange : UInt64 := 2
abbrev renameWhiteout : UInt64 := 4
abbrev renameSupportedFlagsMask : UInt64 := renameNoreplace ||| renameExchange
abbrev fDupFd : UInt64 := 0
abbrev fGetFd : UInt64 := 1
abbrev fSetFd : UInt64 := 2
abbrev fGetFl : UInt64 := 3
abbrev fSetFl : UInt64 := 4
abbrev fDupFdCloexec : UInt64 := 1030
abbrev fdCloexec : UInt64 := 1
abbrev fcntlSetFlMask : UInt64 := oAppend ||| oNonblock
abbrev ioctlFionclex : UInt64 := 0x5450
abbrev ioctlFioclex : UInt64 := 0x5451
abbrev ioctlFionread : UInt64 := 0x541B
abbrev ioctlFionbio : UInt64 := 0x5421
abbrev pipe2SupportedFlagsMask : UInt64 := oCloexec
abbrev dup3SupportedFlagsMask : UInt64 := oCloexec
abbrev atFdcwd : UInt64 := 0xFFFFFFFFFFFFFF9C
abbrev seekSet : UInt64 := 0
abbrev seekCur : UInt64 := 1
abbrev seekEnd : UInt64 := 2

/-- Linux AArch64 struct stat offsets and regular-file metadata. -/
abbrev statStructSize : Nat := 128
abbrev statDevOffset : Nat := 0
abbrev statInoOffset : Nat := 8
abbrev statModeOffset : Nat := 16
abbrev statNlinkOffset : Nat := 20
abbrev statUidOffset : Nat := 24
abbrev statGidOffset : Nat := 28
abbrev statRdevOffset : Nat := 32
abbrev statSizeOffset : Nat := 48
abbrev statBlksizeOffset : Nat := 56
abbrev statBlocksOffset : Nat := 64
abbrev statFileModeReg : UInt32 := 0x81A4
abbrev statFileModeDir : UInt32 := 0x41ED
abbrev statFileModeLnk : UInt32 := 0xA1FF
abbrev statBlksizeValue : UInt32 := 4096

/-- linux_dirent64 layout, d_type values and alignment helper. -/
abbrev dirent64NameOffset : Nat := 19
abbrev dtUnknown : UInt8 := 0
abbrev dtDir : UInt8 := 4
abbrev dtReg : UInt8 := 8
abbrev dtLnk : UInt8 := 10
def align8 (n : Nat) : Nat := ((n + 7) / 8) * 8
def direntReclen (name : String) : Nat :=
  align8 (dirent64NameOffset + name.toUTF8.toList.length + 1)

def openatFlagsValid (flags : UInt64) : Bool :=
  (flags &&& ~~~openatSupportedFlagsMask) == 0 && (flags &&& oAccmode) != 3

/-- iovec ABI layout and maximum vector count. -/
abbrev iovMaxCount : UInt64 := 1024
abbrev iovSizeBytes : Nat := 16

/-- AArch64 Linux struct msghdr layout. -/
abbrev msghdrSize : Nat := 56
abbrev msghdrNameOffset : Nat := 0
abbrev msghdrNamelenOffset : Nat := 8
abbrev msghdrIovOffset : Nat := 16
abbrev msghdrIovlenOffset : Nat := 24
abbrev msghdrControlOffset : Nat := 32
abbrev msghdrControllenOffset : Nat := 40
abbrev msghdrFlagsOffset : Nat := 48

/-- getrandom flags and deterministic model byte stream. -/
abbrev grndNonblock : UInt64 := 1
abbrev grndRandom : UInt64 := 2
abbrev grndInsecure : UInt64 := 4
abbrev grndValidFlagsMask : UInt64 := 7
def getrandomValidFlags (flags : UInt64) : Bool :=
  (flags &&& ~~~grndValidFlagsMask) == 0
def getrandomByteStep : Nat := 73
def getrandomByteSeed : Nat := 90
def getrandomByte (i : Nat) : UInt8 :=
  UInt8.ofNat ((i * getrandomByteStep + getrandomByteSeed) % 256)

/-- Linux resource-limit identifiers, defaults and rlimit64 accessors. -/
abbrev rlimInfinity : UInt64 := 0xFFFFFFFFFFFFFFFF
abbrev rlimitCpu : UInt64 := 0
abbrev rlimitFsize : UInt64 := 1
abbrev rlimitData : UInt64 := 2
abbrev rlimitStack : UInt64 := 3
abbrev rlimitCore : UInt64 := 4
abbrev rlimitRss : UInt64 := 5
abbrev rlimitNproc : UInt64 := 6
abbrev rlimitNofile : UInt64 := 7
abbrev rlimitMemlock : UInt64 := 8
abbrev rlimitAs : UInt64 := 9
abbrev rlimitLocks : UInt64 := 10
abbrev rlimitSigpending : UInt64 := 11
abbrev rlimitMsgqueue : UInt64 := 12
abbrev rlimitNice : UInt64 := 13
abbrev rlimitRtprio : UInt64 := 14
abbrev rlimitRttime : UInt64 := 15
abbrev rlimitNlimits : UInt64 := 16
abbrev prlimitStructSize : Nat := 16

structure Rlimit where
  cur : UInt64 := rlimInfinity
  max : UInt64 := rlimInfinity
deriving DecidableEq, Repr, Inhabited

def defaultRlimit (resource : UInt64) : Rlimit :=
  if resource == rlimitNofile then { cur := 1024, max := 4096 }
  else if resource == rlimitStack then { cur := 0x800000, max := rlimInfinity }
  else { cur := rlimInfinity, max := rlimInfinity }

def defaultRlimits : List (UInt64 × Rlimit) :=
  (List.range rlimitNlimits.toNat).map (fun i =>
    let resource := UInt64.ofNat i
    (resource, defaultRlimit resource))

def rlimitGet (limits : List (UInt64 × Rlimit)) (resource : UInt64) : Rlimit :=
  match limits.find? (fun e => e.1 == resource) with
  | some e => e.2
  | none => defaultRlimit resource

def rlimitSet (limits : List (UInt64 × Rlimit)) (resource : UInt64) (lim : Rlimit) :
    List (UInt64 × Rlimit) :=
  (limits.filter (fun e => e.1 != resource)) ++ [(resource, lim)]

/-- Linux errno values. -/
abbrev enoent : UInt64 := 2
abbrev enoexec : UInt64 := 8
abbrev eperm : UInt64 := 1
abbrev esrch : UInt64 := 3
abbrev e2big : UInt64 := 7
abbrev eintr : UInt64 := 4
abbrev eagain : UInt64 := 11
abbrev ebadf : UInt64 := 9
abbrev echild : UInt64 := 10
abbrev enomem : UInt64 := 12
abbrev eacces : UInt64 := 13
abbrev ebusy : UInt64 := 16
abbrev eexist : UInt64 := 17
abbrev exdev : UInt64 := 18
abbrev enotdir : UInt64 := 20
abbrev eisdir : UInt64 := 21
abbrev emfile : UInt64 := 24
abbrev espipe : UInt64 := 29
abbrev epipe : UInt64 := 32
abbrev enotempty : UInt64 := 39
abbrev eloop : UInt64 := 40
abbrev eprotonosupport : UInt64 := 93
abbrev esocktnosupport : UInt64 := 94
abbrev eopnotsupp : UInt64 := 95
abbrev eafnosupport : UInt64 := 97
abbrev eaddrinuse : UInt64 := 98
abbrev eisconn : UInt64 := 106
abbrev enotconn : UInt64 := 107
abbrev econnrefused : UInt64 := 111

/-- signalfd4 constants and signalfd_siginfo layout. -/
abbrev sfdCloexec : UInt64 := oCloexec
abbrev sfdNonblock : UInt64 := oNonblock
abbrev signalfdFlagsMask : UInt64 := sfdCloexec ||| sfdNonblock
abbrev signalfdInfoSize : Nat := 128
abbrev ssiSignoOffset : Nat := 0
abbrev ssiErrnoOffset : Nat := 4
abbrev ssiCodeOffset : Nat := 8
abbrev ssiPidOffset : Nat := 12
abbrev ssiUidOffset : Nat := 16

/-- timerfd ABI constants and itimerspec layout. -/
abbrev sysTimerfdCreate : UInt64 := 85
abbrev sysTimerfdSettime : UInt64 := 86
abbrev sysTimerfdGettime : UInt64 := 87
abbrev tfdCloexec : UInt64 := oCloexec
abbrev tfdNonblock : UInt64 := oNonblock
abbrev tfdFlagsMask : UInt64 := tfdCloexec ||| tfdNonblock
abbrev clockRealtime : UInt64 := 0
abbrev clockMonotonic : UInt64 := 1
abbrev clockBoottime : UInt64 := 7
abbrev timerAbstime : UInt64 := 1
abbrev itimerspecSize : Nat := 32
abbrev itimerspecIntervalOffset : Nat := 0
abbrev itimerspecValueOffset : Nat := 16
abbrev nanosPerSec : UInt64 := 1000000000
abbrev clockRealtimeBaseNs : UInt64 := 1700000000000000123
abbrev sysTimerCreate : UInt64 := 107
abbrev sysTimerGettime : UInt64 := 108
abbrev sysTimerGetoverrun : UInt64 := 109
abbrev sysTimerSettime : UInt64 := 110
abbrev sysTimerDelete : UInt64 := 111
abbrev sigeventSize : Nat := 64
abbrev sigeventValueOffset : Nat := 0
abbrev sigeventSignoOffset : Nat := 8
abbrev sigeventNotifyOffset : Nat := 12
abbrev sigeventThreadIdOffset : Nat := 16
abbrev sigevSignal : UInt64 := 0
abbrev sigevNone : UInt64 := 1
abbrev sigevThread : UInt64 := 2
abbrev sigevThreadId : UInt64 := 4
abbrev clockResolutionNs : UInt64 := 1

/-- nanosleep/getitimer/setitimer ABI constants and itimerval/timeval layout. -/
abbrev sysGettimeofday : UInt64 := 169
abbrev sysNanosleep : UInt64 := 101
abbrev sysGetitimer : UInt64 := 102
abbrev sysSetitimer : UInt64 := 103
abbrev sysRtSigsuspend : UInt64 := 133
abbrev sysRtSigpending : UInt64 := 136
abbrev sysRtSigtimedwait : UInt64 := 137
abbrev itimerReal : UInt64 := 0
abbrev itimerVirtual : UInt64 := 1
abbrev itimerProf : UInt64 := 2
abbrev itimerNtimers : UInt64 := 3
abbrev itimervalSize : Nat := 32
abbrev itimervalIntervalOffset : Nat := 0
abbrev itimervalValueOffset : Nat := 16
abbrev microsPerSec : UInt64 := 1000000

/-- Process credential and supplementary group ABI constants. -/
abbrev sysSetregid : UInt64 := 143
abbrev sysSetgid : UInt64 := 144
abbrev sysSetreuid : UInt64 := 145
abbrev sysSetuid : UInt64 := 146
abbrev sysSetresuid : UInt64 := 147
abbrev sysGetresuid : UInt64 := 148
abbrev sysSetresgid : UInt64 := 149
abbrev sysGetresgid : UInt64 := 150
abbrev sysSetfsuid : UInt64 := 151
abbrev sysSetfsgid : UInt64 := 152
abbrev sysGetgroups : UInt64 := 158
abbrev sysSetgroups : UInt64 := 159
abbrev invalidId : UInt64 := 0xFFFFFFFFFFFFFFFF
abbrev maxGroups : Nat := 65536

/-- Resource accounting, sysinfo, times and umask ABI constants. -/
abbrev sysUmask : UInt64 := 166
abbrev sysGetrusage : UInt64 := 165
abbrev sysSysinfo : UInt64 := 179
abbrev sysTimes : UInt64 := 153
abbrev umaskDefault : UInt64 := 0x12
abbrev umaskMask : UInt64 := 0x1FF
abbrev rusageSelf : UInt64 := 0
abbrev rusageChildren : UInt64 := 0xFFFFFFFFFFFFFFFF
abbrev rusageThread : UInt64 := 1
abbrev rusageStructSize : Nat := 144
abbrev rusageUtimeOffset : Nat := 0
abbrev rusageStimeOffset : Nat := 16
abbrev rusageMaxrssOffset : Nat := 32
abbrev rusageMinfltOffset : Nat := 64
abbrev rusageMajfltOffset : Nat := 72
abbrev rusageNsignalsOffset : Nat := 120
abbrev rusageNvcswOffset : Nat := 128
abbrev rusageNivcswOffset : Nat := 136
abbrev sysinfoStructSize : Nat := 112
abbrev sysinfoUptimeOffset : Nat := 0
abbrev sysinfoLoadsOffset : Nat := 8
abbrev sysinfoTotalramOffset : Nat := 32
abbrev sysinfoFreeramOffset : Nat := 40
abbrev sysinfoProcsOffset : Nat := 80
abbrev sysinfoTotalhighOffset : Nat := 88
abbrev sysinfoMemUnitOffset : Nat := 104
abbrev sysinfoTotalRam : UInt64 := 67108864
abbrev sysinfoFreeRam : UInt64 := 33554432
abbrev sysinfoMemUnit : UInt64 := 1
abbrev clockTck : UInt64 := 100
abbrev tmsStructSize : Nat := 32
abbrev tmsUtimeOffset : Nat := 0
abbrev tmsStimeOffset : Nat := 8
abbrev tmsCutimeOffset : Nat := 16
abbrev tmsCstimeOffset : Nat := 24

/-- uname(2) `struct new_utsname` ABI constants (six NUL-padded 65-byte fields). -/
abbrev utsFieldSize : Nat := 65
abbrev utsSysnameOffset : Nat := 0
abbrev utsNodenameOffset : Nat := 65
abbrev utsReleaseOffset : Nat := 130
abbrev utsVersionOffset : Nat := 195
abbrev utsMachineOffset : Nat := 260
abbrev utsDomainnameOffset : Nat := 325
abbrev utsStructSize : Nat := 390
abbrev utsSysname : String := "Linux"
abbrev utsNodename : String := "arm64-model"
abbrev utsRelease : String := "6.18.0-arm64-model"
abbrev utsVersion : String := "#1 SMP PREEMPT arm64-model"
abbrev utsMachine : String := "aarch64"
abbrev utsDomainname : String := "(none)"
abbrev sysSethostname : UInt64 := 161
abbrev sysSetdomainname : UInt64 := 162
abbrev utsHostnameMaxLen : Nat := 64

/-- CPU affinity, CPU-locality and scheduler-yield ABI constants. -/
abbrev sysSchedSetaffinity : UInt64 := 122
abbrev sysSchedGetaffinity : UInt64 := 123
abbrev sysSchedYield : UInt64 := 124
abbrev sysGetcpu : UInt64 := 168
abbrev affinityMaskBytes : Nat := 8
abbrev affinityActiveMask : UInt64 := 1
abbrev affinityCpuId : UInt64 := 0
abbrev affinityNodeId : UInt64 := 0

/-- memfd_create(2) syscall number, flags and task-name limit. -/
abbrev sysMemfdCreate : UInt64 := 279
abbrev sysMemfdSecret : UInt64 := 447
abbrev sysMincore : UInt64 := 232
abbrev sysMremap : UInt64 := 216
abbrev mremapMaymove : UInt64 := 1
abbrev mremapFixed : UInt64 := 2
abbrev mremapDontunmap : UInt64 := 4
abbrev mremapSupportedFlagsMask : UInt64 := 7
abbrev mremapMaxSize : UInt64 := 16777216
abbrev mincorePageSize : UInt64 := 4096
abbrev mincoreMaxLen : UInt64 := 16777216
abbrev mfdCloexec : UInt64 := 1
abbrev mfdAllowSealing : UInt64 := 2
abbrev memfdSupportedFlagsMask : UInt64 := 3
abbrev memfdNameMaxLen : Nat := 249
abbrev fAddSeals : UInt64 := 1033
abbrev fGetSeals : UInt64 := 1034
abbrev fSealSeal : UInt64 := 1
abbrev fSealShrink : UInt64 := 2
abbrev fSealGrow : UInt64 := 4
abbrev fSealWrite : UInt64 := 8
abbrev fSealFutureWrite : UInt64 := 0x10
abbrev fSealExec : UInt64 := 0x20
abbrev fSealSupportedMask : UInt64 := 0x3F

/-- fallocate(47) syscall number, mode flags and accepted mask. -/
abbrev sysFallocate : UInt64 := 47
abbrev fallocKeepSize : UInt64 := 0x01
abbrev fallocPunchHole : UInt64 := 0x02
abbrev fallocZeroRange : UInt64 := 0x10
abbrev fallocSupportedModesMask : UInt64 := 0x13

/-- statfs/fstatfs syscall numbers, 120-byte AArch64 struct layout and values. -/
abbrev sysStatfs : UInt64 := 43
abbrev sysFstatfs : UInt64 := 44
abbrev statfsStructSize : Nat := 120
abbrev statfsTypeOffset : Nat := 0
abbrev statfsBsizeOffset : Nat := 8
abbrev statfsBlocksOffset : Nat := 16
abbrev statfsBfreeOffset : Nat := 24
abbrev statfsBavailOffset : Nat := 32
abbrev statfsFilesOffset : Nat := 40
abbrev statfsFfreeOffset : Nat := 48
abbrev statfsFsidOffset : Nat := 56
abbrev statfsNamelenOffset : Nat := 64
abbrev statfsFrsizeOffset : Nat := 72
abbrev statfsFlagsOffset : Nat := 80
abbrev statfsTypeVal : UInt64 := 0x01021994
abbrev statfsBsize : UInt64 := 4096
abbrev statfsBlocks : UInt64 := 4096
abbrev statfsBfree : UInt64 := 2048
abbrev statfsBavail : UInt64 := 2048
abbrev statfsFiles : UInt64 := 1024
abbrev statfsFfree : UInt64 := 512
abbrev statfsNamelen : UInt64 := 255
abbrev statfsFrsize : UInt64 := 4096
abbrev statfsFlags : UInt64 := 0

/-- close_range(2) syscall number and flag bits. -/
abbrev sysCloseRange : UInt64 := 436
abbrev closeRangeUnshare : UInt64 := 2
abbrev closeRangeCloexec : UInt64 := 4
abbrev closeRangeSupportedFlagsMask : UInt64 := 6

/-- prctl(2) option numbers, task-command size and validated limits. -/
abbrev sysPrctl : UInt64 := 167
abbrev prSetPdeathsig : UInt64 := 1
abbrev prGetPdeathsig : UInt64 := 2
abbrev prGetDumpable : UInt64 := 3
abbrev prSetDumpable : UInt64 := 4
abbrev prSetName : UInt64 := 15
abbrev prGetName : UInt64 := 16
abbrev prSetNoNewPrivs : UInt64 := 38
abbrev prGetNoNewPrivs : UInt64 := 39
abbrev taskCommSize : Nat := 16
abbrev prctlMaxSignal : UInt64 := 64
abbrev prctlDefaultDumpable : UInt64 := 1
abbrev prctlDefaultComm : String := "arm64-model"

/-- Scheduler policy and priority syscall ABI constants. -/
abbrev sysSchedSetparam : UInt64 := 118
abbrev sysSchedSetscheduler : UInt64 := 119
abbrev sysSchedGetscheduler : UInt64 := 120
abbrev sysSchedGetparam : UInt64 := 121
abbrev sysSchedGetPriorityMax : UInt64 := 125
abbrev sysSchedGetPriorityMin : UInt64 := 126
abbrev sysSchedRrGetInterval : UInt64 := 127
abbrev sysSetpriority : UInt64 := 140
abbrev sysGetpriority : UInt64 := 141
abbrev prioProcess : UInt64 := 0
abbrev prioPgrp : UInt64 := 1
abbrev prioUser : UInt64 := 2
abbrev schedOther : UInt64 := 0
abbrev schedFifo : UInt64 := 1
abbrev schedRr : UInt64 := 2
abbrev schedBatch : UInt64 := 3
abbrev schedIdle : UInt64 := 5
abbrev schedParamSize : Nat := 4
abbrev schedRtPriorityMin : UInt64 := 1
abbrev schedRtPriorityMax : UInt64 := 99
abbrev schedRrIntervalNs : UInt64 := 100000000
abbrev sysSchedSetattr : UInt64 := 274
abbrev sysSchedGetattr : UInt64 := 275
abbrev schedAttrSize : Nat := 56
abbrev schedAttrPolicyOffset : Nat := 4
abbrev schedAttrFlagsOffset : Nat := 8
abbrev schedAttrNiceOffset : Nat := 16
abbrev schedAttrPriorityOffset : Nat := 20
abbrev schedAttrUtilMinOffset : Nat := 48
abbrev schedAttrUtilMaxOffset : Nat := 52
abbrev niceMin : Int := -20
abbrev niceMax : Int := 19
abbrev niceRawBase : UInt64 := 20

def schedPolicyValid (policy : UInt64) : Bool :=
  policy == schedOther || policy == schedFifo || policy == schedRr ||
    policy == schedBatch || policy == schedIdle

def schedPolicyRt (policy : UInt64) : Bool :=
  policy == schedFifo || policy == schedRr

def schedPolicyPriorityMin? (policy : UInt64) : Option UInt64 :=
  if schedPolicyRt policy then some schedRtPriorityMin
  else if policy == schedOther || policy == schedBatch || policy == schedIdle then some 0
  else none

def schedPolicyPriorityMax? (policy : UInt64) : Option UInt64 :=
  if schedPolicyRt policy then some schedRtPriorityMax
  else if policy == schedOther || policy == schedBatch || policy == schedIdle then some 0
  else none

def schedPolicyPriorityValid (policy prio : UInt64) : Bool :=
  match schedPolicyPriorityMin? policy, schedPolicyPriorityMax? policy with
  | some lo, some hi => prio >= lo && prio <= hi
  | _, _ => false

/-- Signed 32-bit interpretation of a syscall priority argument. -/
def int32OfUInt64 (v : UInt64) : Int :=
  let lo := (v &&& 0xFFFFFFFF).toNat
  if lo >= 0x80000000 then (lo : Int) - 4294967296 else (lo : Int)

def int32Bits (i : Int) : UInt32 :=
  UInt32.ofNat (((i + 4294967296).toNat) % 4294967296)

def clampNiceValue (v : Int) : Int :=
  if v < niceMin then niceMin else if v > niceMax then niceMax else v

def niceRawValue (nice : Int) : UInt64 :=
  let raw : Int := (niceRawBase.toNat : Int) - nice
  UInt64.ofNat raw.toNat

/-- Encode a task name into a 16-byte NUL-padded Linux `comm` buffer. -/
def taskCommEncoding (s : String) : List UInt8 :=
  let bytes := s.toUTF8.toList.take (taskCommSize - 1)
  bytes ++ List.replicate (taskCommSize - bytes.length) 0

def nsToTicks (ns : UInt64) : UInt64 :=
  (ns / nanosPerSec) * clockTck +
    ((ns % nanosPerSec) * clockTck) / nanosPerSec
def itimerWhichSupported (which : UInt64) : Bool := which < itimerNtimers

def clockIdSupported (clockId : UInt64) : Bool :=
  clockId == clockRealtime || clockId == clockMonotonic || clockId == clockBoottime

/-- Modeled clock value in nanoseconds from a caller-supplied realtime base
    epoch plus `virtualNs` elapsed monotonic time. -/
def clockNowNsWith (base clockId virtualNs : UInt64) : UInt64 :=
  if clockId == clockRealtime then
    if virtualNs > 0xFFFFFFFFFFFFFFFF - base then 0xFFFFFFFFFFFFFFFF
    else base + virtualNs
  else virtualNs

/-- Modeled clock value in nanoseconds from `virtualNs` elapsed time. The
    realtime clock starts at the same epoch as the vDSO clock_gettime model. -/
def clockNowNs (clockId virtualNs : UInt64) : UInt64 :=
  clockNowNsWith clockRealtimeBaseNs clockId virtualNs

/-- eventfd/epoll/statx ABI constants. -/
abbrev efdSemaphore : UInt64 := 1
abbrev efdNonblock : UInt64 := oNonblock
abbrev efdCloexec : UInt64 := oCloexec
abbrev eventfdValidFlagsMask : UInt64 := efdSemaphore ||| efdNonblock ||| efdCloexec
abbrev epollCloexec : UInt64 := oCloexec
abbrev epollCtlAdd : UInt64 := 1
abbrev epollCtlDel : UInt64 := 2
abbrev epollCtlMod : UInt64 := 3
abbrev epollIn : UInt32 := 0x1
abbrev epollOut : UInt32 := 0x4
abbrev epollErr : UInt32 := 0x8
abbrev epollHup : UInt32 := 0x10
abbrev epollRdHup : UInt32 := 0x2000

/-- ppoll/pselect6 ABI constants and fd_set/pollfd layout. -/
abbrev sysInotifyInit1 : UInt64 := 26
abbrev sysInotifyAddWatch : UInt64 := 27
abbrev sysInotifyRmWatch : UInt64 := 28
abbrev inNonblock : UInt64 := 0x800
abbrev inCloexec : UInt64 := 0x80000
abbrev inAccess : UInt32 := 0x1
abbrev inModify : UInt32 := 0x2
abbrev inAttrib : UInt32 := 0x4
abbrev inCloseWrite : UInt32 := 0x8
abbrev inCloseNowrite : UInt32 := 0x10
abbrev inOpen : UInt32 := 0x20
abbrev inMovedFrom : UInt32 := 0x40
abbrev inMovedTo : UInt32 := 0x80
abbrev inCreate : UInt32 := 0x100
abbrev inDelete : UInt32 := 0x200
abbrev inDeleteSelf : UInt32 := 0x400
abbrev inMoveSelf : UInt32 := 0x800
abbrev inUnmount : UInt32 := 0x2000
abbrev inQOverflow : UInt32 := 0x4000
abbrev inIgnored : UInt32 := 0x8000
abbrev inOnlydir : UInt32 := 0x01000000
abbrev inDontFollow : UInt32 := 0x02000000
abbrev inExclUnlink : UInt32 := 0x04000000
abbrev inMaskCreate : UInt32 := 0x10000000
abbrev inMaskAdd : UInt32 := 0x20000000
abbrev inIsdir : UInt32 := 0x40000000
abbrev inOneshot : UInt32 := 0x80000000
abbrev inotifyMaskSupported : UInt32 := 0xF700EFFF
abbrev inotifyEventHeaderSize : Nat := 16
abbrev inotifyNameAlign : Nat := 16
abbrev sysPpoll : UInt64 := 73
abbrev sysPselect6 : UInt64 := 72
abbrev pollIn : UInt32 := 1
abbrev pollOut : UInt32 := 4
abbrev pollErr : UInt32 := 8
abbrev pollHup : UInt32 := 16
abbrev pollNval : UInt32 := 32
abbrev pollfdSize : Nat := 8
abbrev pollfdEventsOffset : Nat := 4
abbrev fdSetBytes : Nat := 128
abbrev fdSetMaxFds : Nat := 1024
abbrev pselectSigsetSize : UInt64 := 8
abbrev epollEventSize : Nat := 16
abbrev epollEventDataOffset : Nat := 8
abbrev statxStructSize : Nat := 256
abbrev statxBasicStats : UInt32 := 0x7ff
abbrev statxReservedMask : UInt32 := 0x80000000
abbrev stxMaskOffset : Nat := 0
abbrev stxBlksizeOffset : Nat := 4
abbrev stxAttributesOffset : Nat := 8
abbrev stxNlinkOffset : Nat := 16
abbrev stxUidOffset : Nat := 20
abbrev stxGidOffset : Nat := 24
abbrev stxModeOffset : Nat := 28
abbrev stxInoOffset : Nat := 32
abbrev stxSizeOffset : Nat := 40
abbrev stxBlocksOffset : Nat := 48
abbrev stxAttributesMaskOffset : Nat := 56

/-- Socket ABI constants (AF_UNIX/AF_INET stream sockets). -/
abbrev afUnix : UInt64 := 1
abbrev afInet : UInt64 := 2
abbrev sockStream : UInt64 := 1
abbrev sockTypeMask : UInt64 := 0xF
abbrev sockCloexec : UInt64 := oCloexec
abbrev sockNonblock : UInt64 := oNonblock
abbrev sockFlagsMask : UInt64 := sockCloexec ||| sockNonblock
abbrev solSocket : UInt64 := 1
abbrev soReuseAddr : UInt64 := 2
abbrev soError : UInt64 := 4
abbrev shutRd : UInt64 := 0
abbrev shutWr : UInt64 := 1
abbrev shutRdwr : UInt64 := 2
abbrev sockaddrInSize : UInt64 := 16
abbrev loopbackAddr : UInt32 := 0x0100007F
abbrev efault : UInt64 := 14
abbrev einval : UInt64 := 22
abbrev enotty : UInt64 := 25
abbrev enodata : UInt64 := 61
abbrev enosys : UInt64 := 38
abbrev erange : UInt64 := 34

/-- faccessat mode bits and accepted mask. -/
abbrev faccessOk : UInt64 := 0
abbrev faccessXok : UInt64 := 1
abbrev faccessWok : UInt64 := 2
abbrev faccessRok : UInt64 := 4
abbrev faccessModeMask : UInt64 := 7

/-- faccessat2/fchmodat2 flags (AT_SYMLINK_NOFOLLOW / AT_EACCESS / AT_EMPTY_PATH). -/
abbrev atEaccess : UInt64 := 0x200
abbrev atEmptyPath : UInt64 := 0x1000

/-- fchmodat2(452) syscall number and accepted flags. -/
abbrev sysFchmodat2 : UInt64 := 452
abbrev fchmodat2SupportedFlagsMask : UInt64 :=
  atSymlinkNofollow ||| atEmptyPath

/-- File mode constants: permission bits, S_IFMT types, defaults and access bits. -/
abbrev statPermMask : UInt32 := 0xFFF
abbrev statSIFReg : UInt32 := 0x8000
abbrev statSIFDir : UInt32 := 0x4000
abbrev statSIFLnk : UInt32 := 0xA000
abbrev defaultFilePerm : UInt32 := 0x1A4
abbrev defaultDirPerm : UInt32 := 0x1ED
abbrev permExec : UInt32 := 1
abbrev permWrite : UInt32 := 2
abbrev permRead : UInt32 := 4
abbrev faccessat2SupportedFlagsMask : UInt64 :=
  atSymlinkNofollow ||| atEaccess ||| atEmptyPath

/-- Linux returns negative errno values as two's complement 64-bit values. -/
abbrev clone3SupportedFlagsMask : UInt64 :=
  cloneVm ||| cloneFs ||| cloneFiles ||| cloneSighand ||| cloneThread |||
  cloneSetTls ||| cloneParentSetTid ||| cloneChildClearTid ||| cloneChildSetTid
abbrev execveatSupportedFlagsMask : UInt64 := atSymlinkNofollow ||| atEmptyPath

def errnoValue (e : UInt64) : UInt64 := 0 - e

def isError (v : UInt64) : Bool := v >= 0x8000000000000000

/-- Validate waitid arguments; returns the Linux errno to report, if any. -/
def waitidArgError? (idtype selectId infop options : UInt64) : Option UInt64 :=
  if infop == 0 then some efault
  else if (options &&& ~~~waitidSupportedOptionsMask) != 0 then some einval
  else if (options &&& waitExited) == 0 then some einval
  else if idtype == waitidPAll then none
  else if idtype == waitidPPid || idtype == waitidPPgid then
    if selectId == 0 || isError selectId then some einval else none
  else some einval

def errnoOf (v : UInt64) : UInt64 := 0 - v


/-- chroot/pivot_root/setns/ptrace/syslog/quotactl/kexec/module/move_pages core ABI. -/
abbrev eio : UInt64 := 5
abbrev sysPivotRoot : UInt64 := 41
abbrev sysChroot : UInt64 := 51
abbrev sysQuotactl : UInt64 := 60
abbrev sysKexecLoad : UInt64 := 104
abbrev sysInitModule : UInt64 := 105
abbrev sysDeleteModule : UInt64 := 106
abbrev sysSyslog : UInt64 := 116
abbrev sysPtrace : UInt64 := 117
abbrev sysMovePages : UInt64 := 239
abbrev sysSetns : UInt64 := 268
abbrev sysKexecFileLoad : UInt64 := 294
abbrev sysFinitModule : UInt64 := 313

abbrev ptraceTraceme : UInt64 := 0
abbrev ptracePeekText : UInt64 := 1
abbrev ptracePeekData : UInt64 := 2
abbrev ptracePokeText : UInt64 := 4
abbrev ptracePokeData : UInt64 := 5
abbrev ptraceCont : UInt64 := 7
abbrev ptraceKill : UInt64 := 8
abbrev ptraceAttach : UInt64 := 16
abbrev ptraceDetach : UInt64 := 17
abbrev ptraceSeize : UInt64 := 16902

def ptraceRequestValid (req : UInt64) : Bool :=
  req == ptraceTraceme || req == ptracePeekText || req == ptracePeekData ||
  req == ptracePokeText || req == ptracePokeData || req == ptraceCont ||
  req == ptraceKill || req == ptraceAttach || req == ptraceDetach ||
  req == ptraceSeize

abbrev syslogActionClose : UInt64 := 0
abbrev syslogActionOpen : UInt64 := 1
abbrev syslogActionRead : UInt64 := 2
abbrev syslogActionReadAll : UInt64 := 3
abbrev syslogActionReadClear : UInt64 := 4
abbrev syslogActionClear : UInt64 := 5
abbrev syslogActionConsoleOff : UInt64 := 6
abbrev syslogActionConsoleOn : UInt64 := 7
abbrev syslogActionConsoleLevel : UInt64 := 8
abbrev syslogActionSizeUnread : UInt64 := 9
abbrev syslogActionSizeBuffer : UInt64 := 10
abbrev syslogBufferCapacity : UInt64 := 4096
abbrev syslogDefaultLength : UInt64 := 23
abbrev syslogDefaultMessage : String := "arm64-model kernel log\n"

def syslogActionValid (action : UInt64) : Bool :=
  action <= syslogActionSizeBuffer

abbrev quotaSync : UInt64 := 0x800001
abbrev quotaOn : UInt64 := 0x800002
abbrev quotaOff : UInt64 := 0x800003
abbrev quotaGetInfo : UInt64 := 0x800005
abbrev quotaSetInfo : UInt64 := 0x800006
abbrev quotaGetQuota : UInt64 := 0x800007
abbrev quotaSetQuota : UInt64 := 0x800008
abbrev quotaGetNextQuota : UInt64 := 0x800009
abbrev quotaCmdShift : UInt64 := 8
abbrev quotaTypeMask : UInt64 := 0xFF
abbrev quotaMaxType : UInt64 := 2

def quotaCmdValid (cmd : UInt64) : Bool :=
  let base := cmd >>> quotaCmdShift
  let qtype := cmd &&& quotaTypeMask
  qtype <= quotaMaxType &&
    (base == quotaSync || base == quotaOn || base == quotaOff ||
     base == quotaGetInfo || base == quotaSetInfo || base == quotaGetQuota ||
     base == quotaSetQuota || base == quotaGetNextQuota)

abbrev kexecArchMask : UInt64 := 0xFFFF0000
abbrev kexecArchAarch64 : UInt64 := 0x00B70000
abbrev kexecLoadFlagsMask : UInt64 := 0x00000007
abbrev kexecMaxSegments : UInt64 := 64
abbrev kexecFileSupportedFlagsMask : UInt64 := 0x00000007

abbrev moduleInitIgnoreModversions : UInt64 := 1
abbrev moduleInitIgnoreVermagic : UInt64 := 2
abbrev moduleInitCompressedFile : UInt64 := 4
abbrev moduleInitSupportedFlagsMask : UInt64 := 7
abbrev deleteModuleONonblock : UInt64 := 0x800
abbrev deleteModuleOTrunc : UInt64 := 0x200
abbrev deleteModuleSupportedFlagsMask : UInt64 := 0xA00
abbrev moduleNameMaxLen : UInt64 := 64

abbrev movePagesMFMove : UInt64 := 2
abbrev movePagesMFMoveAll : UInt64 := 4
abbrev movePagesSupportedFlagsMask : UInt64 := 6
abbrev movePagesMaxCount : UInt64 := 1024
abbrev movePagesMaxNode : UInt64 := 64


/-- SysV IPC core ABI constants. -/
abbrev sysMsgget : UInt64 := 186
abbrev sysMsgctl : UInt64 := 187
abbrev sysMsgrcv : UInt64 := 188
abbrev sysMsgsnd : UInt64 := 189
abbrev sysSemget : UInt64 := 190
abbrev sysSemctl : UInt64 := 191
abbrev sysSemtimedop : UInt64 := 192
abbrev sysSemop : UInt64 := 193
abbrev sysShmget : UInt64 := 194
abbrev sysShmctl : UInt64 := 195
abbrev sysShmat : UInt64 := 196
abbrev sysShmdt : UInt64 := 197
abbrev sysSemtimedopTime64 : UInt64 := 420

abbrev ipcPrivate : UInt64 := 0
abbrev ipcCreat : UInt64 := 512
abbrev ipcExcl : UInt64 := 1024
abbrev ipcNowait : UInt64 := 2048
abbrev ipcModeMask : UInt64 := 511
abbrev ipcGetFlagsMask : UInt64 := 511 ||| 512 ||| 1024
abbrev ipcRmid : UInt64 := 0
abbrev ipcSet : UInt64 := 1
abbrev ipcStat : UInt64 := 2
abbrev ipcInfo : UInt64 := 3
abbrev msgNoerror : UInt64 := 4096
abbrev msgExcept : UInt64 := 8192
abbrev msgMaxBytes : UInt64 := 8192
abbrev msgQueueBytes : UInt64 := 16384
abbrev semGetpid : UInt64 := 11
abbrev semGetval : UInt64 := 12
abbrev semGetall : UInt64 := 13
abbrev semGetncnt : UInt64 := 14
abbrev semGetzcnt : UInt64 := 15
abbrev semSetval : UInt64 := 16
abbrev semSetall : UInt64 := 17
abbrev semMaxValue : UInt64 := 32767
abbrev semMaxCount : UInt64 := 256
abbrev semMaxOps : UInt64 := 500
abbrev semBufSize : UInt64 := 8
abbrev semBufNumOffset : UInt64 := 0
abbrev semBufOpOffset : UInt64 := 4
abbrev shmRdonly : UInt64 := 4096
abbrev shmRnd : UInt64 := 8192
abbrev shmRemap : UInt64 := 16384
abbrev shmExec : UInt64 := 32768
abbrev shmAttachBase : UInt64 := 1073741824
abbrev shmAttachStride : UInt64 := 4096
abbrev shmMaxSize : UInt64 := 268435456


/-- Message queues, fanotify, userfaultfd, bpf and perf_event_open ABI. -/
abbrev sysMqOpen : UInt64 := 180
abbrev sysMqUnlink : UInt64 := 181
abbrev sysMqTimedsend : UInt64 := 182
abbrev sysMqTimedreceive : UInt64 := 183
abbrev sysMqNotify : UInt64 := 184
abbrev sysMqGetsetattr : UInt64 := 185
abbrev sysMqTimedsendTime64 : UInt64 := 418
abbrev sysMqTimedreceiveTime64 : UInt64 := 419
abbrev sysPerfEventOpen : UInt64 := 241
abbrev sysFanotifyInit : UInt64 := 262
abbrev sysFanotifyMark : UInt64 := 263
abbrev sysBpf : UInt64 := 280
abbrev sysUserfaultfd : UInt64 := 282
abbrev oExcl : UInt64 := 128
abbrev emsgsize : UInt64 := 90
abbrev mqOpenSupportedFlagsMask : UInt64 := 526531
abbrev mqMaxPriority : UInt64 := 32768
abbrev mqDefaultMaxmsg : UInt64 := 10
abbrev mqDefaultMsgsize : UInt64 := 8192
abbrev mqMaxMsgsize : UInt64 := 65536
abbrev fanCloexec : UInt64 := 1
abbrev fanNonblock : UInt64 := 2
abbrev fanClassContent : UInt64 := 4
abbrev fanClassPreContent : UInt64 := 8
abbrev fanInitSupportedFlagsMask : UInt64 := 63
abbrev fanEventFlagsMask : UInt64 := 559107
abbrev fanMarkAdd : UInt64 := 1
abbrev fanMarkRemove : UInt64 := 2
abbrev fanMarkDontFollow : UInt64 := 4
abbrev fanMarkOnlydir : UInt64 := 8
abbrev fanMarkMount : UInt64 := 16
abbrev fanMarkIgnoredMask : UInt64 := 32
abbrev fanMarkIgnoredSurvModify : UInt64 := 64
abbrev fanMarkFlush : UInt64 := 128
abbrev fanMarkSupportedFlagsMask : UInt64 := 255
abbrev uffdUserModeOnly : UInt64 := 1
abbrev userfaultfdSupportedFlagsMask : UInt64 := 526337
abbrev bpfMapCreate : UInt64 := 0
abbrev bpfMapLookupElem : UInt64 := 1
abbrev bpfMapUpdateElem : UInt64 := 2
abbrev bpfMapDeleteElem : UInt64 := 3
abbrev bpfMapGetNextKey : UInt64 := 4
abbrev bpfProgLoad : UInt64 := 5
abbrev bpfMapFreeze : UInt64 := 22
abbrev bpfUpdateAny : UInt64 := 0
abbrev bpfUpdateNoexist : UInt64 := 1
abbrev bpfUpdateExist : UInt64 := 2
abbrev bpfUpdateSupportedFlagsMask : UInt64 := 3
abbrev bpfMaxInsns : UInt64 := 4096
abbrev bpfMaxEntries : UInt64 := 1024
abbrev bpfMapTypeMax : UInt64 := 6
abbrev bpfProgTypeMax : UInt64 := 30
abbrev bpfMapAttrMinSize : UInt64 := 32
abbrev bpfProgAttrMinSize : UInt64 := 72
abbrev perfAttrMinSize : UInt64 := 64
abbrev perfSupportedFlagsMask : UInt64 := 15
abbrev perfTypeMax : UInt64 := 30
abbrev perfMaxCpu : UInt64 := 1024

end Arm64User.Linux
