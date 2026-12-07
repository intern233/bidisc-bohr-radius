import RightAnchorJoin2

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Right

theorem get72 : getRow rows 72 = row72 := getRow_of_fn rowAt 72 161 (by decide)
theorem prefix73 : CheckedPrefix (rowOK par rows) (rowSum rows) 73 99999999999999999999999999999999999976227995242620105357338256841427847184816736 :=
  prefix_succ (rowOK par rows) (rowSum rows) 72 99999999999999999999999999999999999921866151282348663444564842397173441626514787 54361843960271441912773414444254405558301949 prefix72
    (checked_from_rows par rows 72 row72 row71 row70 get72 get71 get70 (directOK_of_stream par 72 row72 row71 row70 (by decide) rfl rfl rfl ((streamOK_kernel par 72 row72 row71 row70).trans localOK72)))
    (sum_from_row rows 72 row72 54361843960271441912773414444254405558301949 get72 rfl localSum72)
theorem get73 : getRow rows 73 = row73 := getRow_of_fn rowAt 73 161 (by decide)
theorem prefix74 : CheckedPrefix (rowOK par rows) (rowSum rows) 74 99999999999999999999999999999999999992751994683467558246734216775200251861754338 :=
  prefix_succ (rowOK par rows) (rowSum rows) 73 99999999999999999999999999999999999976227995242620105357338256841427847184816736 16523999440847452889395959933772404676937602 prefix73
    (checked_from_rows par rows 73 row73 row72 row71 get73 get72 get71 (directOK_of_stream par 73 row73 row72 row71 (by decide) rfl rfl rfl ((streamOK_kernel par 73 row73 row72 row71).trans localOK73)))
    (sum_from_row rows 73 row73 16523999440847452889395959933772404676937602 get73 rfl localSum73)
theorem get74 : getRow rows 74 = row74 := getRow_of_fn rowAt 74 161 (by decide)
theorem prefix75 : CheckedPrefix (rowOK par rows) (rowSum rows) 75 99999999999999999999999999999999999997785873932682418727872634826449859197045040 :=
  prefix_succ (rowOK par rows) (rowSum rows) 74 99999999999999999999999999999999999992751994683467558246734216775200251861754338 5033879249214860481138418051249607335290702 prefix74
    (checked_from_rows par rows 74 row74 row73 row72 get74 get73 get72 (directOK_of_stream par 74 row74 row73 row72 (by decide) rfl rfl rfl ((streamOK_kernel par 74 row74 row73 row72).trans localOK74)))
    (sum_from_row rows 74 row74 5033879249214860481138418051249607335290702 get74 rfl localSum74)
theorem get75 : getRow rows 75 = row75 := getRow_of_fn rowAt 75 161 (by decide)
theorem prefix76 : CheckedPrefix (rowOK par rows) (rowSum rows) 76 99999999999999999999999999999999999999323673201371699761274023222937349916024954 :=
  prefix_succ (rowOK par rows) (rowSum rows) 75 99999999999999999999999999999999999997785873932682418727872634826449859197045040 1537799268689281033401388396487490718979914 prefix75
    (checked_from_rows par rows 75 row75 row74 row73 get75 get74 get73 (directOK_of_stream par 75 row75 row74 row73 (by decide) rfl rfl rfl ((streamOK_kernel par 75 row75 row74 row73).trans localOK75)))
    (sum_from_row rows 75 row75 1537799268689281033401388396487490718979914 get75 rfl localSum75)
theorem get76 : getRow rows 76 = row76 := getRow_of_fn rowAt 76 161 (by decide)
theorem prefix77 : CheckedPrefix (rowOK par rows) (rowSum rows) 77 99999999999999999999999999999999999999793760370986899148723585455229226016430487 :=
  prefix_succ (rowOK par rows) (rowSum rows) 76 99999999999999999999999999999999999999323673201371699761274023222937349916024954 470087169615199387449562232291876100405533 prefix76
    (checked_from_rows par rows 76 row76 row75 row74 get76 get75 get74 (directOK_of_stream par 76 row76 row75 row74 (by decide) rfl rfl rfl ((streamOK_kernel par 76 row76 row75 row74).trans localOK76)))
    (sum_from_row rows 76 row76 470087169615199387449562232291876100405533 get76 rfl localSum76)
theorem get77 : getRow rows 77 = row77 := getRow_of_fn rowAt 77 161 (by decide)
theorem prefix78 : CheckedPrefix (rowOK par rows) (rowSum rows) 78 99999999999999999999999999999999999999937229200132523386629781818675842559378979 :=
  prefix_succ (rowOK par rows) (rowSum rows) 77 99999999999999999999999999999999999999793760370986899148723585455229226016430487 143468829145624237906196363446616542948492 prefix77
    (checked_from_rows par rows 77 row77 row76 row75 get77 get76 get75 (directOK_of_stream par 77 row77 row76 row75 (by decide) rfl rfl rfl ((streamOK_kernel par 77 row77 row76 row75).trans localOK77)))
    (sum_from_row rows 77 row77 143468829145624237906196363446616542948492 get77 rfl localSum77)
theorem get78 : getRow rows 78 = row78 := getRow_of_fn rowAt 78 161 (by decide)
theorem prefix79 : CheckedPrefix (rowOK par rows) (rowSum rows) 79 99999999999999999999999999999999999999980916597719011228423761266811695161671274 :=
  prefix_succ (rowOK par rows) (rowSum rows) 78 99999999999999999999999999999999999999937229200132523386629781818675842559378979 43687397586487841793979448135852602292295 prefix78
    (checked_from_rows par rows 78 row78 row77 row76 get78 get77 get76 (directOK_of_stream par 78 row78 row77 row76 (by decide) rfl rfl rfl ((streamOK_kernel par 78 row78 row77 row76).trans localOK78)))
    (sum_from_row rows 78 row78 43687397586487841793979448135852602292295 get78 rfl localSum78)
theorem get79 : getRow rows 79 = row79 := getRow_of_fn rowAt 79 161 (by decide)
theorem prefix80 : CheckedPrefix (rowOK par rows) (rowSum rows) 80 99999999999999999999999999999999999999994197970066810179514194836808048642316002 :=
  prefix_succ (rowOK par rows) (rowSum rows) 79 99999999999999999999999999999999999999980916597719011228423761266811695161671274 13281372347798951090433569996353480644728 prefix79
    (checked_from_rows par rows 79 row79 row78 row77 get79 get78 get77 (directOK_of_stream par 79 row79 row78 row77 (by decide) rfl rfl rfl ((streamOK_kernel par 79 row79 row78 row77).trans localOK79)))
    (sum_from_row rows 79 row79 13281372347798951090433569996353480644728 get79 rfl localSum79)
theorem get80 : getRow rows 80 = row80 := getRow_of_fn rowAt 80 161 (by decide)
theorem prefix81 : CheckedPrefix (rowOK par rows) (rowSum rows) 81 99999999999999999999999999999999999999998234118278624732731907229257194076774165 :=
  prefix_succ (rowOK par rows) (rowSum rows) 80 99999999999999999999999999999999999999994197970066810179514194836808048642316002 4036148211814553217712392449145434458163 prefix80
    (checked_from_rows par rows 80 row80 row79 row78 get80 get79 get78 (directOK_of_stream par 80 row80 row79 row78 (by decide) rfl rfl rfl ((streamOK_kernel par 80 row80 row79 row78).trans localOK80)))
    (sum_from_row rows 80 row80 4036148211814553217712392449145434458163 get80 rfl localSum80)
theorem get81 : getRow rows 81 = row81 := getRow_of_fn rowAt 81 161 (by decide)
theorem prefix82 : CheckedPrefix (rowOK par rows) (rowSum rows) 82 99999999999999999999999999999999999999999461775665850001564233442678945514148577 :=
  prefix_succ (rowOK par rows) (rowSum rows) 81 99999999999999999999999999999999999999998234118278624732731907229257194076774165 1227657387225268832326213421751437374412 prefix81
    (checked_from_rows par rows 81 row81 row80 row79 get81 get80 get79 (directOK_of_stream par 81 row81 row80 row79 (by decide) rfl rfl rfl ((streamOK_kernel par 81 row81 row80 row79).trans localOK81)))
    (sum_from_row rows 81 row81 1227657387225268832326213421751437374412 get81 rfl localSum81)
theorem get82 : getRow rows 82 = row82 := getRow_of_fn rowAt 82 161 (by decide)
theorem prefix83 : CheckedPrefix (rowOK par rows) (rowSum rows) 83 99999999999999999999999999999999999999999835771587197998675202659169895676760363 :=
  prefix_succ (rowOK par rows) (rowSum rows) 82 99999999999999999999999999999999999999999461775665850001564233442678945514148577 373995921347997110969216490950162611786 prefix82
    (checked_from_rows par rows 82 row82 row81 row80 get82 get81 get80 (directOK_of_stream par 82 row82 row81 row80 (by decide) rfl rfl rfl ((streamOK_kernel par 82 row82 row81 row80).trans localOK82)))
    (sum_from_row rows 82 row82 373995921347997110969216490950162611786 get82 rfl localSum82)
theorem get83 : getRow rows 83 = row83 := getRow_of_fn rowAt 83 161 (by decide)
theorem prefix84 : CheckedPrefix (rowOK par rows) (rowSum rows) 84 99999999999999999999999999999999999999999949881234436530726963890159357971548007 :=
  prefix_succ (rowOK par rows) (rowSum rows) 83 99999999999999999999999999999999999999999835771587197998675202659169895676760363 114109647238532051761230989462294787644 prefix83
    (checked_from_rows par rows 83 row83 row82 row81 get83 get82 get81 (directOK_of_stream par 83 row83 row82 row81 (by decide) rfl rfl rfl ((streamOK_kernel par 83 row83 row82 row81).trans localOK83)))
    (sum_from_row rows 83 row83 114109647238532051761230989462294787644 get83 rfl localSum83)
theorem get84 : getRow rows 84 = row84 := getRow_of_fn rowAt 84 161 (by decide)
theorem prefix85 : CheckedPrefix (rowOK par rows) (rowSum rows) 85 99999999999999999999999999999999999999999984724018893705006166368750069012971345 :=
  prefix_succ (rowOK par rows) (rowSum rows) 84 99999999999999999999999999999999999999999949881234436530726963890159357971548007 34842784457174279202478590711041423338 prefix84
    (checked_from_rows par rows 84 row84 row83 row82 get84 get83 get82 (directOK_of_stream par 84 row84 row83 row82 (by decide) rfl rfl rfl ((streamOK_kernel par 84 row84 row83 row82).trans localOK84)))
    (sum_from_row rows 84 row84 34842784457174279202478590711041423338 get84 rfl localSum84)
theorem get85 : getRow rows 85 = row85 := getRow_of_fn rowAt 85 161 (by decide)
theorem prefix86 : CheckedPrefix (rowOK par rows) (rowSum rows) 86 99999999999999999999999999999999999999999995353653511815661795286477595663844691 :=
  prefix_succ (rowOK par rows) (rowSum rows) 85 99999999999999999999999999999999999999999984724018893705006166368750069012971345 10629634618110655628917727526650873346 prefix85
    (checked_from_rows par rows 85 row85 row84 row83 get85 get84 get83 (directOK_of_stream par 85 row85 row84 row83 (by decide) rfl rfl rfl ((streamOK_kernel par 85 row85 row84 row83).trans localOK85)))
    (sum_from_row rows 85 row85 10629634618110655628917727526650873346 get85 rfl localSum85)
theorem get86 : getRow rows 86 = row86 := getRow_of_fn rowAt 86 161 (by decide)
theorem prefix87 : CheckedPrefix (rowOK par rows) (rowSum rows) 87 99999999999999999999999999999999999999999998588612442098799862529299626502584419 :=
  prefix_succ (rowOK par rows) (rowSum rows) 86 99999999999999999999999999999999999999999995353653511815661795286477595663844691 3234958930283138067242822030838739728 prefix86
    (checked_from_rows par rows 86 row86 row85 row84 get86 get85 get84 (directOK_of_stream par 86 row86 row85 row84 (by decide) rfl rfl rfl ((streamOK_kernel par 86 row86 row85 row84).trans localOK86)))
    (sum_from_row rows 86 row86 3234958930283138067242822030838739728 get86 rfl localSum86)
theorem get87 : getRow rows 87 = row87 := getRow_of_fn rowAt 87 161 (by decide)
theorem prefix88 : CheckedPrefix (rowOK par rows) (rowSum rows) 88 99999999999999999999999999999999999999999999571076859398701378675166827383895431 :=
  prefix_succ (rowOK par rows) (rowSum rows) 87 99999999999999999999999999999999999999999998588612442098799862529299626502584419 982464417299901516145867200881311012 prefix87
    (checked_from_rows par rows 87 row87 row86 row85 get87 get86 get85 (directOK_of_stream par 87 row87 row86 row85 (by decide) rfl rfl rfl ((streamOK_kernel par 87 row87 row86 row85).trans localOK87)))
    (sum_from_row rows 87 row87 982464417299901516145867200881311012 get87 rfl localSum87)
theorem get88 : getRow rows 88 = row88 := getRow_of_fn rowAt 88 161 (by decide)
theorem prefix89 : CheckedPrefix (rowOK par rows) (rowSum rows) 89 99999999999999999999999999999999999999999999869445495541563476982814603685723214 :=
  prefix_succ (rowOK par rows) (rowSum rows) 88 99999999999999999999999999999999999999999999571076859398701378675166827383895431 298368636142862098307647776301827783 prefix88
    (checked_from_rows par rows 88 row88 row87 row86 get88 get87 get86 (directOK_of_stream par 88 row88 row87 row86 (by decide) rfl rfl rfl ((streamOK_kernel par 88 row88 row87 row86).trans localOK88)))
    (sum_from_row rows 88 row88 298368636142862098307647776301827783 get88 rfl localSum88)
theorem get89 : getRow rows 89 = row89 := getRow_of_fn rowAt 89 161 (by decide)
theorem prefix90 : CheckedPrefix (rowOK par rows) (rowSum rows) 90 99999999999999999999999999999999999999999999960206320122021135776146843676093932 :=
  prefix_succ (rowOK par rows) (rowSum rows) 89 99999999999999999999999999999999999999999999869445495541563476982814603685723214 90760824580457658793332239990370718 prefix89
    (checked_from_rows par rows 89 row89 row88 row87 get89 get88 get87 (directOK_of_stream par 89 row89 row88 row87 (by decide) rfl rfl rfl ((streamOK_kernel par 89 row89 row88 row87).trans localOK89)))
    (sum_from_row rows 89 row89 90760824580457658793332239990370718 get89 rfl localSum89)
theorem get90 : getRow rows 90 = row90 := getRow_of_fn rowAt 90 161 (by decide)
theorem prefix91 : CheckedPrefix (rowOK par rows) (rowSum rows) 91 99999999999999999999999999999999999999999999987864453679866111536183887153358823 :=
  prefix_succ (rowOK par rows) (rowSum rows) 90 99999999999999999999999999999999999999999999960206320122021135776146843676093932 27658133557844975760037043477264891 prefix90
    (checked_from_rows par rows 90 row90 row89 row88 get90 get89 get88 (directOK_of_stream par 90 row90 row89 row88 (by decide) rfl rfl rfl ((streamOK_kernel par 90 row90 row89 row88).trans localOK90)))
    (sum_from_row rows 90 row90 27658133557844975760037043477264891 get90 rfl localSum90)
theorem get91 : getRow rows 91 = row91 := getRow_of_fn rowAt 91 161 (by decide)
theorem prefix92 : CheckedPrefix (rowOK par rows) (rowSum rows) 92 99999999999999999999999999999999999999999999996300943295011901875151764545827151 :=
  prefix_succ (rowOK par rows) (rowSum rows) 91 99999999999999999999999999999999999999999999987864453679866111536183887153358823 8436489615145790338967877392468328 prefix91
    (checked_from_rows par rows 91 row91 row90 row89 get91 get90 get89 (directOK_of_stream par 91 row91 row90 row89 (by decide) rfl rfl rfl ((streamOK_kernel par 91 row91 row90 row89).trans localOK91)))
    (sum_from_row rows 91 row91 8436489615145790338967877392468328 get91 rfl localSum91)
theorem get92 : getRow rows 92 = row92 := getRow_of_fn rowAt 92 161 (by decide)
theorem prefix93 : CheckedPrefix (rowOK par rows) (rowSum rows) 93 99999999999999999999999999999999999999999999998873798612291686459746470734673184 :=
  prefix_succ (rowOK par rows) (rowSum rows) 92 99999999999999999999999999999999999999999999996300943295011901875151764545827151 2572855317279784584594706188846033 prefix92
    (checked_from_rows par rows 92 row92 row91 row90 get92 get91 get90 (directOK_of_stream par 92 row92 row91 row90 (by decide) rfl rfl rfl ((streamOK_kernel par 92 row92 row91 row90).trans localOK92)))
    (sum_from_row rows 92 row92 2572855317279784584594706188846033 get92 rfl localSum92)
theorem get93 : getRow rows 93 = row93 := getRow_of_fn rowAt 93 161 (by decide)
theorem prefix94 : CheckedPrefix (rowOK par rows) (rowSum rows) 94 99999999999999999999999999999999999999999999999657567550510173681959249893691508 :=
  prefix_succ (rowOK par rows) (rowSum rows) 93 99999999999999999999999999999999999999999999998873798612291686459746470734673184 783768938218487222212779159018324 prefix93
    (checked_from_rows par rows 93 row93 row92 row91 get93 get92 get91 (directOK_of_stream par 93 row93 row92 row91 (by decide) rfl rfl rfl ((streamOK_kernel par 93 row93 row92 row91).trans localOK93)))
    (sum_from_row rows 93 row93 783768938218487222212779159018324 get93 rfl localSum93)
theorem get94 : getRow rows 94 = row94 := getRow_of_fn rowAt 94 161 (by decide)
theorem prefix95 : CheckedPrefix (rowOK par rows) (rowSum rows) 95 99999999999999999999999999999999999999999999999895973612929939880266836581944143 :=
  prefix_succ (rowOK par rows) (rowSum rows) 94 99999999999999999999999999999999999999999999999657567550510173681959249893691508 238406062419766198307586688252635 prefix94
    (checked_from_rows par rows 94 row94 row93 row92 get94 get93 get92 (directOK_of_stream par 94 row94 row93 row92 (by decide) rfl rfl rfl ((streamOK_kernel par 94 row94 row93 row92).trans localOK94)))
    (sum_from_row rows 94 row94 238406062419766198307586688252635 get94 rfl localSum94)
theorem get95 : getRow rows 95 = row95 := getRow_of_fn rowAt 95 161 (by decide)
theorem prefix96 : CheckedPrefix (rowOK par rows) (rowSum rows) 96 99999999999999999999999999999999999999999999999968392778866785298530594490129201 :=
  prefix_succ (rowOK par rows) (rowSum rows) 95 99999999999999999999999999999999999999999999999895973612929939880266836581944143 72419165936845418263757908185058 prefix95
    (checked_from_rows par rows 95 row95 row94 row93 get95 get94 get93 (directOK_of_stream par 95 row95 row94 row93 (by decide) rfl rfl rfl ((streamOK_kernel par 95 row95 row94 row93).trans localOK95)))
    (sum_from_row rows 95 row95 72419165936845418263757908185058 get95 rfl localSum95)
end BidiscBohr.Anchor.Right
