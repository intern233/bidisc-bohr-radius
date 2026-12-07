import LeftAnchorJoin2

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Left

theorem get72 : getRow rows 72 = row72 := getRow_of_fn rowAt 72 161 (by decide)
theorem prefix73 : CheckedPrefix (rowOK par rows) (rowSum rows) 73 99999999999999999999999999999999999976227995242620105357338256808545542365518081 :=
  prefix_succ (rowOK par rows) (rowSum rows) 72 99999999999999999999999999999999999921866151282348663444564842364291000684308834 54361843960271441912773414444254541681209247 prefix72
    (checked_from_rows par rows 72 row72 row71 row70 get72 get71 get70 (directOK_of_stream par 72 row72 row71 row70 (by decide) rfl rfl rfl ((streamOK_kernel par 72 row72 row71 row70).trans localOK72)))
    (sum_from_row rows 72 row72 54361843960271441912773414444254541681209247 get72 rfl localSum72)
theorem get73 : getRow rows 73 = row73 := getRow_of_fn rowAt 73 161 (by decide)
theorem prefix74 : CheckedPrefix (rowOK par rows) (rowSum rows) 74 99999999999999999999999999999999999992751994683467558246734216742317973906713757 :=
  prefix_succ (rowOK par rows) (rowSum rows) 73 99999999999999999999999999999999999976227995242620105357338256808545542365518081 16523999440847452889395959933772431541195676 prefix73
    (checked_from_rows par rows 73 row73 row72 row71 get73 get72 get71 (directOK_of_stream par 73 row73 row72 row71 (by decide) rfl rfl rfl ((streamOK_kernel par 73 row73 row72 row71).trans localOK73)))
    (sum_from_row rows 73 row73 16523999440847452889395959933772431541195676 get73 rfl localSum73)
theorem get74 : getRow rows 74 = row74 := getRow_of_fn rowAt 74 161 (by decide)
theorem prefix75 : CheckedPrefix (rowOK par rows) (rowSum rows) 75 99999999999999999999999999999999999997785873932682418727872634793567579476304071 :=
  prefix_succ (rowOK par rows) (rowSum rows) 74 99999999999999999999999999999999999992751994683467558246734216742317973906713757 5033879249214860481138418051249605569590314 prefix74
    (checked_from_rows par rows 74 row74 row73 row72 get74 get73 get72 (directOK_of_stream par 74 row74 row73 row72 (by decide) rfl rfl rfl ((streamOK_kernel par 74 row74 row73 row72).trans localOK74)))
    (sum_from_row rows 74 row74 5033879249214860481138418051249605569590314 get74 rfl localSum74)
theorem get75 : getRow rows 75 = row75 := getRow_of_fn rowAt 75 161 (by decide)
theorem prefix76 : CheckedPrefix (rowOK par rows) (rowSum rows) 76 99999999999999999999999999999999999999323673201371699761274023190055067663997589 :=
  prefix_succ (rowOK par rows) (rowSum rows) 75 99999999999999999999999999999999999997785873932682418727872634793567579476304071 1537799268689281033401388396487488187693518 prefix75
    (checked_from_rows par rows 75 row75 row74 row73 get75 get74 get73 (directOK_of_stream par 75 row75 row74 row73 (by decide) rfl rfl rfl ((streamOK_kernel par 75 row75 row74 row73).trans localOK75)))
    (sum_from_row rows 75 row75 1537799268689281033401388396487488187693518 get75 rfl localSum75)
theorem get76 : getRow rows 76 = row76 := getRow_of_fn rowAt 76 161 (by decide)
theorem prefix77 : CheckedPrefix (rowOK par rows) (rowSum rows) 77 99999999999999999999999999999999999999793760370986899148723585422346943145991308 :=
  prefix_succ (rowOK par rows) (rowSum rows) 76 99999999999999999999999999999999999999323673201371699761274023190055067663997589 470087169615199387449562232291875481993719 prefix76
    (checked_from_rows par rows 76 row76 row75 row74 get76 get75 get74 (directOK_of_stream par 76 row76 row75 row74 (by decide) rfl rfl rfl ((streamOK_kernel par 76 row76 row75 row74).trans localOK76)))
    (sum_from_row rows 76 row76 470087169615199387449562232291875481993719 get76 rfl localSum76)
theorem get77 : getRow rows 77 = row77 := getRow_of_fn rowAt 77 161 (by decide)
theorem prefix78 : CheckedPrefix (rowOK par rows) (rowSum rows) 78 99999999999999999999999999999999999999937229200132523386629781785793559688986728 :=
  prefix_succ (rowOK par rows) (rowSum rows) 77 99999999999999999999999999999999999999793760370986899148723585422346943145991308 143468829145624237906196363446616542995420 prefix77
    (checked_from_rows par rows 77 row77 row76 row75 get77 get76 get75 (directOK_of_stream par 77 row77 row76 row75 (by decide) rfl rfl rfl ((streamOK_kernel par 77 row77 row76 row75).trans localOK77)))
    (sum_from_row rows 77 row77 143468829145624237906196363446616542995420 get77 rfl localSum77)
theorem get78 : getRow rows 78 = row78 := getRow_of_fn rowAt 78 161 (by decide)
theorem prefix79 : CheckedPrefix (rowOK par rows) (rowSum rows) 79 99999999999999999999999999999999999999980916597719011228423761233929412355502825 :=
  prefix_succ (rowOK par rows) (rowSum rows) 78 99999999999999999999999999999999999999937229200132523386629781785793559688986728 43687397586487841793979448135852666516097 prefix78
    (checked_from_rows par rows 78 row78 row77 row76 get78 get77 get76 (directOK_of_stream par 78 row78 row77 row76 (by decide) rfl rfl rfl ((streamOK_kernel par 78 row78 row77 row76).trans localOK78)))
    (sum_from_row rows 78 row78 43687397586487841793979448135852666516097 get78 rfl localSum78)
theorem get79 : getRow rows 79 = row79 := getRow_of_fn rowAt 79 161 (by decide)
theorem prefix80 : CheckedPrefix (rowOK par rows) (rowSum rows) 80 99999999999999999999999999999999999999994197970066810179514194803925765867984139 :=
  prefix_succ (rowOK par rows) (rowSum rows) 79 99999999999999999999999999999999999999980916597719011228423761233929412355502825 13281372347798951090433569996353512481314 prefix79
    (checked_from_rows par rows 79 row79 row78 row77 get79 get78 get77 (directOK_of_stream par 79 row79 row78 row77 (by decide) rfl rfl rfl ((streamOK_kernel par 79 row79 row78 row77).trans localOK79)))
    (sum_from_row rows 79 row79 13281372347798951090433569996353512481314 get79 rfl localSum79)
theorem get80 : getRow rows 80 = row80 := getRow_of_fn rowAt 80 161 (by decide)
theorem prefix81 : CheckedPrefix (rowOK par rows) (rowSum rows) 81 99999999999999999999999999999999999999998234118278624732731907196374911311353498 :=
  prefix_succ (rowOK par rows) (rowSum rows) 80 99999999999999999999999999999999999999994197970066810179514194803925765867984139 4036148211814553217712392449145443369359 prefix80
    (checked_from_rows par rows 80 row80 row79 row78 get80 get79 get78 (directOK_of_stream par 80 row80 row79 row78 (by decide) rfl rfl rfl ((streamOK_kernel par 80 row80 row79 row78).trans localOK80)))
    (sum_from_row rows 80 row80 4036148211814553217712392449145443369359 get80 rfl localSum80)
theorem get81 : getRow rows 81 = row81 := getRow_of_fn rowAt 81 161 (by decide)
theorem prefix82 : CheckedPrefix (rowOK par rows) (rowSum rows) 82 99999999999999999999999999999999999999999461775665850001564233409796662749956730 :=
  prefix_succ (rowOK par rows) (rowSum rows) 81 99999999999999999999999999999999999999998234118278624732731907196374911311353498 1227657387225268832326213421751438603232 prefix81
    (checked_from_rows par rows 81 row81 row80 row79 get81 get80 get79 (directOK_of_stream par 81 row81 row80 row79 (by decide) rfl rfl rfl ((streamOK_kernel par 81 row81 row80 row79).trans localOK81)))
    (sum_from_row rows 81 row81 1227657387225268832326213421751438603232 get81 rfl localSum81)
theorem get82 : getRow rows 82 = row82 := getRow_of_fn rowAt 82 161 (by decide)
theorem prefix83 : CheckedPrefix (rowOK par rows) (rowSum rows) 83 99999999999999999999999999999999999999999835771587197998675202626287612912394234 :=
  prefix_succ (rowOK par rows) (rowSum rows) 82 99999999999999999999999999999999999999999461775665850001564233409796662749956730 373995921347997110969216490950162437504 prefix82
    (checked_from_rows par rows 82 row82 row81 row80 get82 get81 get80 (directOK_of_stream par 82 row82 row81 row80 (by decide) rfl rfl rfl ((streamOK_kernel par 82 row82 row81 row80).trans localOK82)))
    (sum_from_row rows 82 row82 373995921347997110969216490950162437504 get82 rfl localSum82)
theorem get83 : getRow rows 83 = row83 := getRow_of_fn rowAt 83 161 (by decide)
theorem prefix84 : CheckedPrefix (rowOK par rows) (rowSum rows) 84 99999999999999999999999999999999999999999949881234436530726963857277075207018022 :=
  prefix_succ (rowOK par rows) (rowSum rows) 83 99999999999999999999999999999999999999999835771587197998675202626287612912394234 114109647238532051761230989462294623788 prefix83
    (checked_from_rows par rows 83 row83 row82 row81 get83 get82 get81 (directOK_of_stream par 83 row83 row82 row81 (by decide) rfl rfl rfl ((streamOK_kernel par 83 row83 row82 row81).trans localOK83)))
    (sum_from_row rows 83 row83 114109647238532051761230989462294623788 get83 rfl localSum83)
theorem get84 : getRow rows 84 = row84 := getRow_of_fn rowAt 84 161 (by decide)
theorem prefix85 : CheckedPrefix (rowOK par rows) (rowSum rows) 85 99999999999999999999999999999999999999999984724018893705006166335867786248393680 :=
  prefix_succ (rowOK par rows) (rowSum rows) 84 99999999999999999999999999999999999999999949881234436530726963857277075207018022 34842784457174279202478590711041375658 prefix84
    (checked_from_rows par rows 84 row84 row83 row82 get84 get83 get82 (directOK_of_stream par 84 row84 row83 row82 (by decide) rfl rfl rfl ((streamOK_kernel par 84 row84 row83 row82).trans localOK84)))
    (sum_from_row rows 84 row84 34842784457174279202478590711041375658 get84 rfl localSum84)
theorem get85 : getRow rows 85 = row85 := getRow_of_fn rowAt 85 161 (by decide)
theorem prefix86 : CheckedPrefix (rowOK par rows) (rowSum rows) 86 99999999999999999999999999999999999999999995353653511815661795253595312899266988 :=
  prefix_succ (rowOK par rows) (rowSum rows) 85 99999999999999999999999999999999999999999984724018893705006166335867786248393680 10629634618110655628917727526650873308 prefix85
    (checked_from_rows par rows 85 row85 row84 row83 get85 get84 get83 (directOK_of_stream par 85 row85 row84 row83 (by decide) rfl rfl rfl ((streamOK_kernel par 85 row85 row84 row83).trans localOK85)))
    (sum_from_row rows 85 row85 10629634618110655628917727526650873308 get85 rfl localSum85)
theorem get86 : getRow rows 86 = row86 := getRow_of_fn rowAt 86 161 (by decide)
theorem prefix87 : CheckedPrefix (rowOK par rows) (rowSum rows) 87 99999999999999999999999999999999999999999998588612442098799862496417343738012746 :=
  prefix_succ (rowOK par rows) (rowSum rows) 86 99999999999999999999999999999999999999999995353653511815661795253595312899266988 3234958930283138067242822030838745758 prefix86
    (checked_from_rows par rows 86 row86 row85 row84 get86 get85 get84 (directOK_of_stream par 86 row86 row85 row84 (by decide) rfl rfl rfl ((streamOK_kernel par 86 row86 row85 row84).trans localOK86)))
    (sum_from_row rows 86 row86 3234958930283138067242822030838745758 get86 rfl localSum86)
theorem get87 : getRow rows 87 = row87 := getRow_of_fn rowAt 87 161 (by decide)
theorem prefix88 : CheckedPrefix (rowOK par rows) (rowSum rows) 88 99999999999999999999999999999999999999999999571076859398701378642284544619326440 :=
  prefix_succ (rowOK par rows) (rowSum rows) 87 99999999999999999999999999999999999999999998588612442098799862496417343738012746 982464417299901516145867200881313694 prefix87
    (checked_from_rows par rows 87 row87 row86 row85 get87 get86 get85 (directOK_of_stream par 87 row87 row86 row85 (by decide) rfl rfl rfl ((streamOK_kernel par 87 row87 row86 row85).trans localOK87)))
    (sum_from_row rows 87 row87 982464417299901516145867200881313694 get87 rfl localSum87)
theorem get88 : getRow rows 88 = row88 := getRow_of_fn rowAt 88 161 (by decide)
theorem prefix89 : CheckedPrefix (rowOK par rows) (rowSum rows) 89 99999999999999999999999999999999999999999999869445495541563476949932320921154828 :=
  prefix_succ (rowOK par rows) (rowSum rows) 88 99999999999999999999999999999999999999999999571076859398701378642284544619326440 298368636142862098307647776301828388 prefix88
    (checked_from_rows par rows 88 row88 row87 row86 get88 get87 get86 (directOK_of_stream par 88 row88 row87 row86 (by decide) rfl rfl rfl ((streamOK_kernel par 88 row88 row87 row86).trans localOK88)))
    (sum_from_row rows 88 row88 298368636142862098307647776301828388 get88 rfl localSum88)
theorem get89 : getRow rows 89 = row89 := getRow_of_fn rowAt 89 161 (by decide)
theorem prefix90 : CheckedPrefix (rowOK par rows) (rowSum rows) 90 99999999999999999999999999999999999999999999960206320122021135743264560911525592 :=
  prefix_succ (rowOK par rows) (rowSum rows) 89 99999999999999999999999999999999999999999999869445495541563476949932320921154828 90760824580457658793332239990370764 prefix89
    (checked_from_rows par rows 89 row89 row88 row87 get89 get88 get87 (directOK_of_stream par 89 row89 row88 row87 (by decide) rfl rfl rfl ((streamOK_kernel par 89 row89 row88 row87).trans localOK89)))
    (sum_from_row rows 89 row89 90760824580457658793332239990370764 get89 rfl localSum89)
theorem get90 : getRow rows 90 = row90 := getRow_of_fn rowAt 90 161 (by decide)
theorem prefix91 : CheckedPrefix (rowOK par rows) (rowSum rows) 91 99999999999999999999999999999999999999999999987864453679866111503301604388790470 :=
  prefix_succ (rowOK par rows) (rowSum rows) 90 99999999999999999999999999999999999999999999960206320122021135743264560911525592 27658133557844975760037043477264878 prefix90
    (checked_from_rows par rows 90 row90 row89 row88 get90 get89 get88 (directOK_of_stream par 90 row90 row89 row88 (by decide) rfl rfl rfl ((streamOK_kernel par 90 row90 row89 row88).trans localOK90)))
    (sum_from_row rows 90 row90 27658133557844975760037043477264878 get90 rfl localSum90)
theorem get91 : getRow rows 91 = row91 := getRow_of_fn rowAt 91 161 (by decide)
theorem prefix92 : CheckedPrefix (rowOK par rows) (rowSum rows) 92 99999999999999999999999999999999999999999999996300943295011901842269481781258782 :=
  prefix_succ (rowOK par rows) (rowSum rows) 91 99999999999999999999999999999999999999999999987864453679866111503301604388790470 8436489615145790338967877392468312 prefix91
    (checked_from_rows par rows 91 row91 row90 row89 get91 get90 get89 (directOK_of_stream par 91 row91 row90 row89 (by decide) rfl rfl rfl ((streamOK_kernel par 91 row91 row90 row89).trans localOK91)))
    (sum_from_row rows 91 row91 8436489615145790338967877392468312 get91 rfl localSum91)
theorem get92 : getRow rows 92 = row92 := getRow_of_fn rowAt 92 161 (by decide)
theorem prefix93 : CheckedPrefix (rowOK par rows) (rowSum rows) 93 99999999999999999999999999999999999999999999998873798612291686426864187970104811 :=
  prefix_succ (rowOK par rows) (rowSum rows) 92 99999999999999999999999999999999999999999999996300943295011901842269481781258782 2572855317279784584594706188846029 prefix92
    (checked_from_rows par rows 92 row92 row91 row90 get92 get91 get90 (directOK_of_stream par 92 row92 row91 row90 (by decide) rfl rfl rfl ((streamOK_kernel par 92 row92 row91 row90).trans localOK92)))
    (sum_from_row rows 92 row92 2572855317279784584594706188846029 get92 rfl localSum92)
theorem get93 : getRow rows 93 = row93 := getRow_of_fn rowAt 93 161 (by decide)
theorem prefix94 : CheckedPrefix (rowOK par rows) (rowSum rows) 94 99999999999999999999999999999999999999999999999657567550510173649076967129123141 :=
  prefix_succ (rowOK par rows) (rowSum rows) 93 99999999999999999999999999999999999999999999998873798612291686426864187970104811 783768938218487222212779159018330 prefix93
    (checked_from_rows par rows 93 row93 row92 row91 get93 get92 get91 (directOK_of_stream par 93 row93 row92 row91 (by decide) rfl rfl rfl ((streamOK_kernel par 93 row93 row92 row91).trans localOK93)))
    (sum_from_row rows 93 row93 783768938218487222212779159018330 get93 rfl localSum93)
theorem get94 : getRow rows 94 = row94 := getRow_of_fn rowAt 94 161 (by decide)
theorem prefix95 : CheckedPrefix (rowOK par rows) (rowSum rows) 95 99999999999999999999999999999999999999999999999895973612929939847384553817375778 :=
  prefix_succ (rowOK par rows) (rowSum rows) 94 99999999999999999999999999999999999999999999999657567550510173649076967129123141 238406062419766198307586688252637 prefix94
    (checked_from_rows par rows 94 row94 row93 row92 get94 get93 get92 (directOK_of_stream par 94 row94 row93 row92 (by decide) rfl rfl rfl ((streamOK_kernel par 94 row94 row93 row92).trans localOK94)))
    (sum_from_row rows 94 row94 238406062419766198307586688252637 get94 rfl localSum94)
theorem get95 : getRow rows 95 = row95 := getRow_of_fn rowAt 95 161 (by decide)
theorem prefix96 : CheckedPrefix (rowOK par rows) (rowSum rows) 96 99999999999999999999999999999999999999999999999968392778866785265648311725560834 :=
  prefix_succ (rowOK par rows) (rowSum rows) 95 99999999999999999999999999999999999999999999999895973612929939847384553817375778 72419165936845418263757908185056 prefix95
    (checked_from_rows par rows 95 row95 row94 row93 get95 get94 get93 (directOK_of_stream par 95 row95 row94 row93 (by decide) rfl rfl rfl ((streamOK_kernel par 95 row95 row94 row93).trans localOK95)))
    (sum_from_row rows 95 row95 72419165936845418263757908185056 get95 rfl localSum95)
end BidiscBohr.Anchor.Left
