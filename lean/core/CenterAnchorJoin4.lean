import CenterAnchorJoin3

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Center

theorem get96 : getRow rows 96 = row96 := getRow_of_fn rowAt 96 161 (by decide)
theorem prefix97 : CheckedPrefix (rowOK par rows) (rowSum rows) 97 99999999999999999999999999999999999999999999999990383168994399457464465069301430 :=
  prefix_succ (rowOK par rows) (rowSum rows) 96 99999999999999999999999999999999999999999999999968392778866785282162037164058637 21990390127614175302427905242793 prefix96
    (checked_from_rows par rows 96 row96 row95 row94 get96 get95 get94 (directOK_of_stream par 96 row96 row95 row94 (by decide) rfl rfl rfl ((streamOK_kernel par 96 row96 row95 row94).trans localOK96)))
    (sum_from_row rows 96 row96 21990390127614175302427905242793 get96 rfl localSum96)
theorem get97 : getRow rows 97 = row97 := getRow_of_fn rowAt 97 161 (by decide)
theorem prefix98 : CheckedPrefix (rowOK par rows) (rowSum rows) 98 99999999999999999999999999999999999999999999999997069408929229084236528696643568 :=
  prefix_succ (rowOK par rows) (rowSum rows) 97 99999999999999999999999999999999999999999999999990383168994399457464465069301430 6686239934829626772063627342138 prefix97
    (checked_from_rows par rows 97 row97 row96 row95 get97 get96 get95 (directOK_of_stream par 97 row97 row96 row95 (by decide) rfl rfl rfl ((streamOK_kernel par 97 row97 row96 row95).trans localOK97)))
    (sum_from_row rows 97 row97 6686239934829626772063627342138 get97 rfl localSum97)
theorem get98 : getRow rows 98 = row98 := getRow_of_fn rowAt 98 161 (by decide)
theorem prefix99 : CheckedPrefix (rowOK par rows) (rowSum rows) 99 99999999999999999999999999999999999999999999999999106584523770992184607840441861 :=
  prefix_succ (rowOK par rows) (rowSum rows) 98 99999999999999999999999999999999999999999999999997069408929229084236528696643568 2037175594541907948079143798293 prefix98
    (checked_from_rows par rows 98 row98 row97 row96 get98 get97 get96 (directOK_of_stream par 98 row98 row97 row96 (by decide) rfl rfl rfl ((streamOK_kernel par 98 row98 row97 row96).trans localOK98)))
    (sum_from_row rows 98 row98 2037175594541907948079143798293 get98 rfl localSum98)
theorem get99 : getRow rows 99 = row99 := getRow_of_fn rowAt 99 161 (by decide)
theorem prefix100 : CheckedPrefix (rowOK par rows) (rowSum rows) 100 99999999999999999999999999999999999999999999999999727895714842302636279139016393 :=
  prefix_succ (rowOK par rows) (rowSum rows) 99 99999999999999999999999999999999999999999999999999106584523770992184607840441861 621311191071310451671298574532 prefix99
    (checked_from_rows par rows 99 row99 row98 row97 get99 get98 get97 (directOK_of_stream par 99 row99 row98 row97 (by decide) rfl rfl rfl ((streamOK_kernel par 99 row99 row98 row97).trans localOK99)))
    (sum_from_row rows 99 row99 621311191071310451671298574532 get99 rfl localSum99)
theorem get100 : getRow rows 100 = row100 := getRow_of_fn rowAt 100 161 (by decide)
theorem prefix101 : CheckedPrefix (rowOK par rows) (rowSum rows) 101 99999999999999999999999999999999999999999999999999917239556832428866578502362167 :=
  prefix_succ (rowOK par rows) (rowSum rows) 100 99999999999999999999999999999999999999999999999999727895714842302636279139016393 189343841990126230299363345774 prefix100
    (checked_from_rows par rows 100 row100 row99 row98 get100 get99 get98 (directOK_of_stream par 100 row100 row99 row98 (by decide) rfl rfl rfl ((streamOK_kernel par 100 row100 row99 row98).trans localOK100)))
    (sum_from_row rows 100 row100 189343841990126230299363345774 get100 rfl localSum100)
theorem get101 : getRow rows 101 = row101 := getRow_of_fn rowAt 101 161 (by decide)
theorem prefix102 : CheckedPrefix (rowOK par rows) (rowSum rows) 102 99999999999999999999999999999999999999999999999999974852235727631127093872200167 :=
  prefix_succ (rowOK par rows) (rowSum rows) 101 99999999999999999999999999999999999999999999999999917239556832428866578502362167 57612678895202260515369838000 prefix101
    (checked_from_rows par rows 101 row101 row100 row99 get101 get100 get99 (directOK_of_stream par 101 row101 row100 row99 (by decide) rfl rfl rfl ((streamOK_kernel par 101 row101 row100 row99).trans localOK101)))
    (sum_from_row rows 101 row101 57612678895202260515369838000 get101 rfl localSum101)
theorem get102 : getRow rows 102 = row102 := getRow_of_fn rowAt 102 161 (by decide)
theorem prefix103 : CheckedPrefix (rowOK par rows) (rowSum rows) 103 99999999999999999999999999999999999999999999999999992360075007660350279331811937 :=
  prefix_succ (rowOK par rows) (rowSum rows) 102 99999999999999999999999999999999999999999999999999974852235727631127093872200167 17507839280029223185459611770 prefix102
    (checked_from_rows par rows 102 row102 row101 row100 get102 get101 get100 (directOK_of_stream par 102 row102 row101 row100 (by decide) rfl rfl rfl ((streamOK_kernel par 102 row102 row101 row100).trans localOK102)))
    (sum_from_row rows 102 row102 17507839280029223185459611770 get102 rfl localSum102)
theorem get103 : getRow rows 103 = row103 := getRow_of_fn rowAt 103 161 (by decide)
theorem prefix104 : CheckedPrefix (rowOK par rows) (rowSum rows) 104 99999999999999999999999999999999999999999999999999997677633076462414383701225115 :=
  prefix_succ (rowOK par rows) (rowSum rows) 103 99999999999999999999999999999999999999999999999999992360075007660350279331811937 5317558068802064104369413178 prefix103
    (checked_from_rows par rows 103 row103 row102 row101 get103 get102 get101 (directOK_of_stream par 103 row103 row102 row101 (by decide) rfl rfl rfl ((streamOK_kernel par 103 row103 row102 row101).trans localOK103)))
    (sum_from_row rows 103 row103 5317558068802064104369413178 get103 rfl localSum103)
theorem get104 : getRow rows 104 = row104 := getRow_of_fn rowAt 104 161 (by decide)
theorem prefix105 : CheckedPrefix (rowOK par rows) (rowSum rows) 105 99999999999999999999999999999999999999999999999999999293393302263842247015933872 :=
  prefix_succ (rowOK par rows) (rowSum rows) 104 99999999999999999999999999999999999999999999999999997677633076462414383701225115 1615760225801427863314708757 prefix104
    (checked_from_rows par rows 104 row104 row103 row102 get104 get103 get102 (directOK_of_stream par 104 row104 row103 row102 (by decide) rfl rfl rfl ((streamOK_kernel par 104 row104 row103 row102).trans localOK104)))
    (sum_from_row rows 104 row104 1615760225801427863314708757 get104 rfl localSum104)
theorem get105 : getRow rows 105 = row105 := getRow_of_fn rowAt 105 161 (by decide)
theorem prefix106 : CheckedPrefix (rowOK par rows) (rowSum rows) 106 99999999999999999999999999999999999999999999999999999784834750628491380725256994 :=
  prefix_succ (rowOK par rows) (rowSum rows) 105 99999999999999999999999999999999999999999999999999999293393302263842247015933872 491441448364649133709323122 prefix105
    (checked_from_rows par rows 105 row105 row104 row103 get105 get104 get103 (directOK_of_stream par 105 row105 row104 row103 (by decide) rfl rfl rfl ((streamOK_kernel par 105 row105 row104 row103).trans localOK105)))
    (sum_from_row rows 105 row105 491441448364649133709323122 get105 rfl localSum105)
theorem get106 : getRow rows 106 = row106 := getRow_of_fn rowAt 106 161 (by decide)
theorem prefix107 : CheckedPrefix (rowOK par rows) (rowSum rows) 107 99999999999999999999999999999999999999999999999999999934459550445898999338536956 :=
  prefix_succ (rowOK par rows) (rowSum rows) 106 99999999999999999999999999999999999999999999999999999784834750628491380725256994 149624799817407618613279962 prefix106
    (checked_from_rows par rows 106 row106 row105 row104 get106 get105 get104 (directOK_of_stream par 106 row106 row105 row104 (by decide) rfl rfl rfl ((streamOK_kernel par 106 row106 row105 row104).trans localOK106)))
    (sum_from_row rows 106 row106 149624799817407618613279962 get106 rfl localSum106)
theorem get107 : getRow rows 107 = row107 := getRow_of_fn rowAt 107 161 (by decide)
theorem prefix108 : CheckedPrefix (rowOK par rows) (rowSum rows) 108 99999999999999999999999999999999999999999999999999999980047727664929343673407424 :=
  prefix_succ (rowOK par rows) (rowSum rows) 107 99999999999999999999999999999999999999999999999999999934459550445898999338536956 45588177219030344334870468 prefix107
    (checked_from_rows par rows 107 row107 row106 row105 get107 get106 get105 (directOK_of_stream par 107 row107 row106 row105 (by decide) rfl rfl rfl ((streamOK_kernel par 107 row107 row106 row105).trans localOK107)))
    (sum_from_row rows 107 row107 45588177219030344334870468 get107 rfl localSum107)
theorem get108 : getRow rows 108 = row108 := getRow_of_fn rowAt 108 161 (by decide)
theorem prefix109 : CheckedPrefix (rowOK par rows) (rowSum rows) 109 99999999999999999999999999999999999999999999999999999993934452334624692969543092 :=
  prefix_succ (rowOK par rows) (rowSum rows) 108 99999999999999999999999999999999999999999999999999999980047727664929343673407424 13886724669695349296135668 prefix108
    (checked_from_rows par rows 108 row108 row107 row106 get108 get107 get106 (directOK_of_stream par 108 row108 row107 row106 (by decide) rfl rfl rfl ((streamOK_kernel par 108 row108 row107 row106).trans localOK108)))
    (sum_from_row rows 108 row108 13886724669695349296135668 get108 rfl localSum108)
theorem get109 : getRow rows 109 = row109 := getRow_of_fn rowAt 109 161 (by decide)
theorem prefix110 : CheckedPrefix (rowOK par rows) (rowSum rows) 110 99999999999999999999999999999999999999999999999999999998158004616544455172712458 :=
  prefix_succ (rowOK par rows) (rowSum rows) 109 99999999999999999999999999999999999999999999999999999993934452334624692969543092 4223552281919762203169366 prefix109
    (checked_from_rows par rows 109 row109 row108 row107 get109 get108 get107 (directOK_of_stream par 109 row109 row108 row107 (by decide) rfl rfl rfl ((streamOK_kernel par 109 row109 row108 row107).trans localOK109)))
    (sum_from_row rows 109 row109 4223552281919762203169366 get109 rfl localSum109)
theorem get110 : getRow rows 110 = row110 := getRow_of_fn rowAt 110 161 (by decide)
theorem prefix111 : CheckedPrefix (rowOK par rows) (rowSum rows) 111 99999999999999999999999999999999999999999999999999999999440459729372298916235551 :=
  prefix_succ (rowOK par rows) (rowSum rows) 110 99999999999999999999999999999999999999999999999999999998158004616544455172712458 1282455112827843743523093 prefix110
    (checked_from_rows par rows 110 row110 row109 row108 get110 get109 get108 (directOK_of_stream par 110 row110 row109 row108 (by decide) rfl rfl rfl ((streamOK_kernel par 110 row110 row109 row108).trans localOK110)))
    (sum_from_row rows 110 row110 1282455112827843743523093 get110 rfl localSum110)
theorem get111 : getRow rows 111 = row111 := getRow_of_fn rowAt 111 161 (by decide)
theorem prefix112 : CheckedPrefix (rowOK par rows) (rowSum rows) 112 99999999999999999999999999999999999999999999999999999999829838769431223263256255 :=
  prefix_succ (rowOK par rows) (rowSum rows) 111 99999999999999999999999999999999999999999999999999999999440459729372298916235551 389379040058924347020704 prefix111
    (checked_from_rows par rows 111 row111 row110 row109 get111 get110 get109 (directOK_of_stream par 111 row111 row110 row109 (by decide) rfl rfl rfl ((streamOK_kernel par 111 row111 row110 row109).trans localOK111)))
    (sum_from_row rows 111 row111 389379040058924347020704 get111 rfl localSum111)
theorem get112 : getRow rows 112 = row112 := getRow_of_fn rowAt 112 161 (by decide)
theorem prefix113 : CheckedPrefix (rowOK par rows) (rowSum rows) 113 99999999999999999999999999999999999999999999999999999999948210042643234150721997 :=
  prefix_succ (rowOK par rows) (rowSum rows) 112 99999999999999999999999999999999999999999999999999999999829838769431223263256255 118371273212010887465742 prefix112
    (checked_from_rows par rows 112 row112 row111 row110 get112 get111 get110 (directOK_of_stream par 112 row112 row111 row110 (by decide) rfl rfl rfl ((streamOK_kernel par 112 row112 row111 row110).trans localOK112)))
    (sum_from_row rows 112 row112 118371273212010887465742 get112 rfl localSum112)
theorem get113 : getRow rows 113 = row113 := getRow_of_fn rowAt 113 161 (by decide)
theorem prefix114 : CheckedPrefix (rowOK par rows) (rowSum rows) 114 99999999999999999999999999999999999999999999999999999999984231276648107267523709 :=
  prefix_succ (rowOK par rows) (rowSum rows) 113 99999999999999999999999999999999999999999999999999999999948210042643234150721997 36021234004873116801712 prefix113
    (checked_from_rows par rows 113 row113 row112 row111 get113 get112 get111 (directOK_of_stream par 113 row113 row112 row111 (by decide) rfl rfl rfl ((streamOK_kernel par 113 row113 row112 row111).trans localOK113)))
    (sum_from_row rows 113 row113 36021234004873116801712 get113 rfl localSum113)
theorem get114 : getRow rows 114 = row114 := getRow_of_fn rowAt 114 161 (by decide)
theorem prefix115 : CheckedPrefix (rowOK par rows) (rowSum rows) 115 99999999999999999999999999999999999999999999999999999999995195715500613286156504 :=
  prefix_succ (rowOK par rows) (rowSum rows) 114 99999999999999999999999999999999999999999999999999999999984231276648107267523709 10964438852506018632795 prefix114
    (checked_from_rows par rows 114 row114 row113 row112 get114 get113 get112 (directOK_of_stream par 114 row114 row113 row112 (by decide) rfl rfl rfl ((streamOK_kernel par 114 row114 row113 row112).trans localOK114)))
    (sum_from_row rows 114 row114 10964438852506018632795 get114 rfl localSum114)
theorem get115 : getRow rows 115 = row115 := getRow_of_fn rowAt 115 161 (by decide)
theorem prefix116 : CheckedPrefix (rowOK par rows) (rowSum rows) 116 99999999999999999999999999999999999999999999999999999999998533098175583418438678 :=
  prefix_succ (rowOK par rows) (rowSum rows) 115 99999999999999999999999999999999999999999999999999999999995195715500613286156504 3337382674970132282174 prefix115
    (checked_from_rows par rows 115 row115 row114 row113 get115 get114 get113 (directOK_of_stream par 115 row115 row114 row113 (by decide) rfl rfl rfl ((streamOK_kernel par 115 row115 row114 row113).trans localOK115)))
    (sum_from_row rows 115 row115 3337382674970132282174 get115 rfl localSum115)
theorem get116 : getRow rows 116 = row116 := getRow_of_fn rowAt 116 161 (by decide)
theorem prefix117 : CheckedPrefix (rowOK par rows) (rowSum rows) 117 99999999999999999999999999999999999999999999999999999999999548519695241673257498 :=
  prefix_succ (rowOK par rows) (rowSum rows) 116 99999999999999999999999999999999999999999999999999999999998533098175583418438678 1015421519658254818820 prefix116
    (checked_from_rows par rows 116 row116 row115 row114 get116 get115 get114 (directOK_of_stream par 116 row116 row115 row114 (by decide) rfl rfl rfl ((streamOK_kernel par 116 row116 row115 row114).trans localOK116)))
    (sum_from_row rows 116 row116 1015421519658254818820 get116 rfl localSum116)
theorem get117 : getRow rows 117 = row117 := getRow_of_fn rowAt 117 161 (by decide)
theorem prefix118 : CheckedPrefix (rowOK par rows) (rowSum rows) 118 99999999999999999999999999999999999999999999999999999999999857168079450867012366 :=
  prefix_succ (rowOK par rows) (rowSum rows) 117 99999999999999999999999999999999999999999999999999999999999548519695241673257498 308648384209193754868 prefix117
    (checked_from_rows par rows 117 row117 row116 row115 get117 get116 get115 (directOK_of_stream par 117 row117 row116 row115 (by decide) rfl rfl rfl ((streamOK_kernel par 117 row117 row116 row115).trans localOK117)))
    (sum_from_row rows 117 row117 308648384209193754868 get117 rfl localSum117)
theorem get118 : getRow rows 118 = row118 := getRow_of_fn rowAt 118 161 (by decide)
theorem prefix119 : CheckedPrefix (rowOK par rows) (rowSum rows) 119 99999999999999999999999999999999999999999999999999999999999950899154490561563059 :=
  prefix_succ (rowOK par rows) (rowSum rows) 118 99999999999999999999999999999999999999999999999999999999999857168079450867012366 93731075039694550693 prefix118
    (checked_from_rows par rows 118 row118 row117 row116 get118 get117 get116 (directOK_of_stream par 118 row118 row117 row116 (by decide) rfl rfl rfl ((streamOK_kernel par 118 row118 row117 row116).trans localOK118)))
    (sum_from_row rows 118 row118 93731075039694550693 get118 rfl localSum118)
theorem get119 : getRow rows 119 = row119 := getRow_of_fn rowAt 119 161 (by decide)
theorem prefix120 : CheckedPrefix (rowOK par rows) (rowSum rows) 120 99999999999999999999999999999999999999999999999999999999999979362234816797656851 :=
  prefix_succ (rowOK par rows) (rowSum rows) 119 99999999999999999999999999999999999999999999999999999999999950899154490561563059 28463080326236093792 prefix119
    (checked_from_rows par rows 119 row119 row118 row117 get119 get118 get117 (directOK_of_stream par 119 row119 row118 row117 (by decide) rfl rfl rfl ((streamOK_kernel par 119 row119 row118 row117).trans localOK119)))
    (sum_from_row rows 119 row119 28463080326236093792 get119 rfl localSum119)
end BidiscBohr.Anchor.Center
