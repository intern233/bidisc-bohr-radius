import CenterAnchorJoin4

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Center

theorem get120 : getRow rows 120 = row120 := getRow_of_fn rowAt 120 161 (by decide)
theorem prefix121 : CheckedPrefix (rowOK par rows) (rowSum rows) 121 99999999999999999999999999999999999999999999999999999999999988014180187512121829 :=
  prefix_succ (rowOK par rows) (rowSum rows) 120 99999999999999999999999999999999999999999999999999999999999979362234816797656851 8651945370714464978 prefix120
    (checked_from_rows par rows 120 row120 row119 row118 get120 get119 get118 (directOK_of_stream par 120 row120 row119 row118 (by decide) rfl rfl rfl ((streamOK_kernel par 120 row120 row119 row118).trans localOK120)))
    (sum_from_row rows 120 row120 8651945370714464978 get120 rfl localSum120)
theorem get121 : getRow rows 121 = row121 := getRow_of_fn rowAt 121 161 (by decide)
theorem prefix122 : CheckedPrefix (rowOK par rows) (rowSum rows) 122 99999999999999999999999999999999999999999999999999999999999990647252380123991409 :=
  prefix_succ (rowOK par rows) (rowSum rows) 121 99999999999999999999999999999999999999999999999999999999999988014180187512121829 2633072192611869580 prefix121
    (checked_from_rows par rows 121 row121 row120 row119 get121 get120 get119 (directOK_of_stream par 121 row121 row120 row119 (by decide) rfl rfl rfl ((streamOK_kernel par 121 row121 row120 row119).trans localOK121)))
    (sum_from_row rows 121 row121 2633072192611869580 get121 rfl localSum121)
theorem get122 : getRow rows 122 = row122 := getRow_of_fn rowAt 122 161 (by decide)
theorem prefix123 : CheckedPrefix (rowOK par rows) (rowSum rows) 123 99999999999999999999999999999999999999999999999999999999999991448796075727627124 :=
  prefix_succ (rowOK par rows) (rowSum rows) 122 99999999999999999999999999999999999999999999999999999999999990647252380123991409 801543695603635715 prefix122
    (checked_from_rows par rows 122 row122 row121 row120 get122 get121 get120 (directOK_of_stream par 122 row122 row121 row120 (by decide) rfl rfl rfl ((streamOK_kernel par 122 row122 row121 row120).trans localOK122)))
    (sum_from_row rows 122 row122 801543695603635715 get122 rfl localSum122)
theorem get123 : getRow rows 123 = row123 := getRow_of_fn rowAt 123 161 (by decide)
theorem prefix124 : CheckedPrefix (rowOK par rows) (rowSum rows) 124 99999999999999999999999999999999999999999999999999999999999991692611517585365888 :=
  prefix_succ (rowOK par rows) (rowSum rows) 123 99999999999999999999999999999999999999999999999999999999999991448796075727627124 243815441857738764 prefix123
    (checked_from_rows par rows 123 row123 row122 row121 get123 get122 get121 (directOK_of_stream par 123 row123 row122 row121 (by decide) rfl rfl rfl ((streamOK_kernel par 123 row123 row122 row121).trans localOK123)))
    (sum_from_row rows 123 row123 243815441857738764 get123 rfl localSum123)
theorem get124 : getRow rows 124 = row124 := getRow_of_fn rowAt 124 161 (by decide)
theorem prefix125 : CheckedPrefix (rowOK par rows) (rowSum rows) 125 99999999999999999999999999999999999999999999999999999999999991766704000050630792 :=
  prefix_succ (rowOK par rows) (rowSum rows) 124 99999999999999999999999999999999999999999999999999999999999991692611517585365888 74092482465264904 prefix124
    (checked_from_rows par rows 124 row124 row123 row122 get124 get123 get122 (directOK_of_stream par 124 row124 row123 row122 (by decide) rfl rfl rfl ((streamOK_kernel par 124 row124 row123 row122).trans localOK124)))
    (sum_from_row rows 124 row124 74092482465264904 get124 rfl localSum124)
theorem get125 : getRow rows 125 = row125 := getRow_of_fn rowAt 125 161 (by decide)
theorem prefix126 : CheckedPrefix (rowOK par rows) (rowSum rows) 126 99999999999999999999999999999999999999999999999999999999999991789207100962152272 :=
  prefix_succ (rowOK par rows) (rowSum rows) 125 99999999999999999999999999999999999999999999999999999999999991766704000050630792 22503100911521480 prefix125
    (checked_from_rows par rows 125 row125 row124 row123 get125 get124 get123 (directOK_of_stream par 125 row125 row124 row123 (by decide) rfl rfl rfl ((streamOK_kernel par 125 row125 row124 row123).trans localOK125)))
    (sum_from_row rows 125 row125 22503100911521480 get125 rfl localSum125)
theorem get126 : getRow rows 126 = row126 := getRow_of_fn rowAt 126 161 (by decide)
theorem prefix127 : CheckedPrefix (rowOK par rows) (rowSum rows) 127 99999999999999999999999999999999999999999999999999999999999991796040907144476320 :=
  prefix_succ (rowOK par rows) (rowSum rows) 126 99999999999999999999999999999999999999999999999999999999999991789207100962152272 6833806182324048 prefix126
    (checked_from_rows par rows 126 row126 row125 row124 get126 get125 get124 (directOK_of_stream par 126 row126 row125 row124 (by decide) rfl rfl rfl ((streamOK_kernel par 126 row126 row125 row124).trans localOK126)))
    (sum_from_row rows 126 row126 6833806182324048 get126 rfl localSum126)
theorem get127 : getRow rows 127 = row127 := getRow_of_fn rowAt 127 161 (by decide)
theorem prefix128 : CheckedPrefix (rowOK par rows) (rowSum rows) 128 99999999999999999999999999999999999999999999999999999999999991798117227990126718 :=
  prefix_succ (rowOK par rows) (rowSum rows) 127 99999999999999999999999999999999999999999999999999999999999991796040907144476320 2076320845650398 prefix127
    (checked_from_rows par rows 127 row127 row126 row125 get127 get126 get125 (directOK_of_stream par 127 row127 row126 row125 (by decide) rfl rfl rfl ((streamOK_kernel par 127 row127 row126 row125).trans localOK127)))
    (sum_from_row rows 127 row127 2076320845650398 get127 rfl localSum127)
theorem get128 : getRow rows 128 = row128 := getRow_of_fn rowAt 128 161 (by decide)
theorem prefix129 : CheckedPrefix (rowOK par rows) (rowSum rows) 129 99999999999999999999999999999999999999999999999999999999999991798748650671120508 :=
  prefix_succ (rowOK par rows) (rowSum rows) 128 99999999999999999999999999999999999999999999999999999999999991798117227990126718 631422680993790 prefix128
    (checked_from_rows par rows 128 row128 row127 row126 get128 get127 get126 (directOK_of_stream par 128 row128 row127 row126 (by decide) rfl rfl rfl ((streamOK_kernel par 128 row128 row127 row126).trans localOK128)))
    (sum_from_row rows 128 row128 631422680993790 get128 rfl localSum128)
theorem get129 : getRow rows 129 = row129 := getRow_of_fn rowAt 129 161 (by decide)
theorem prefix130 : CheckedPrefix (rowOK par rows) (rowSum rows) 130 99999999999999999999999999999999999999999999999999999999999991798940775860963098 :=
  prefix_succ (rowOK par rows) (rowSum rows) 129 99999999999999999999999999999999999999999999999999999999999991798748650671120508 192125189842590 prefix129
    (checked_from_rows par rows 129 row129 row128 row127 get129 get128 get127 (directOK_of_stream par 129 row129 row128 row127 (by decide) rfl rfl rfl ((streamOK_kernel par 129 row129 row128 row127).trans localOK129)))
    (sum_from_row rows 129 row129 192125189842590 get129 rfl localSum129)
theorem get130 : getRow rows 130 = row130 := getRow_of_fn rowAt 130 161 (by decide)
theorem prefix131 : CheckedPrefix (rowOK par rows) (rowSum rows) 131 99999999999999999999999999999999999999999999999999999999999991798999224750313821 :=
  prefix_succ (rowOK par rows) (rowSum rows) 130 99999999999999999999999999999999999999999999999999999999999991798940775860963098 58448889350723 prefix130
    (checked_from_rows par rows 130 row130 row129 row128 get130 get129 get128 (directOK_of_stream par 130 row130 row129 row128 (by decide) rfl rfl rfl ((streamOK_kernel par 130 row130 row129 row128).trans localOK130)))
    (sum_from_row rows 130 row130 58448889350723 get130 rfl localSum130)
theorem get131 : getRow rows 131 = row131 := getRow_of_fn rowAt 131 161 (by decide)
theorem prefix132 : CheckedPrefix (rowOK par rows) (rowSum rows) 132 99999999999999999999999999999999999999999999999999999999999991799016994417765863 :=
  prefix_succ (rowOK par rows) (rowSum rows) 131 99999999999999999999999999999999999999999999999999999999999991798999224750313821 17769667452042 prefix131
    (checked_from_rows par rows 131 row131 row130 row129 get131 get130 get129 (directOK_of_stream par 131 row131 row130 row129 (by decide) rfl rfl rfl ((streamOK_kernel par 131 row131 row130 row129).trans localOK131)))
    (sum_from_row rows 131 row131 17769667452042 get131 rfl localSum131)
theorem get132 : getRow rows 132 = row132 := getRow_of_fn rowAt 132 161 (by decide)
theorem prefix133 : CheckedPrefix (rowOK par rows) (rowSum rows) 133 99999999999999999999999999999999999999999999999999999999999991799022391723698898 :=
  prefix_succ (rowOK par rows) (rowSum rows) 132 99999999999999999999999999999999999999999999999999999999999991799016994417765863 5397305933035 prefix132
    (checked_from_rows par rows 132 row132 row131 row130 get132 get131 get130 (directOK_of_stream par 132 row132 row131 row130 (by decide) rfl rfl rfl ((streamOK_kernel par 132 row132 row131 row130).trans localOK132)))
    (sum_from_row rows 132 row132 5397305933035 get132 rfl localSum132)
theorem get133 : getRow rows 133 = row133 := getRow_of_fn rowAt 133 161 (by decide)
theorem prefix134 : CheckedPrefix (rowOK par rows) (rowSum rows) 134 99999999999999999999999999999999999999999999999999999999999991799024029764298640 :=
  prefix_succ (rowOK par rows) (rowSum rows) 133 99999999999999999999999999999999999999999999999999999999999991799022391723698898 1638040599742 prefix133
    (checked_from_rows par rows 133 row133 row132 row131 get133 get132 get131 (directOK_of_stream par 133 row133 row132 row131 (by decide) rfl rfl rfl ((streamOK_kernel par 133 row133 row132 row131).trans localOK133)))
    (sum_from_row rows 133 row133 1638040599742 get133 rfl localSum133)
theorem get134 : getRow rows 134 = row134 := getRow_of_fn rowAt 134 161 (by decide)
theorem prefix135 : CheckedPrefix (rowOK par rows) (rowSum rows) 135 99999999999999999999999999999999999999999999999999999999999991799024527025012833 :=
  prefix_succ (rowOK par rows) (rowSum rows) 134 99999999999999999999999999999999999999999999999999999999999991799024029764298640 497260714193 prefix134
    (checked_from_rows par rows 134 row134 row133 row132 get134 get133 get132 (directOK_of_stream par 134 row134 row133 row132 (by decide) rfl rfl rfl ((streamOK_kernel par 134 row134 row133 row132).trans localOK134)))
    (sum_from_row rows 134 row134 497260714193 get134 rfl localSum134)
theorem get135 : getRow rows 135 = row135 := getRow_of_fn rowAt 135 161 (by decide)
theorem prefix136 : CheckedPrefix (rowOK par rows) (rowSum rows) 136 99999999999999999999999999999999999999999999999999999999999991799024678186542357 :=
  prefix_succ (rowOK par rows) (rowSum rows) 135 99999999999999999999999999999999999999999999999999999999999991799024527025012833 151161529524 prefix135
    (checked_from_rows par rows 135 row135 row134 row133 get135 get134 get133 (directOK_of_stream par 135 row135 row134 row133 (by decide) rfl rfl rfl ((streamOK_kernel par 135 row135 row134 row133).trans localOK135)))
    (sum_from_row rows 135 row135 151161529524 get135 rfl localSum135)
theorem get136 : getRow rows 136 = row136 := getRow_of_fn rowAt 136 161 (by decide)
theorem prefix137 : CheckedPrefix (rowOK par rows) (rowSum rows) 137 99999999999999999999999999999999999999999999999999999999999991799024724185749286 :=
  prefix_succ (rowOK par rows) (rowSum rows) 136 99999999999999999999999999999999999999999999999999999999999991799024678186542357 45999206929 prefix136
    (checked_from_rows par rows 136 row136 row135 row134 get136 get135 get134 (directOK_of_stream par 136 row136 row135 row134 (by decide) rfl rfl rfl ((streamOK_kernel par 136 row136 row135 row134).trans localOK136)))
    (sum_from_row rows 136 row136 45999206929 get136 rfl localSum136)
theorem get137 : getRow rows 137 = row137 := getRow_of_fn rowAt 137 161 (by decide)
theorem prefix138 : CheckedPrefix (rowOK par rows) (rowSum rows) 138 99999999999999999999999999999999999999999999999999999999999991799024738181517678 :=
  prefix_succ (rowOK par rows) (rowSum rows) 137 99999999999999999999999999999999999999999999999999999999999991799024724185749286 13995768392 prefix137
    (checked_from_rows par rows 137 row137 row136 row135 get137 get136 get135 (directOK_of_stream par 137 row137 row136 row135 (by decide) rfl rfl rfl ((streamOK_kernel par 137 row137 row136 row135).trans localOK137)))
    (sum_from_row rows 137 row137 13995768392 get137 rfl localSum137)
theorem get138 : getRow rows 138 = row138 := getRow_of_fn rowAt 138 161 (by decide)
theorem prefix139 : CheckedPrefix (rowOK par rows) (rowSum rows) 139 99999999999999999999999999999999999999999999999999999999999991799024742436553582 :=
  prefix_succ (rowOK par rows) (rowSum rows) 138 99999999999999999999999999999999999999999999999999999999999991799024738181517678 4255035904 prefix138
    (checked_from_rows par rows 138 row138 row137 row136 get138 get137 get136 (directOK_of_stream par 138 row138 row137 row136 (by decide) rfl rfl rfl ((streamOK_kernel par 138 row138 row137 row136).trans localOK138)))
    (sum_from_row rows 138 row138 4255035904 get138 rfl localSum138)
theorem get139 : getRow rows 139 = row139 := getRow_of_fn rowAt 139 161 (by decide)
theorem prefix140 : CheckedPrefix (rowOK par rows) (rowSum rows) 140 99999999999999999999999999999999999999999999999999999999999991799024743729087052 :=
  prefix_succ (rowOK par rows) (rowSum rows) 139 99999999999999999999999999999999999999999999999999999999999991799024742436553582 1292533470 prefix139
    (checked_from_rows par rows 139 row139 row138 row137 get139 get138 get137 (directOK_of_stream par 139 row139 row138 row137 (by decide) rfl rfl rfl ((streamOK_kernel par 139 row139 row138 row137).trans localOK139)))
    (sum_from_row rows 139 row139 1292533470 get139 rfl localSum139)
theorem get140 : getRow rows 140 = row140 := getRow_of_fn rowAt 140 161 (by decide)
theorem prefix141 : CheckedPrefix (rowOK par rows) (rowSum rows) 141 99999999999999999999999999999999999999999999999999999999999991799024744121417047 :=
  prefix_succ (rowOK par rows) (rowSum rows) 140 99999999999999999999999999999999999999999999999999999999999991799024743729087052 392329995 prefix140
    (checked_from_rows par rows 140 row140 row139 row138 get140 get139 get138 (directOK_of_stream par 140 row140 row139 row138 (by decide) rfl rfl rfl ((streamOK_kernel par 140 row140 row139 row138).trans localOK140)))
    (sum_from_row rows 140 row140 392329995 get140 rfl localSum140)
theorem get141 : getRow rows 141 = row141 := getRow_of_fn rowAt 141 161 (by decide)
theorem prefix142 : CheckedPrefix (rowOK par rows) (rowSum rows) 142 99999999999999999999999999999999999999999999999999999999999991799024744240464971 :=
  prefix_succ (rowOK par rows) (rowSum rows) 141 99999999999999999999999999999999999999999999999999999999999991799024744121417047 119047924 prefix141
    (checked_from_rows par rows 141 row141 row140 row139 get141 get140 get139 (directOK_of_stream par 141 row141 row140 row139 (by decide) rfl rfl rfl ((streamOK_kernel par 141 row141 row140 row139).trans localOK141)))
    (sum_from_row rows 141 row141 119047924 get141 rfl localSum141)
theorem get142 : getRow rows 142 = row142 := getRow_of_fn rowAt 142 161 (by decide)
theorem prefix143 : CheckedPrefix (rowOK par rows) (rowSum rows) 143 99999999999999999999999999999999999999999999999999999999999991799024744276609632 :=
  prefix_succ (rowOK par rows) (rowSum rows) 142 99999999999999999999999999999999999999999999999999999999999991799024744240464971 36144661 prefix142
    (checked_from_rows par rows 142 row142 row141 row140 get142 get141 get140 (directOK_of_stream par 142 row142 row141 row140 (by decide) rfl rfl rfl ((streamOK_kernel par 142 row142 row141 row140).trans localOK142)))
    (sum_from_row rows 142 row142 36144661 get142 rfl localSum142)
theorem get143 : getRow rows 143 = row143 := getRow_of_fn rowAt 143 161 (by decide)
theorem prefix144 : CheckedPrefix (rowOK par rows) (rowSum rows) 144 99999999999999999999999999999999999999999999999999999999999991799024744287597730 :=
  prefix_succ (rowOK par rows) (rowSum rows) 143 99999999999999999999999999999999999999999999999999999999999991799024744276609632 10988098 prefix143
    (checked_from_rows par rows 143 row143 row142 row141 get143 get142 get141 (directOK_of_stream par 143 row143 row142 row141 (by decide) rfl rfl rfl ((streamOK_kernel par 143 row143 row142 row141).trans localOK143)))
    (sum_from_row rows 143 row143 10988098 get143 rfl localSum143)
end BidiscBohr.Anchor.Center
