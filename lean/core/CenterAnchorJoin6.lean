import CenterAnchorJoin5

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace BidiscBohr.Anchor.Center

theorem get144 : getRow rows 144 = row144 := getRow_of_fn rowAt 144 161 (by decide)
theorem prefix145 : CheckedPrefix (rowOK par rows) (rowSum rows) 145 99999999999999999999999999999999999999999999999999999999999991799024744290941848 :=
  prefix_succ (rowOK par rows) (rowSum rows) 144 99999999999999999999999999999999999999999999999999999999999991799024744287597730 3344118 prefix144
    (checked_from_rows par rows 144 row144 row143 row142 get144 get143 get142 (directOK_of_stream par 144 row144 row143 row142 (by decide) rfl rfl rfl ((streamOK_kernel par 144 row144 row143 row142).trans localOK144)))
    (sum_from_row rows 144 row144 3344118 get144 rfl localSum144)
theorem get145 : getRow rows 145 = row145 := getRow_of_fn rowAt 145 161 (by decide)
theorem prefix146 : CheckedPrefix (rowOK par rows) (rowSum rows) 146 99999999999999999999999999999999999999999999999999999999999991799024744291959578 :=
  prefix_succ (rowOK par rows) (rowSum rows) 145 99999999999999999999999999999999999999999999999999999999999991799024744290941848 1017730 prefix145
    (checked_from_rows par rows 145 row145 row144 row143 get145 get144 get143 (directOK_of_stream par 145 row145 row144 row143 (by decide) rfl rfl rfl ((streamOK_kernel par 145 row145 row144 row143).trans localOK145)))
    (sum_from_row rows 145 row145 1017730 get145 rfl localSum145)
theorem get146 : getRow rows 146 = row146 := getRow_of_fn rowAt 146 161 (by decide)
theorem prefix147 : CheckedPrefix (rowOK par rows) (rowSum rows) 147 99999999999999999999999999999999999999999999999999999999999991799024744292268891 :=
  prefix_succ (rowOK par rows) (rowSum rows) 146 99999999999999999999999999999999999999999999999999999999999991799024744291959578 309313 prefix146
    (checked_from_rows par rows 146 row146 row145 row144 get146 get145 get144 (directOK_of_stream par 146 row146 row145 row144 (by decide) rfl rfl rfl ((streamOK_kernel par 146 row146 row145 row144).trans localOK146)))
    (sum_from_row rows 146 row146 309313 get146 rfl localSum146)
theorem get147 : getRow rows 147 = row147 := getRow_of_fn rowAt 147 161 (by decide)
theorem prefix148 : CheckedPrefix (rowOK par rows) (rowSum rows) 148 99999999999999999999999999999999999999999999999999999999999991799024744292362717 :=
  prefix_succ (rowOK par rows) (rowSum rows) 147 99999999999999999999999999999999999999999999999999999999999991799024744292268891 93826 prefix147
    (checked_from_rows par rows 147 row147 row146 row145 get147 get146 get145 (directOK_of_stream par 147 row147 row146 row145 (by decide) rfl rfl rfl ((streamOK_kernel par 147 row147 row146 row145).trans localOK147)))
    (sum_from_row rows 147 row147 93826 get147 rfl localSum147)
theorem get148 : getRow rows 148 = row148 := getRow_of_fn rowAt 148 161 (by decide)
theorem prefix149 : CheckedPrefix (rowOK par rows) (rowSum rows) 149 99999999999999999999999999999999999999999999999999999999999991799024744292391133 :=
  prefix_succ (rowOK par rows) (rowSum rows) 148 99999999999999999999999999999999999999999999999999999999999991799024744292362717 28416 prefix148
    (checked_from_rows par rows 148 row148 row147 row146 get148 get147 get146 (directOK_of_stream par 148 row148 row147 row146 (by decide) rfl rfl rfl ((streamOK_kernel par 148 row148 row147 row146).trans localOK148)))
    (sum_from_row rows 148 row148 28416 get148 rfl localSum148)
theorem get149 : getRow rows 149 = row149 := getRow_of_fn rowAt 149 161 (by decide)
theorem prefix150 : CheckedPrefix (rowOK par rows) (rowSum rows) 150 99999999999999999999999999999999999999999999999999999999999991799024744292399733 :=
  prefix_succ (rowOK par rows) (rowSum rows) 149 99999999999999999999999999999999999999999999999999999999999991799024744292391133 8600 prefix149
    (checked_from_rows par rows 149 row149 row148 row147 get149 get148 get147 (directOK_of_stream par 149 row149 row148 row147 (by decide) rfl rfl rfl ((streamOK_kernel par 149 row149 row148 row147).trans localOK149)))
    (sum_from_row rows 149 row149 8600 get149 rfl localSum149)
theorem get150 : getRow rows 150 = row150 := getRow_of_fn rowAt 150 161 (by decide)
theorem prefix151 : CheckedPrefix (rowOK par rows) (rowSum rows) 151 99999999999999999999999999999999999999999999999999999999999991799024744292402341 :=
  prefix_succ (rowOK par rows) (rowSum rows) 150 99999999999999999999999999999999999999999999999999999999999991799024744292399733 2608 prefix150
    (checked_from_rows par rows 150 row150 row149 row148 get150 get149 get148 (directOK_of_stream par 150 row150 row149 row148 (by decide) rfl rfl rfl ((streamOK_kernel par 150 row150 row149 row148).trans localOK150)))
    (sum_from_row rows 150 row150 2608 get150 rfl localSum150)
theorem get151 : getRow rows 151 = row151 := getRow_of_fn rowAt 151 161 (by decide)
theorem prefix152 : CheckedPrefix (rowOK par rows) (rowSum rows) 152 99999999999999999999999999999999999999999999999999999999999991799024744292403153 :=
  prefix_succ (rowOK par rows) (rowSum rows) 151 99999999999999999999999999999999999999999999999999999999999991799024744292402341 812 prefix151
    (checked_from_rows par rows 151 row151 row150 row149 get151 get150 get149 (directOK_of_stream par 151 row151 row150 row149 (by decide) rfl rfl rfl ((streamOK_kernel par 151 row151 row150 row149).trans localOK151)))
    (sum_from_row rows 151 row151 812 get151 rfl localSum151)
theorem get152 : getRow rows 152 = row152 := getRow_of_fn rowAt 152 161 (by decide)
theorem prefix153 : CheckedPrefix (rowOK par rows) (rowSum rows) 153 99999999999999999999999999999999999999999999999999999999999991799024744292403431 :=
  prefix_succ (rowOK par rows) (rowSum rows) 152 99999999999999999999999999999999999999999999999999999999999991799024744292403153 278 prefix152
    (checked_from_rows par rows 152 row152 row151 row150 get152 get151 get150 (directOK_of_stream par 152 row152 row151 row150 (by decide) rfl rfl rfl ((streamOK_kernel par 152 row152 row151 row150).trans localOK152)))
    (sum_from_row rows 152 row152 278 get152 rfl localSum152)
theorem get153 : getRow rows 153 = row153 := getRow_of_fn rowAt 153 161 (by decide)
theorem prefix154 : CheckedPrefix (rowOK par rows) (rowSum rows) 154 99999999999999999999999999999999999999999999999999999999999991799024744292403585 :=
  prefix_succ (rowOK par rows) (rowSum rows) 153 99999999999999999999999999999999999999999999999999999999999991799024744292403431 154 prefix153
    (checked_from_rows par rows 153 row153 row152 row151 get153 get152 get151 (directOK_of_stream par 153 row153 row152 row151 (by decide) rfl rfl rfl ((streamOK_kernel par 153 row153 row152 row151).trans localOK153)))
    (sum_from_row rows 153 row153 154 get153 rfl localSum153)
theorem get154 : getRow rows 154 = row154 := getRow_of_fn rowAt 154 161 (by decide)
theorem prefix155 : CheckedPrefix (rowOK par rows) (rowSum rows) 155 99999999999999999999999999999999999999999999999999999999999991799024744292403738 :=
  prefix_succ (rowOK par rows) (rowSum rows) 154 99999999999999999999999999999999999999999999999999999999999991799024744292403585 153 prefix154
    (checked_from_rows par rows 154 row154 row153 row152 get154 get153 get152 (directOK_of_stream par 154 row154 row153 row152 (by decide) rfl rfl rfl ((streamOK_kernel par 154 row154 row153 row152).trans localOK154)))
    (sum_from_row rows 154 row154 153 get154 rfl localSum154)
theorem get155 : getRow rows 155 = row155 := getRow_of_fn rowAt 155 161 (by decide)
theorem prefix156 : CheckedPrefix (rowOK par rows) (rowSum rows) 156 99999999999999999999999999999999999999999999999999999999999991799024744292403892 :=
  prefix_succ (rowOK par rows) (rowSum rows) 155 99999999999999999999999999999999999999999999999999999999999991799024744292403738 154 prefix155
    (checked_from_rows par rows 155 row155 row154 row153 get155 get154 get153 (directOK_of_stream par 155 row155 row154 row153 (by decide) rfl rfl rfl ((streamOK_kernel par 155 row155 row154 row153).trans localOK155)))
    (sum_from_row rows 155 row155 154 get155 rfl localSum155)
theorem get156 : getRow rows 156 = row156 := getRow_of_fn rowAt 156 161 (by decide)
theorem prefix157 : CheckedPrefix (rowOK par rows) (rowSum rows) 157 99999999999999999999999999999999999999999999999999999999999991799024744292404047 :=
  prefix_succ (rowOK par rows) (rowSum rows) 156 99999999999999999999999999999999999999999999999999999999999991799024744292403892 155 prefix156
    (checked_from_rows par rows 156 row156 row155 row154 get156 get155 get154 (directOK_of_stream par 156 row156 row155 row154 (by decide) rfl rfl rfl ((streamOK_kernel par 156 row156 row155 row154).trans localOK156)))
    (sum_from_row rows 156 row156 155 get156 rfl localSum156)
theorem get157 : getRow rows 157 = row157 := getRow_of_fn rowAt 157 161 (by decide)
theorem prefix158 : CheckedPrefix (rowOK par rows) (rowSum rows) 158 99999999999999999999999999999999999999999999999999999999999991799024744292404203 :=
  prefix_succ (rowOK par rows) (rowSum rows) 157 99999999999999999999999999999999999999999999999999999999999991799024744292404047 156 prefix157
    (checked_from_rows par rows 157 row157 row156 row155 get157 get156 get155 (directOK_of_stream par 157 row157 row156 row155 (by decide) rfl rfl rfl ((streamOK_kernel par 157 row157 row156 row155).trans localOK157)))
    (sum_from_row rows 157 row157 156 get157 rfl localSum157)
theorem get158 : getRow rows 158 = row158 := getRow_of_fn rowAt 158 161 (by decide)
theorem prefix159 : CheckedPrefix (rowOK par rows) (rowSum rows) 159 99999999999999999999999999999999999999999999999999999999999991799024744292404360 :=
  prefix_succ (rowOK par rows) (rowSum rows) 158 99999999999999999999999999999999999999999999999999999999999991799024744292404203 157 prefix158
    (checked_from_rows par rows 158 row158 row157 row156 get158 get157 get156 (directOK_of_stream par 158 row158 row157 row156 (by decide) rfl rfl rfl ((streamOK_kernel par 158 row158 row157 row156).trans localOK158)))
    (sum_from_row rows 158 row158 157 get158 rfl localSum158)
theorem get159 : getRow rows 159 = row159 := getRow_of_fn rowAt 159 161 (by decide)
theorem prefix160 : CheckedPrefix (rowOK par rows) (rowSum rows) 160 99999999999999999999999999999999999999999999999999999999999991799024744292404518 :=
  prefix_succ (rowOK par rows) (rowSum rows) 159 99999999999999999999999999999999999999999999999999999999999991799024744292404360 158 prefix159
    (checked_from_rows par rows 159 row159 row158 row157 get159 get158 get157 (directOK_of_stream par 159 row159 row158 row157 (by decide) rfl rfl rfl ((streamOK_kernel par 159 row159 row158 row157).trans localOK159)))
    (sum_from_row rows 159 row159 158 get159 rfl localSum159)
theorem get160 : getRow rows 160 = row160 := getRow_of_fn rowAt 160 161 (by decide)
theorem prefix161 : CheckedPrefix (rowOK par rows) (rowSum rows) 161 99999999999999999999999999999999999999999999999999999999999991799024744292404677 :=
  prefix_succ (rowOK par rows) (rowSum rows) 160 99999999999999999999999999999999999999999999999999999999999991799024744292404518 159 prefix160
    (checked_from_rows par rows 160 row160 row159 row158 get160 get159 get158 (directOK_of_stream par 160 row160 row159 row158 (by decide) rfl rfl rfl ((streamOK_kernel par 160 row160 row159 row158).trans localOK160)))
    (sum_from_row rows 160 row160 159 get160 rfl localSum160)
end BidiscBohr.Anchor.Center
