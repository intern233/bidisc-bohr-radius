import Sector10to12Data
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace Bohr135.Sector.Sector10to12
private theorem s0 : ∀ j : Fin 1, squared data j (0-j.val) := by decide +kernel
private theorem r1 : ∀ j : Fin 2, recurrence 10 12 data j (1-j.val) := by decide +kernel
private theorem s1 : ∀ j : Fin 2, squared data j (1-j.val) := by decide +kernel
private theorem r2 : ∀ j : Fin 3, recurrence 10 12 data j (2-j.val) := by decide +kernel
private theorem s2 : ∀ j : Fin 3, squared data j (2-j.val) := by decide +kernel
private theorem r3 : ∀ j : Fin 4, recurrence 10 12 data j (3-j.val) := by decide +kernel
private theorem s3 : ∀ j : Fin 4, squared data j (3-j.val) := by decide +kernel
private theorem r4 : ∀ j : Fin 5, recurrence 10 12 data j (4-j.val) := by decide +kernel
private theorem s4 : ∀ j : Fin 5, squared data j (4-j.val) := by decide +kernel
private theorem r5 : ∀ j : Fin 6, recurrence 10 12 data j (5-j.val) := by decide +kernel
private theorem s5 : ∀ j : Fin 6, squared data j (5-j.val) := by decide +kernel
private theorem r6 : ∀ j : Fin 7, recurrence 10 12 data j (6-j.val) := by decide +kernel
private theorem s6 : ∀ j : Fin 7, squared data j (6-j.val) := by decide +kernel
private theorem r7 : ∀ j : Fin 8, recurrence 10 12 data j (7-j.val) := by decide +kernel
private theorem s7 : ∀ j : Fin 8, squared data j (7-j.val) := by decide +kernel
private theorem r8 : ∀ j : Fin 9, recurrence 10 12 data j (8-j.val) := by decide +kernel
private theorem s8 : ∀ j : Fin 9, squared data j (8-j.val) := by decide +kernel
private theorem r9 : ∀ j : Fin 10, recurrence 10 12 data j (9-j.val) := by decide +kernel
private theorem s9 : ∀ j : Fin 10, squared data j (9-j.val) := by decide +kernel
private theorem r10 : ∀ j : Fin 11, recurrence 10 12 data j (10-j.val) := by decide +kernel
private theorem s10 : ∀ j : Fin 11, squared data j (10-j.val) := by decide +kernel
private theorem r11 : ∀ j : Fin 12, recurrence 10 12 data j (11-j.val) := by decide +kernel
private theorem s11 : ∀ j : Fin 12, squared data j (11-j.val) := by decide +kernel
private theorem r12 : ∀ j : Fin 13, recurrence 10 12 data j (12-j.val) := by decide +kernel
private theorem s12 : ∀ j : Fin 13, squared data j (12-j.val) := by decide +kernel
private theorem r13 : ∀ j : Fin 14, recurrence 10 12 data j (13-j.val) := by decide +kernel
private theorem s13 : ∀ j : Fin 14, squared data j (13-j.val) := by decide +kernel
private theorem r14 : ∀ j : Fin 15, recurrence 10 12 data j (14-j.val) := by decide +kernel
private theorem s14 : ∀ j : Fin 15, squared data j (14-j.val) := by decide +kernel
private theorem r15 : ∀ j : Fin 16, recurrence 10 12 data j (15-j.val) := by decide +kernel
private theorem s15 : ∀ j : Fin 16, squared data j (15-j.val) := by decide +kernel
private theorem r16 : ∀ j : Fin 17, recurrence 10 12 data j (16-j.val) := by decide +kernel
private theorem s16 : ∀ j : Fin 17, squared data j (16-j.val) := by decide +kernel
private theorem r17 : ∀ j : Fin 18, recurrence 10 12 data j (17-j.val) := by decide +kernel
private theorem s17 : ∀ j : Fin 18, squared data j (17-j.val) := by decide +kernel
private theorem r18 : ∀ j : Fin 19, recurrence 10 12 data j (18-j.val) := by decide +kernel
private theorem s18 : ∀ j : Fin 19, squared data j (18-j.val) := by decide +kernel
private theorem r19 : ∀ j : Fin 20, recurrence 10 12 data j (19-j.val) := by decide +kernel
private theorem s19 : ∀ j : Fin 20, squared data j (19-j.val) := by decide +kernel
private theorem r20 : ∀ j : Fin 21, recurrence 10 12 data j (20-j.val) := by decide +kernel
private theorem s20 : ∀ j : Fin 21, squared data j (20-j.val) := by decide +kernel
private theorem denpos : ∀ h : Fin 41, 0 < data.inv 0 0 h := by decide +kernel
private theorem w0 : sumUpper data 0 < maximumQ := by decide +kernel
private theorem w1 : sumUpper data 1 < maximumQ := by decide +kernel
private theorem w2 : sumUpper data 2 < maximumQ := by decide +kernel
private theorem w3 : sumUpper data 3 < maximumQ := by decide +kernel
private theorem w4 : sumUpper data 4 < maximumQ := by decide +kernel
private theorem w5 : sumUpper data 5 < maximumQ := by decide +kernel
private theorem w6 : sumUpper data 6 < maximumQ := by decide +kernel
private theorem w7 : sumUpper data 7 < maximumQ := by decide +kernel
private theorem w8 : sumUpper data 8 < maximumQ := by decide +kernel
private theorem w9 : sumUpper data 9 < maximumQ := by decide +kernel
private theorem w10 : sumUpper data 10 < maximumQ := by decide +kernel
private theorem w11 : sumUpper data 11 < maximumQ := by decide +kernel
private theorem w12 : sumUpper data 12 < maximumQ := by decide +kernel
private theorem w13 : sumUpper data 13 < maximumQ := by decide +kernel
private theorem w14 : sumUpper data 14 < maximumQ := by decide +kernel
private theorem w15 : sumUpper data 15 < maximumQ := by decide +kernel
private theorem w16 : sumUpper data 16 < maximumQ := by decide +kernel
private theorem w17 : sumUpper data 17 < maximumQ := by decide +kernel
private theorem w18 : sumUpper data 18 < maximumQ := by decide +kernel
private theorem w19 : sumUpper data 19 < maximumQ := by decide +kernel
private theorem w20 : sumUpper data 20 < maximumQ := by decide +kernel
private theorem w21 : sumUpper data 21 < maximumQ := by decide +kernel
private theorem w22 : sumUpper data 22 < maximumQ := by decide +kernel
private theorem w23 : sumUpper data 23 < maximumQ := by decide +kernel
private theorem w24 : sumUpper data 24 < maximumQ := by decide +kernel
private theorem w25 : sumUpper data 25 < maximumQ := by decide +kernel
private theorem w26 : sumUpper data 26 < maximumQ := by decide +kernel
private theorem w27 : sumUpper data 27 < maximumQ := by decide +kernel
private theorem w28 : sumUpper data 28 < maximumQ := by decide +kernel
private theorem w29 : sumUpper data 29 < maximumQ := by decide +kernel
private theorem w30 : sumUpper data 30 < maximumQ := by decide +kernel
private theorem w31 : sumUpper data 31 < maximumQ := by decide +kernel
private theorem w32 : sumUpper data 32 < maximumQ := by decide +kernel
private theorem w33 : sumUpper data 33 < maximumQ := by decide +kernel
private theorem w34 : sumUpper data 34 < maximumQ := by decide +kernel
private theorem w35 : sumUpper data 35 < maximumQ := by decide +kernel
private theorem w36 : sumUpper data 36 < maximumQ := by decide +kernel
private theorem w37 : sumUpper data 37 < maximumQ := by decide +kernel
private theorem w38 : sumUpper data 38 < maximumQ := by decide +kernel
private theorem w39 : sumUpper data 39 < maximumQ := by decide +kernel
private theorem w40 : sumUpper data 40 < maximumQ := by decide +kernel
theorem valid : Verified 10 12 data where
  denominator := denpos
  recur n := by
    rcases n with ⟨n, hn⟩
    interval_cases n
    · simp
    · exact fun j _ => r1 j
    · exact fun j _ => r2 j
    · exact fun j _ => r3 j
    · exact fun j _ => r4 j
    · exact fun j _ => r5 j
    · exact fun j _ => r6 j
    · exact fun j _ => r7 j
    · exact fun j _ => r8 j
    · exact fun j _ => r9 j
    · exact fun j _ => r10 j
    · exact fun j _ => r11 j
    · exact fun j _ => r12 j
    · exact fun j _ => r13 j
    · exact fun j _ => r14 j
    · exact fun j _ => r15 j
    · exact fun j _ => r16 j
    · exact fun j _ => r17 j
    · exact fun j _ => r18 j
    · exact fun j _ => r19 j
    · exact fun j _ => r20 j
  squares n := by
    rcases n with ⟨n, hn⟩
    interval_cases n
    · exact s0
    · exact s1
    · exact s2
    · exact s3
    · exact s4
    · exact s5
    · exact s6
    · exact s7
    · exact s8
    · exact s9
    · exact s10
    · exact s11
    · exact s12
    · exact s13
    · exact s14
    · exact s15
    · exact s16
    · exact s17
    · exact s18
    · exact s19
    · exact s20
  sums h := by
    rcases h with ⟨h, hh⟩
    interval_cases h
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6
    · exact w7
    · exact w8
    · exact w9
    · exact w10
    · exact w11
    · exact w12
    · exact w13
    · exact w14
    · exact w15
    · exact w16
    · exact w17
    · exact w18
    · exact w19
    · exact w20
    · exact w21
    · exact w22
    · exact w23
    · exact w24
    · exact w25
    · exact w26
    · exact w27
    · exact w28
    · exact w29
    · exact w30
    · exact w31
    · exact w32
    · exact w33
    · exact w34
    · exact w35
    · exact w36
    · exact w37
    · exact w38
    · exact w39
    · exact w40
#print axioms valid
end Bohr135.Sector.Sector10to12
