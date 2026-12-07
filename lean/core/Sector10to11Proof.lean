import Sector10to11Arithmetic0
import Sector10to11Arithmetic1
import Sector10to11Arithmetic2
import Sector10to11Arithmetic3
import Sector10to11Arithmetic4
import Sector10to11Arithmetic5
import Sector10to11Arithmetic6
import Sector10to11Arithmetic7
import Sector10to11Arithmetic8
namespace Bohr135.Sector.Sector10to11
theorem valid : Verified 10 11 data where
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
end Bohr135.Sector.Sector10to11
