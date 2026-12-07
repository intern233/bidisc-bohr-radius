import RawSectorBase
namespace BidiscBohr.RawSector
open Bohr135.Sector Bohr135.Bootstrap Original

private def CoveredAt (x : ℝ) : Prop :=
  ∃ (a b : ℕ) (P : Packet) (u v : ℝ), Verified a b P ∧ RawBounds P ∧ Chart x a b u v

private theorem local_cover {a b : ℕ} {P : Packet} (valid : Verified a b P) (raw : RawBounds P)
    (hab : a < b) {x : ℝ} (hlo : (a:ℝ) ≤ q*x) (hhi : q*x ≤ b) : CoveredAt x := by
  have h : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  refine ⟨a,b,P,((b:ℝ)-q*x)/(b-a),(q*x-a)/(b-a),valid,raw,?_,?_,?_,?_⟩
  · exact div_nonneg (sub_nonneg.mpr hhi) h.le
  · exact div_nonneg (sub_nonneg.mpr hlo) h.le
  · field_simp [h.ne']; ring
  · field_simp [h.ne']; ring

theorem family_max_raw {p0 p1 p2 p3 p4 p5 p6 : Packet}
    (h0 : Verified 0 8 p0) (t0 : RawBounds p0)
    (h1 : Verified 8 9 p1) (t1 : RawBounds p1)
    (h2 : Verified 9 10 p2) (t2 : RawBounds p2)
    (h3 : Verified 10 11 p3) (t3 : RawBounds p3)
    (h4 : Verified 11 12 p4) (t4 : RawBounds p4)
    (h5 : Verified 12 16 p5) (t5 : RawBounds p5)
    (h6 : Verified 16 32 p6) (t6 : RawBounds p6)
    : familyMaximum (rQ:ℝ) < 1 := by
  have hcov {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : CoveredAt x := by
    have lo : (0:ℝ) ≤ q*x := mul_nonneg (Nat.cast_nonneg _) hx.1
    have hi : (q:ℝ)*x ≤ 32 := by change 32*x ≤ 32; linarith only [hx.2]
    by_cases c8 : (q:ℝ)*x ≤ 8
    · exact local_cover h0 t0 (by decide) (by simpa using lo) (by simpa using c8)
    by_cases c9 : (q:ℝ)*x ≤ 9
    · exact local_cover h1 t1 (by decide) (by simpa using (lt_of_not_ge c8).le) (by simpa using c9)
    by_cases c10 : (q:ℝ)*x ≤ 10
    · exact local_cover h2 t2 (by decide) (by simpa using (lt_of_not_ge c9).le) (by simpa using c10)
    by_cases c11 : (q:ℝ)*x ≤ 11
    · exact local_cover h3 t3 (by decide) (by simpa using (lt_of_not_ge c10).le) (by simpa using c11)
    by_cases c12 : (q:ℝ)*x ≤ 12
    · exact local_cover h4 t4 (by decide) (by simpa using (lt_of_not_ge c11).le) (by simpa using c12)
    by_cases c16 : (q:ℝ)*x ≤ 16
    · exact local_cover h5 t5 (by decide) (by simpa using (lt_of_not_ge c12).le) (by simpa using c16)
    exact local_cover h6 t6 (by decide) (by simpa using (lt_of_not_ge c16).le) (by simpa using hi)
  have hunit : (rQ:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by constructor <;> norm_num [rQ]
  obtain ⟨θ,hθ,hm,_⟩ := family_attains family_uniform_envelope hunit
  obtain ⟨a,b,P,u,v,hp,hs,hc⟩ := hcov (halfAngle_bounds hθ)
  rw [← hm]
  exact (actual_bound_of_cell hθ hp hc hs).trans_lt (by norm_num [cap,radiusQ])

end BidiscBohr.RawSector
