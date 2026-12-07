import RadiusIncrement
import LocalAngle
import FamilyEndpoint

namespace BidiscBohr.RawSector
open Bohr135.Sector Bohr135.Bootstrap Original

def OuterBounds (P : Packet) : Prop := ∀ h : Fin 41, controlSum P h ≤ (99989/100000:ℚ)

private theorem local_outer {θ : ℝ} (hθ : θ ∈ angles) {a b : ℕ} {P : Packet}
    (hp : Verified a b P) (hs : OuterBounds P) (hab : a < b)
    (hlo : (a:ℝ) ≤ q*halfAngle θ) (hhi : q*halfAngle θ ≤ b) :
    phi (rQ:ℝ) θ ≤ (99989/100000:ℝ) + 84*(radiusQ:ℝ)^21 := by
  let x := halfAngle θ
  have h : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  let u := ((b:ℝ)-q*x)/(b-a)
  let v := (q*x-a)/(b-a)
  have hc : Chart x a b u v := by
    refine ⟨div_nonneg (sub_nonneg.mpr hhi) h.le,div_nonneg (sub_nonneg.mpr hlo) h.le,?_,?_⟩
    · dsimp [u,v]; field_simp [h.ne']; ring
    · dsimp [u,v]; field_simp [h.ne']; ring
  have bound := actual_bound_of_cell_general hθ hp hc hs
  norm_num at bound ⊢
  exact bound

theorem exterior_cover {p0 p1 p2 p3 p5 p6 : Packet}
    (h0 : Verified 0 8 p0) (t0 : OuterBounds p0)
    (h1 : Verified 8 9 p1) (t1 : OuterBounds p1)
    (h2 : Verified 9 10 p2) (t2 : OuterBounds p2)
    (h3 : Verified 10 11 p3) (t3 : OuterBounds p3)
    (h5 : Verified 12 16 p5) (t5 : OuterBounds p5)
    (h6 : Verified 16 32 p6) (t6 : OuterBounds p6)
    {r θ : ℝ} (hr : r ∈ Set.Icc lo hi) (hθ : θ ∈ angles) (hout : θ ∉ coreAngles) :
    phi r θ < 99997/100000 := by
  apply exterior_at_sharp_radii hθ hr
  let x := halfAngle θ
  have hx := halfAngle_bounds hθ
  have lo : (0:ℝ) ≤ q*x := mul_nonneg (Nat.cast_nonneg _) hx.1
  have hi : (q:ℝ)*x ≤ 32 := by change 32*x ≤ 32; linarith only [hx.2]
  by_cases c8 : (q:ℝ)*x ≤ 8
  · exact local_outer hθ h0 t0 (by decide) (by simpa using lo) (by simpa using c8)
  by_cases c9 : (q:ℝ)*x ≤ 9
  · exact local_outer hθ h1 t1 (by decide) (by simpa using (lt_of_not_ge c8).le) (by simpa using c9)
  by_cases c10 : (q:ℝ)*x ≤ 10
  · exact local_outer hθ h2 t2 (by decide) (by simpa using (lt_of_not_ge c9).le) (by simpa using c10)
  by_cases c11 : (q:ℝ)*x ≤ 11
  · exact local_outer hθ h3 t3 (by decide) (by simpa using (lt_of_not_ge c10).le) (by simpa using c11)
  have j12 : 12 ≤ (q:ℝ)*x := by
    by_contra! h
    apply hout (core_of_halfAngle hθ ?_)
    change 11 / 32 ≤ x ∧ x ≤ 12/32
    change 32*x < 12 at h
    change ¬32*x ≤ 11 at c11
    constructor <;> linarith
  by_cases c16 : (q:ℝ)*x ≤ 16
  · exact local_outer hθ h5 t5 (by decide) (by simpa using j12) (by simpa using c16)
  exact local_outer hθ h6 t6 (by decide) (by simpa using (lt_of_not_ge c16).le) (by simpa using hi)

theorem near_one_witness {r : ℝ} (hr : r ∈ Set.Icc lo hi) :
    ∃ θ ∈ angles, 99999/100000 < phi r θ := by
  have hlu : lo ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1,endpoints_ordered.2.1.trans endpoints_ordered.2.2⟩
  have hhu : hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1.trans endpoints_ordered.2.1,endpoints_ordered.2.2⟩
  obtain ⟨θ,hθ,heq,_⟩ := family_attains family_uniform_envelope hhu
  have hh := upper_endpoint_family
  rw [←heq] at hh
  have hinc := radial_increment hθ hlu hhu endpoints_ordered.2.1.le
  have hb : 2*((1-hi)⁻¹*(1-hi)⁻¹-(1-lo)⁻¹*(1-lo)⁻¹) < 1/100000 := by
    norm_num [hi,lo,lowerNumerator]
  have hlow : 99999/100000 < phi lo θ := by linarith only [hh,hinc,hb]
  refine ⟨θ,hθ,hlow.trans_le ?_⟩
  rcases hr.1.eq_or_lt with he | h
  · exact he ▸ le_rfl
  · exact (phi_strict_in_radius θ hlu.1.le h (phi_summable family_uniform_envelope
      ⟨hlu.1.trans h,hr.2.trans_lt hhu.2⟩ hθ)).le

#print axioms exterior_cover
#print axioms near_one_witness
end BidiscBohr.RawSector
