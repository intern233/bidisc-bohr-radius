import SectorCover
import FamilyPositive

namespace Bohr135.Sector
open BidiscBohr.Bernstein BidiscBohr.Original

noncomputable def halfAngle (θ : ℝ) := Real.sin θ/(1+Real.cos θ)

theorem halfAngle_bounds {θ : ℝ} (hθ : θ ∈ angles) :
    0 ≤ halfAngle θ ∧ halfAngle θ ≤ 1 := by
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith only [Real.pi_pos,hθ.1],hθ.2⟩)
  have hs := Real.sin_nonneg_of_mem_Icc (show θ ∈ Set.Icc 0 Real.pi by
    exact ⟨hθ.1,by linarith only [Real.pi_pos,hθ.2]⟩)
  have hd : 0 < 1+Real.cos θ := by linarith
  exact ⟨div_nonneg hs hd.le,
    (div_le_one hd).mpr (by linarith only [Real.sin_le_one θ,hc])⟩

private theorem quad (a b c : ℤ) (u v : ℝ) :
    evalH 2 (fun i => ((triple a b c i:ℤ):ℝ)) u v =
      a*u^2+b*u*v+c*v^2 := by
  simp [evalH,Finset.sum_range_succ,triple]

theorem chart_parameters {a b : ℕ} {θ u v : ℝ} (hθ : θ ∈ angles)
    (h : Chart (halfAngle θ) a b u v) :
    let e (p : Pol) := evalH 2 (fun i => (p i:ℝ)) u v
    e (C a b)/e (D a b) = Real.cos θ ∧ e (S a b)/e (D a b) = Real.sin θ := by
  dsimp only
  obtain ⟨hu,hv,huv,hx⟩ := h
  have hq : (q:ℝ)=32 := by norm_num [q]
  let x := halfAngle θ
  change (a:ℝ)*u+(b:ℝ)*v=(q:ℝ)*x at hx
  have ed : evalH 2 (fun i => ((D a b i:ℤ):ℝ)) u v =
      (q:ℝ)^2*(1+x^2) := by
    rw [D,quad]
    push_cast
    calc
      _ = (q:ℝ)^2*(u+v)^2+((a:ℝ)*u+b*v)^2 := by ring
      _ = _ := by rw [huv,hx]; ring
  have ec : evalH 2 (fun i => ((C a b i:ℤ):ℝ)) u v =
      (q:ℝ)^2*(1-x^2) := by
    rw [C,quad]
    push_cast
    calc
      _ = (q:ℝ)^2*(u+v)^2-((a:ℝ)*u+b*v)^2 := by ring
      _ = _ := by rw [huv,hx]; ring
  have es : evalH 2 (fun i => ((S a b i:ℤ):ℝ)) u v =
      (q:ℝ)^2*(2*x) := by
    rw [S,quad]
    push_cast
    calc
      _ = 2*(q:ℝ)*(u+v)*((a:ℝ)*u+b*v) := by ring
      _ = _ := by rw [huv,hx]; ring
  have hc := Real.cos_nonneg_of_mem_Icc (show θ ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith only [Real.pi_pos,hθ.1],hθ.2⟩)
  have hden : 0 < 1 + Real.cos θ := by linarith
  have hrel : x*(1+Real.cos θ)=Real.sin θ := div_mul_cancel₀ _ hden.ne'
  have hcircle := Real.sin_sq_add_cos_sq θ
  have hdpos : 0 < (q:ℝ)^2*(1+x^2) := by rw [hq]; positivity
  rw [ed,ec,es,div_eq_iff hdpos.ne',div_eq_iff hdpos.ne']
  have h1 : (1-x^2)=Real.cos θ*(1+x^2) := by
    dsimp [x,halfAngle]
    field_simp [hden.ne']
    linear_combination -(1+Real.cos θ)*hcircle
  have h2 : 2*x=Real.sin θ*(1+x^2) := by
    dsimp [x,halfAngle]
    field_simp [hden.ne']
    linear_combination - Real.sin θ*hcircle
  constructor
  · rw [h1]; ring
  · rw [h2]; ring

#print axioms chart_parameters
end Bohr135.Sector
