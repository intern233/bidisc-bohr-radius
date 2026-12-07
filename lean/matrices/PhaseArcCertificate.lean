import HermitianCertificate
import PhaseArcGeometry

open scoped Matrix MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate

/-- Positive semidefiniteness of a complex phase-affine pencil at three
vertices controls every phase in their real convex hull. D may already include
an observed cost or a projection threshold. -/
theorem phase_triangle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (A : ℂ →ₗ[ℝ] Matrix ι ι ℂ) {x p v q : ℂ}
    (h : TriangleBlend x p v q) (hp : (D+A p).PosSemidef)
    (hv : (D+A v).PosSemidef) (hq : (D+A q).PosSemidef) :
    (D+A x).PosSemidef := by
  obtain ⟨l,m,r,hl,hm,hr,hs,hx⟩ := h
  have he : D + A x = l • (D+A p) + m • (D+A v) + r • (D+A q) := by
    calc
      _ = (l+m+r) • D + (l • A p + m • A v + r • A q) := by
        simp only [hs, one_smul, hx, map_add, map_smul]
      _ = _ := by simp only [add_smul,smul_add]; abel
  rw [he]
  exact ((hp.smul hl).add (hv.smul hm)).add (hq.smul hr)

/-- The nine Cartesian-product vertex checks imply positivity over a pair
of arcs, including correlated simultaneous choices of the two phases. -/
theorem phase_triangle_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (A B : ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    {x p v q y p' v' q' : ℂ} (hx : TriangleBlend x p v q) (hy : TriangleBlend y p' v' q')
    (hv : ∀ a ∈ ({p,v,q} : Set ℂ), ∀ b ∈ ({p',v',q'} : Set ℂ),
      (D+A a+B b).PosSemidef) :
    (D+A x+B y).PosSemidef := by
  have hfixed (a : ℂ) (ha : a ∈ ({p,v,q} : Set ℂ)) : (D+A a+B y).PosSemidef :=
    phase_triangle (D+A a) B hy (hv a ha _ (by simp)) (hv a ha _ (by simp)) (hv a ha _ (by simp))
  have hfixed' (a : ℂ) (ha : a ∈ ({p,v,q} : Set ℂ)) : (D+B y+A a).PosSemidef := by
    simpa only [add_right_comm D] using hfixed a ha
  have h := phase_triangle (D+B y) A hx (hfixed' _ (by simp)) (hfixed' _ (by simp)) (hfixed' _ (by simp))
  simpa only [add_right_comm D] using h

/-- An exclusion cost in both directions, together with total constant mass
two, contradicts the exact slack cutoff used for all the excluded arcs. -/
theorem excluded_phase_impossible {m₁ m₂ c₁ c₂ δ : ℝ}
    (hm : m₁+m₂=2) (h₁ : (2021/1000000000)*m₁ ≤ c₁)
    (h₂ : (2021/1000000000)*m₂ ≤ c₂)
    (hδ : c₁+c₂ ≤ δ) (hd : δ ≤ 404/100000000) : False := by
  linarith

end BidiscBohr.Certificate
