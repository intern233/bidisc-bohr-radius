import CompressionPowers
import Mathlib.Analysis.CStarAlgebra.Basic

/-! Both off-diagonal leakage estimates follow from compression onto the polar
unitary in an arbitrary C*-algebra. -/
namespace Bohr135.Bootstrap
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

private theorem polar_defect (X Y : A) (hX : ‖X‖≤1) (hY : ‖Y‖≤1)
    {t : ℝ} (hd : ‖X-Y‖≤t) : ‖star Y*Y-star X*X‖≤2*t := by
  have hyx : ‖Y-X‖≤t := by rw [norm_sub_rev]; exact hd
  have ht := (norm_nonneg _).trans hd
  calc
    _ = ‖star Y*(Y-X)+star (Y-X)*X‖ := by rw [star_sub]; congr 1; noncomm_ring
    _ ≤ ‖star Y*(Y-X)‖+‖star (Y-X)*X‖ := norm_add_le _ _
    _ ≤ ‖star Y‖*‖Y-X‖+‖star (Y-X)‖*‖X‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ 1*t+t*1 := by
      simp only [norm_star]
      exact add_le_add (mul_le_mul hY hyx (norm_nonneg _) (by norm_num))
        (mul_le_mul hyx hX (norm_nonneg _) ht)
    _ = _ := by ring

private theorem left_defect (P Q L : A) (hp : P*P=P) (hq : Q*Q=Q)
    (hsp : star P=P) (hsq : star Q=Q) (hs : P+Q=1) (hL : star L*L=1) :
    star (Q*L*P)*(Q*L*P)+star (P*L*P)*(P*L*P)=P := by
  calc
    _ = P*star L*(Q*Q+P*P)*L*P := by simp only [star_mul,hsp,hsq]; noncomm_ring
    _ = P*(star L*L)*P := by rw [hq,hp,add_comm Q P,hs]; simp [mul_assoc]
    _ = P := by rw [hL,mul_one,hp]

/-- If L is unitary, P,Q are complementary orthogonal projections and U is
unitary on P, proximity to U forces both off-diagonal blocks to be small. -/
theorem polar_cross_bounds (P Q L U : A) (hp : P*P=P) (hq : Q*Q=Q)
    (hsp : star P=P) (hsq : star Q=Q) (hs : P+Q=1)
    (hL : star L*L=1) (hL' : L*star L=1) (hU : star U*U=P) (hU' : U*star U=P)
    (hA : ‖P*L*P‖≤1) (hnU : ‖U‖≤1) {t : ℝ} (ht : 0≤t) (hprox : ‖P*L*P-U‖≤t) :
    ‖Q*L*P‖≤Real.sqrt (2*t) ∧ ‖P*L*Q‖≤Real.sqrt (2*t) := by
  have step (L' U' : A) (iL : star L'*L'=1) (iU : star U'*U'=P)
      (iA : ‖P*L'*P‖≤1) (iN : ‖U'‖≤1) (iD : ‖P*L'*P-U'‖≤t) : ‖Q*L'*P‖≤Real.sqrt (2*t) := by
    apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    calc
      ‖Q*L'*P‖^2 = ‖star (Q*L'*P)*(Q*L'*P)‖ := by rw [CStarRing.norm_star_mul_self,sq]
      _ = ‖star U'*U'-star (P*L'*P)*(P*L'*P)‖ := by
        rw [iU]; congr 1
        exact eq_sub_of_add_eq (left_defect P Q L' hp hq hsp hsq hs iL)
      _ ≤ 2*t := polar_defect _ _ iA iN iD
  refine ⟨step L U hL hU hA hnU hprox, ?_⟩
  have sx : star (P*L*P) = P*star L*P := by simp [star_mul,hsp,mul_assoc]
  have sqp : star (P*L*Q) = Q*star L*P := by simp [star_mul,hsp,hsq,mul_assoc]
  rw [← norm_star (P*L*Q),sqp]
  apply step (star L) (star U)
  · simpa using hL'
  · simpa using hU'
  · rw [← sx,norm_star]; exact hA
  · rwa [norm_star]
  · rw [← sx,← star_sub,norm_star]; exact hprox

#print axioms polar_cross_bounds
end Bohr135.Bootstrap
