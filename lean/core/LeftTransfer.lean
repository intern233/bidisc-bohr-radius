import TransposeModel
import HilbertTransfer
import Mathlib.Analysis.Analytic.Constructions
noncomputable section
namespace Bidisc.Agler
open ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder
def discPencil (p : ℂ × ℂ) : PlaneEnd := pencil p.1 p.2
theorem discPencil_analytic (p : ℂ × ℂ) : AnalyticAt ℂ discPencil p := by
  have lin : discPencil = fun q : ℂ × ℂ => q.1 • (pencil 1 0:PlaneEnd) + q.2 • pencil 0 1 := by
    funext q
    ext1 x
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · change q.1*x.fst=q.1*(1*x.fst)+q.2*(0*x.fst); ring
    · change q.2*x.snd=q.1*(0*x.snd)+q.2*(1*x.snd); ring
  rw [lin]; exact (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)

theorem discPencil_zero : discPencil 0=0 := by
  apply norm_le_zero_iff.mp; simpa [discPencil] using pencil_norm (E:=ℂ) (F:=ℂ) 0 0

def comparisonG (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) : PlaneEnd :=
  let X := W p*(↑Q⁻¹:PlaneEnd)
  let Y := (Q:PlaneEnd)*discPencil p
  (1-X)*Ring.inverse (1-Y*X)*(1-Y)

def comparisonF (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) : PlaneEnd :=
  (1/2:ℝ) • comparisonG Q W p

theorem two_smul_F (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (p : ℂ × ℂ) :
    (2:ℝ) • comparisonF Q W p = comparisonG Q W p := by
  rw [comparisonF,smul_smul]; norm_num

theorem comparison_F_zero (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (P : PlaneEnd)
    (hz : W 0=P*(Q:PlaneEnd)) : comparisonF Q W 0=(1/2:ℝ) • (1-P) := by
  simp [comparisonF,comparisonG,discPencil_zero,hz,mul_assoc]

private theorem conjugate_factor (Q R V : PlaneEndˣ) (Z G : PlaneEnd)
    (D E : PlaneEndˣ) (hd : D=Q*R*Q⁻¹) (he : E=Q*V*Q⁻¹)
    (diff : (↑D⁻¹:PlaneEnd)-(↑E⁻¹:PlaneEnd)=(↑D⁻¹:PlaneEnd)*((Q:PlaneEnd)*Z)*G*(↑D⁻¹:PlaneEnd)) :
    (↑R⁻¹:PlaneEnd)-(↑V⁻¹:PlaneEnd)=(↑R⁻¹:PlaneEnd)*Z*G*(Q:PlaneEnd)*(↑R⁻¹:PlaneEnd) := by
  subst D
  subst E
  have h := congrArg (fun A : PlaneEnd => (↑Q⁻¹:PlaneEnd)*A*(Q:PlaneEnd)) diff
  simpa [mul_sub,sub_mul,mul_assoc] using h

/-- The same explicit analytic operator G has nonnegative real part and
factors the difference of the true two resolvents in the paper's ZQ order. -/
theorem left_transfer_at (Q : PlaneEndˣ) (W : ℂ × ℂ → PlaneEnd) (p : DiscData)
    (hQ : ‖(Q:PlaneEnd)‖≤1) (hQi : ‖(↑Q⁻¹:PlaneEnd)‖≤1)
    (hol : AnalyticAt ℂ W p.val) (hW : ‖W p.val‖≤1)
    (V : PlaneEndˣ) (hV : (V:PlaneEnd) = 1-discPencil p.val*W p.val) :
    AnalyticAt ℂ (comparisonF Q W) p.val ∧
    0 ≤ comparisonF Q W p.val + star (comparisonF Q W p.val) ∧
    ∃ R : PlaneEndˣ, (R:PlaneEnd)=1-discPencil p.val*(Q:PlaneEnd) ∧
      (↑R⁻¹:PlaneEnd)-(↑V⁻¹:PlaneEnd) =
        (↑R⁻¹:PlaneEnd)*discPencil p.val*comparisonG Q W p.val*(Q:PlaneEnd)*(↑R⁻¹:PlaneEnd) := by
  let X := fun q : ℂ × ℂ => W q*(↑Q⁻¹:PlaneEnd)
  let Y := fun q : ℂ × ℂ => (Q:PlaneEnd)*discPencil q
  let Z := discPencil p.val
  have hZ : ‖Z‖<1 := (pencil_norm _ _).trans_lt (max_lt p.property.1 p.property.2)
  have hx : ‖X p.val‖≤1 := (norm_mul_le _ _).trans ((mul_le_one₀ hW (norm_nonneg _) hQi))
  have hy : ‖Y p.val‖<1 := (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_left (norm_nonneg _) hQ).trans_lt hZ)
  obtain ⟨D,E,G,hD,hE,hG,positive,diff⟩ := BidiscBohr.Transfer.hilbert_resolvent (X p.val) (Y p.val) hx hy
  have val : comparisonG Q W p.val=G := by
    change (1-X p.val)*Ring.inverse (1-Y p.val*X p.val)*(1-Y p.val)=G
    rw [← hE,Ring.inverse_unit,← hD,hG]
  have ax : AnalyticAt ℂ X p.val := hol.mul analyticAt_const
  have ay : AnalyticAt ℂ Y p.val := analyticAt_const.mul (discPencil_analytic _)
  have ae : AnalyticAt ℂ (fun q => 1-Y q*X q) p.val := analyticAt_const.sub (ay.mul ax)
  have ai : AnalyticAt ℂ Ring.inverse (1-Y p.val*X p.val) := hE ▸ analyticAt_inverse (𝕜:=ℂ) E
  have ag : AnalyticAt ℂ (comparisonG Q W) p.val :=
    ((analyticAt_const.sub ax).mul (ai.comp (f:=fun q => 1-Y q*X q) ae)).mul (analyticAt_const.sub ay)
  refine ⟨(ag.const_smul (c:=(1/2:ℝ))),?_,?_⟩
  · change 0≤(1/2:ℝ) • comparisonG Q W p.val + star ((1/2:ℝ) • comparisonG Q W p.val)
    rw [val]
    have hs : star ((1/2:ℝ) • G) = (1/2:ℝ) • star G := by
      rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),RCLike.real_smul_eq_coe_smul (K:=ℂ),star_smul]
      congr 1
      exact Complex.conj_ofReal _
    rw [hs,← smul_add (1/2:ℝ) G (star G)]
    exact smul_nonneg (by norm_num) positive
  have hzq : ‖Z*(Q:PlaneEnd)‖<1 := (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hQ).trans_lt hZ)
  let R := Units.oneSub (Z*(Q:PlaneEnd)) hzq
  have hR : (R:PlaneEnd)=1-Z*(Q:PlaneEnd) := Units.val_oneSub _ _
  have hd' : D=Q*R*Q⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul,hD,hR]
    change 1-(Q:PlaneEnd)*Z = (Q:PlaneEnd)*(1-Z*(Q:PlaneEnd))*(↑Q⁻¹:PlaneEnd)
    simp [mul_sub,sub_mul,mul_assoc]
  have he' : E=Q*V*Q⁻¹ := by
    apply Units.ext
    simp only [Units.val_mul,hE,hV]
    change 1-((Q:PlaneEnd)*Z)*(W p.val*(↑Q⁻¹:PlaneEnd))=(Q:PlaneEnd)*(1-Z*W p.val)*(↑Q⁻¹:PlaneEnd)
    simp [mul_sub,sub_mul,mul_assoc]
  refine ⟨R,hR,?_⟩
  rw [val]
  exact conjugate_factor Q R V Z G D E hd' he' diff

end Bidisc.Agler
#print axioms Bidisc.Agler.left_transfer_at
