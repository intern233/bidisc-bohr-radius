import C59a
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Convex.Function

/-! The page-one statement in the Schur/Taylor definitions used by the public
C59a project. The final proposition is a definition, followed by theorems
establishing the deductions from explicitly listed analytic inputs. -/

namespace BidiscBohr.Original
open Optim.BohrRadius
open scoped BigOperators

noncomputable section

def phase (θ : ℝ) : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I

def hTheta (θ : ℝ) (p : ℂ × ℂ) : ℂ :=
  (phase θ * (p.1 + p.2) / 2 - p.1 * p.2) /
    (1 - (Real.cos θ : ℂ) * (p.1 + p.2) + p.1 * p.2)

/-- The denominator has constant coefficient one, so the verified recurrence
for a rational bidisc germ applies directly. -/
def coeff (θ : ℝ) : ℕ → ℕ → ℂ :=
  ratCoeff 0 (phase θ / 2) (phase θ / 2) (-1)
    (-(Real.cos θ : ℂ)) (-(Real.cos θ : ℂ)) 1

theorem coeff_germ (θ : ℝ) : HasBidiscCoefficients (hTheta θ) (coeff θ) := by
  have h := hasBidiscCoefficients_rat 0 (phase θ / 2) (phase θ / 2) (-1)
    (-(Real.cos θ : ℂ)) (-(Real.cos θ : ℂ)) 1
  convert h using 1
  · funext p
    unfold hTheta ratNum ratDen
    congr 1 <;> ring
  · rfl

@[simp] theorem coeff_zero (θ : ℝ) : coeff θ 0 0 = 0 := by simp [coeff, ratCoeff]

theorem coeff_first (θ : ℝ) : coeff θ 1 0 = phase θ / 2 ∧ coeff θ 0 1 = phase θ / 2 := by
  constructor <;> simp [coeff, ratCoeff]

theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  simpa [phase, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using
    Complex.norm_cos_add_sin_mul_I θ

def weight (a : ℕ → ℕ → ℂ) (r : ℝ) (i : ℕ × ℕ) : ℝ := ‖a i.1 i.2‖ * r^(i.1+i.2)

def phi (r θ : ℝ) : ℝ := 2 * ∑' i : ℕ × ℕ, weight (coeff θ) r i

def angles : Set ℝ := Set.Icc 0 (Real.pi / 2)

def familyMaximum (r : ℝ) : ℝ := sSup (phi r '' angles)

def lowerNumerator : ℕ := 30282527949098759482183419406317385572566727691172275322575077

def lo : ℝ := (lowerNumerator : ℝ) / 10^62
def hi : ℝ := ((lowerNumerator : ℝ) + 2) / 10^62

/-- The interval, the equation at the actual bidisc Bohr radius, the unique
solution in (0,1), and the unique maximizing angle, as in the opening theorem. -/
def MainStatement : Prop :=
  lo < bohrRadius ∧ bohrRadius < hi ∧
  bohrRadius ∈ Set.Ioo (0 : ℝ) 1 ∧ familyMaximum bohrRadius = 1 ∧
  (∀ r ∈ Set.Ioo (0 : ℝ) 1, familyMaximum r = 1 → r = bohrRadius) ∧
  ∃! θ : ℝ, θ ∈ angles ∧ phi bohrRadius θ = familyMaximum bohrRadius

theorem weight_nonneg (a : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) (i : ℕ × ℕ) :
    0 ≤ weight a r i := mul_nonneg (norm_nonneg _) (pow_nonneg hr _)

theorem weight_mono (a : ℕ → ℕ → ℂ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (i : ℕ × ℕ) :
    weight a r i ≤ weight a s i :=
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs _) (norm_nonneg _)

theorem phi_strict_in_radius (θ : ℝ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s)
    (hs : Summable (weight (coeff θ) s)) : phi r θ < phi s θ := by
  have hmono := weight_mono (coeff θ) hr hrs.le
  have hsum := hs.of_nonneg_of_le (weight_nonneg _ hr) hmono
  have hone : weight (coeff θ) r (1,0) < weight (coeff θ) s (1,0) := by
    simp [weight, (coeff_first θ).1, norm_phase]
    linarith
  exact mul_lt_mul_of_pos_left (Summable.tsum_lt_tsum hmono hone hsum hs) (by norm_num)

theorem admissible_downwards {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hs : IsBohrAdmissible s) : IsBohrAdmissible r := by
  intro f a hf ha N
  exact (finiteMajorant_mono hr hrs).trans (hs f a hf ha N)

def Violated (r : ℝ) : Prop :=
  ∃ f a N, IsSchur f ∧ HasBidiscCoefficients f a ∧ 1 < finiteMajorant a r N

theorem violated_iff (r : ℝ) : Violated r ↔ ¬ IsBohrAdmissible r := by
  classical
  unfold Violated IsBohrAdmissible
  push Not
  aesop

/-- The proof of the upper cut only needs counterexamples below one. A larger
admissible radius would also make a radius lying strictly between ρ and one
admissible by monotonicity of every rectangular partial sum. -/
theorem radius_eq_of_cut {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hadm : IsBohrAdmissible ρ) (hviol : ∀ r ∈ Set.Ioo ρ 1, Violated r) :
    bohrRadius = ρ := by
  let radii : Set ℝ := insert 0 {r : ℝ | 0 < r ∧ IsBohrAdmissible r}
  have hub : ρ ∈ upperBounds radii := by
    intro x hx
    rcases hx with rfl | ⟨hxpos, hxadm⟩
    · exact hρ.1.le
    · by_contra! h
      obtain ⟨s, hs, hs'⟩ := exists_between (lt_min h hρ.2)
      exact (violated_iff s).mp (hviol s ⟨hs, (lt_min_iff.mp hs').2⟩)
        (admissible_downwards (hρ.1.trans hs).le (lt_min_iff.mp hs').1.le hxadm)
  have hmem : ρ ∈ radii := Set.mem_insert_of_mem _ ⟨hρ.1, hadm⟩
  exact le_antisymm (csSup_le ⟨ρ,hmem⟩ hub) (le_csSup ⟨ρ,hub⟩ hmem)

private def box (N : ℕ) : Finset (ℕ × ℕ) :=
  Finset.range (N+1) ×ˢ Finset.range (N+1)

private theorem boxSum (a : ℕ → ℕ → ℂ) (r : ℝ) (N : ℕ) :
    ∑ i ∈ box N, weight a r i = finiteMajorant a r N :=
  Finset.sum_product _ _ _

/-- For a nonnegative radius, the public finite rectangular definition is
exactly the usual absolutely convergent Bohr sum condition. -/
theorem rectangles_iff_series (a : ℕ → ℕ → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (∀ N, finiteMajorant a r N ≤ 1) ↔
      Summable (weight a r) ∧ (∑' i, weight a r i) ≤ 1 := by
  constructor
  · intro h
    have hall (s : Finset (ℕ × ℕ)) : ∑ i ∈ s, weight a r i ≤ 1 := by
      let N := s.sup fun i => max i.1 i.2
      have hsub : s ⊆ box N := by
        intro i hi
        have hm : max i.1 i.2 ≤ N := Finset.le_sup (f := fun i : ℕ × ℕ => max i.1 i.2) hi
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩
      calc
        _ ≤ ∑ i ∈ box N, weight a r i :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => weight_nonneg _ hr i)
        _ = _ := boxSum _ _ _
        _ ≤ _ := h N
    have hs := summable_of_sum_le (weight_nonneg _ hr) hall
    exact ⟨hs, hs.tsum_le_of_sum_le hall⟩
  · rintro ⟨hs, hbound⟩ N
    rw [← boxSum]
    exact (hs.sum_le_tsum (box N) (fun i _ => weight_nonneg _ hr i)).trans hbound

theorem admissible_iff_series {r : ℝ} (hr : 0 ≤ r) :
    IsBohrAdmissible r ↔ ∀ (f : ℂ × ℂ → ℂ) (a : ℕ → ℕ → ℂ),
      IsSchur f → HasBidiscCoefficients f a →
        Summable (weight a r) ∧ (∑' i, weight a r i) ≤ 1 := by
  constructor <;> intro h f a hf ha
  · exact (rectangles_iff_series _ hr).mp (h f a hf ha)
  · exact (rectangles_iff_series _ hr).mpr (h f a hf ha)

theorem coeff_at_origin {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (h : HasBidiscCoefficients f a) : f (0,0) = a 0 0 := by
  obtain ⟨ρ,hρ,_,h⟩ := h
  have ht := h 0 0 (by simpa using hρ) (by simpa using hρ)
  apply ht.unique
  convert hasSum_ite_eq (0,0) (a 0 0) using 1
  funext ⟨j,k⟩
  cases j <;> cases k <;> simp

theorem admissible_zero : IsBohrAdmissible 0 := by
  intro f a hf ha N
  have hf0 := hf.2 (0,0) (by simp [unitBidisc])
  rw [coeff_at_origin ha] at hf0
  have hw (j k : ℕ) : ‖a j k‖ * (0 : ℝ)^(j+k) =
      if j = 0 then (if k = 0 then ‖a 0 0‖ else 0) else 0 := by
    cases j <;> cases k <;> simp
  simpa [finiteMajorant, hw] using hf0

theorem admissible_le_one {r : ℝ} (hadm : IsBohrAdmissible r) : r ≤ 1 := by
  have hf : IsSchur (fun p : ℂ × ℂ => p.1) := ⟨analyticOn_fst, fun _ hp => hp.1.le⟩
  have ha := hasBidiscCoefficients_rat 0 1 0 0 0 0 0
  simp [ratNum, ratDen] at ha
  have hh := hadm _ _ hf ha 1
  simpa [finiteMajorant, Finset.sum_range_succ, ratCoeff] using hh

theorem admissible_closed : IsClosed {r : ℝ | IsBohrAdmissible r} := by
  simp only [IsBohrAdmissible, Set.ofPred_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun a =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun N =>
      isClosed_le (continuous_finiteMajorant a N) continuous_const

theorem radius_is_admissible : IsBohrAdmissible bohrRadius := by
  let radii : Set ℝ := insert 0 {r : ℝ | 0 < r ∧ IsBohrAdmissible r}
  have hbdd : BddAbove radii := ⟨1, by
    intro r hr
    rcases hr with rfl | ⟨_,ha⟩
    · norm_num
    · exact admissible_le_one ha⟩
  have hsub : radii ⊆ {r : ℝ | IsBohrAdmissible r} := by
    intro r hr
    rcases hr with rfl | ⟨_,ha⟩
    · exact admissible_zero
    · exact ha
  exact admissible_closed.closure_subset <|
    closure_mono hsub <| csSup_mem_closure (Set.insert_nonempty 0 _) hbdd

theorem admissible_iff_le_radius {r : ℝ} (hr : 0 ≤ r) :
    IsBohrAdmissible r ↔ r ≤ bohrRadius := by
  constructor
  · intro h
    apply le_csSup (s := insert 0 {r : ℝ | 0 < r ∧ IsBohrAdmissible r})
    · refine ⟨1, ?_⟩
      rintro x (rfl | ⟨_,hx⟩)
      · norm_num
      · exact admissible_le_one hx
    · rcases hr.eq_or_lt with he | hp
      · exact he ▸ Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ ⟨hp,h⟩
  · intro h
    exact admissible_downwards hr h radius_is_admissible

theorem coeff_continuous (j k : ℕ) : Continuous (fun θ => coeff θ j k) := by
  have hp : Continuous phase :=
    (Complex.continuous_ofReal.comp Real.continuous_cos).add
      ((Complex.continuous_ofReal.comp Real.continuous_sin).mul continuous_const)
  rw [continuous_iff_continuousAt]
  intro x
  exact continuousAt_ratCoeff continuousAt_const (hp.continuousAt.div_const 2)
    (hp.continuousAt.div_const 2) continuousAt_const
    ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.continuousAt)
    ((Complex.continuous_ofReal.comp Real.continuous_cos).neg.continuousAt)
    continuousAt_const j k

def UniformEnvelope : Prop :=
  ∀ R ∈ Set.Ioo (0 : ℝ) 1, ∃ M : ℕ × ℕ → ℝ, Summable M ∧
    ∀ θ ∈ angles, ∀ i, weight (coeff θ) R i ≤ M i

theorem phi_joint_continuous (env : UniformEnvelope) {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (fun p : ℝ × ℝ => phi p.1 p.2) (Set.Icc 0 R ×ˢ angles) := by
  obtain ⟨M,hM,hbound⟩ := env R hR
  apply continuousOn_const.mul
  apply continuousOn_tsum (u := M)
  · intro i
    exact (((coeff_continuous i.1 i.2).comp continuous_snd).norm.mul
      (continuous_fst.pow (i.1+i.2))).continuousOn
  · exact hM
  · intro i p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ hp.1.1 _)]
    exact (weight_mono _ hp.1.1 hp.1.2 i).trans (hbound _ hp.2 i)

theorem phi_summable (env : UniformEnvelope) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    {θ : ℝ} (hθ : θ ∈ angles) : Summable (weight (coeff θ) r) := by
  obtain ⟨M,hM,hbound⟩ := env r hr
  exact hM.of_nonneg_of_le (weight_nonneg _ hr.1.le) (hbound θ hθ)

private theorem theta_zero_mem : (0 : ℝ) ∈ angles :=
  ⟨le_rfl, by positivity⟩

theorem phi_angle_continuous (env : UniformEnvelope) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn (phi r) angles := by
  obtain ⟨M,hM,hbound⟩ := env r hr
  unfold phi
  apply continuousOn_const.mul
  apply continuousOn_tsum (u := M)
  · intro i
    exact ((coeff_continuous i.1 i.2).norm.mul continuous_const).continuousOn
  · exact hM
  · intro i θ hθ
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg _ hr.1.le _)]
    exact hbound θ hθ i

theorem family_attains (env : UniformEnvelope) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ θ ∈ angles, phi r θ = familyMaximum r ∧ IsMaxOn (phi r) angles θ := by
  have hc := phi_angle_continuous env hr
  obtain ⟨θ,hθ,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,theta_zero_mem⟩ hc
  refine ⟨θ,hθ,IsGreatest.csSup_eq ?_ |>.symm,hmax⟩
  exact ⟨⟨θ,hθ,rfl⟩,by rintro _ ⟨t,ht,rfl⟩; exact hmax ht⟩

theorem family_strictMono (env : UniformEnvelope) :
    StrictMonoOn familyMaximum (Set.Ioo (0 : ℝ) 1) := by
  intro r hr s hs hrs
  obtain ⟨θ,hθ,heq,_⟩ := family_attains env hr
  obtain ⟨η,_,heq',hmax⟩ := family_attains env hs
  rw [← heq, ← heq']
  exact (phi_strict_in_radius θ hr.1.le hrs (phi_summable env hs hθ)).trans_le (hmax hθ)

theorem family_continuous (env : UniformEnvelope) {R : ℝ} (hR : R ∈ Set.Ioo (0 : ℝ) 1) :
    ContinuousOn familyMaximum (Set.Icc 0 R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let F (r : Set.Icc (0 : ℝ) R) (θ : angles) := phi r θ
  let e (p : Set.Icc (0:ℝ) R × angles) : ℝ × ℝ := (p.1.1,p.2.1)
  have hm : Continuous e := (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)
  have hF : Continuous (Function.uncurry F) :=
    (phi_joint_continuous env hR).comp_continuous (f := e) hm fun p => ⟨p.1.2,p.2.2⟩
  let _ : CompactSpace angles := isCompact_iff_compactSpace.mp isCompact_Icc
  have h := (isCompact_univ : IsCompact (Set.univ : Set angles)).continuous_sSup (f := F) hF
  change Continuous (fun r : Set.Icc (0 : ℝ) R => familyMaximum r.1)
  have eq : (fun r : Set.Icc (0 : ℝ) R => familyMaximum r.1) =
      (fun r => sSup (F r '' (Set.univ : Set angles))) := by
    funext r
    apply congrArg sSup
    ext y
    exact ⟨fun ⟨θ,hθ,heq⟩ => ⟨⟨θ,hθ⟩,Set.mem_univ _,heq⟩,
      fun ⟨θ,_,heq⟩ => ⟨θ.1,θ.2,heq⟩⟩
  rw [eq]
  exact h

def coreAngles : Set ℝ := Set.Icc (5/8 : ℝ) (3/4 : ℝ)

/-- The two strict sign tests on p. 11. -/
def EndpointTests : Prop := familyMaximum lo < 1 ∧ 1 < familyMaximum hi

/-- The p. 11 exterior comparison and strict concavity, needed only on the
certified radius bracket. -/
def AngleTests : Prop :=
  ∀ r ∈ Set.Ioo lo hi,
    StrictConcaveOn ℝ coreAngles (phi r) ∧
    ∀ θ ∈ angles, θ ∉ coreAngles → ∃ η ∈ angles, phi r θ < phi r η

/-- The all-Schur comparison assembled on pages 2–10. -/
def SchurComparison : Prop :=
  ∀ r ∈ Set.Ioo lo hi, familyMaximum r ≤ 1 → IsBohrAdmissible r

/-- The upper-cut implication by Cayley witnesses from pages 2 and 11. -/
def CayleyViolation : Prop :=
  ∀ r ∈ Set.Ioo (0 : ℝ) 1, 1 < familyMaximum r → Violated r

theorem endpoints_ordered : 0 < lo ∧ lo < hi ∧ hi < 1 := by
  norm_num [lo,hi,lowerNumerator]

theorem bracket_angle_unique (env : UniformEnvelope) (tests : AngleTests)
    {r : ℝ} (hr : r ∈ Set.Ioo lo hi) :
    ∃! θ : ℝ, θ ∈ angles ∧ phi r θ = familyMaximum r := by
  have hunit : r ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨endpoints_ordered.1.trans hr.1, hr.2.trans endpoints_ordered.2.2⟩
  obtain ⟨θ,hθ,heq,hm⟩ := family_attains env hunit
  obtain ⟨hconc, hout⟩ := tests r hr
  have hsub : coreAngles ⊆ angles := by
    intro x hx
    change (5/8 : ℝ) ≤ x ∧ x ≤ 3/4 at hx
    change 0 ≤ x ∧ x ≤ Real.pi / 2
    constructor <;> linarith [Real.two_le_pi, hx.1, hx.2]
  have hcore (x) (hx : x ∈ angles) (hmx : IsMaxOn (phi r) angles x) : x ∈ coreAngles := by
    by_contra h
    obtain ⟨η,hη,hlt⟩ := hout x hx h
    exact (hmx hη).not_gt hlt
  refine ⟨θ,⟨hθ,heq⟩,?_⟩
  rintro x ⟨hx,hxval⟩
  have hmx : IsMaxOn (phi r) angles x := fun y hy => (hm hy).trans (heq ▸ hxval.symm.le)
  exact hconc.eq_of_isMaxOn (fun _ hy => hmx (hsub hy)) (fun _ hy => hm (hsub hy))
    (hcore x hx hmx) (hcore θ hθ hm)

/-- Logical and analytic assembly, with each outstanding input explicit. -/
theorem main_of_inputs (env : UniformEnvelope) (tests : EndpointTests)
    (angle : AngleTests) (schur : SchurComparison) (cayley : CayleyViolation) :
    MainStatement := by
  obtain ⟨hlo,hlt,hhi⟩ := endpoints_ordered
  have hcont := (family_continuous env ⟨hlo.trans hlt,hhi⟩).mono
    (Set.Icc_subset_Icc_left hlo.le)
  obtain ⟨ρ,hρ,heq⟩ := intermediate_value_Ioo hlt.le hcont tests
  have hunit : ρ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hlo.trans hρ.1,hρ.2.trans hhi⟩
  have hmono := family_strictMono env
  have hadm := schur ρ hρ heq.le
  have hcut : ∀ r ∈ Set.Ioo ρ 1, Violated r := by
    intro r hr
    have hr' : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hunit.1.trans hr.1,hr.2⟩
    apply cayley r hr'
    rw [← heq]
    exact hmono hunit hr' hr.1
  have hid := radius_eq_of_cut hunit hadm hcut
  unfold MainStatement
  rw [hid]
  exact ⟨hρ.1,hρ.2,hunit,heq,fun r hr he => hmono.injOn hr hunit (he.trans heq.symm),
    bracket_angle_unique env angle hρ⟩

end
end BidiscBohr.Original
