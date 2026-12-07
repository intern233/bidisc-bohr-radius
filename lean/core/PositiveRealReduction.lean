import C59a

/-! Positive-real reduction of the bidisc Bohr admissibility problem.
All function, domain, coefficient and radius definitions are those of C59a.
Rectangular partial sums suffice throughout. -/
noncomputable section
open scoped ComplexConjugate
namespace Optim.BohrRadius
namespace PositiveReal

def Normalized (H : ℂ × ℂ → ℂ) : Prop :=
  AnalyticOn ℂ H unitBidisc ∧ H (0,0) = 1 ∧ ∀ p ∈ unitBidisc, 0 ≤ (H p).re

def withoutConstant (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  if j = 0 ∧ k = 0 then 0 else a j k

def HasPositiveRealBound (r : ℝ) : Prop :=
  ∀ (H : ℂ × ℂ → ℂ) (b : ℕ → ℕ → ℂ), Normalized H → HasBidiscCoefficients H b →
    ∀ N : ℕ, finiteMajorant (withoutConstant b) r N ≤ 1

theorem coefficient_zero {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients f a) : a 0 0 = f (0,0) := by
  obtain ⟨ρ,hρ,_,hs⟩ := ha
  have h := hs 0 0 (by simpa using hρ) (by simpa using hρ)
  apply HasSum.unique _ h
  refine (hasSum_ite_eq (0,0) (a 0 0)).congr_fun ?_
  rintro ⟨j,k⟩
  cases j <;> cases k <;> simp

def affineCoeff (A B : ℂ) (a : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (if j = 0 ∧ k = 0 then A else 0) + B*a j k

theorem affine_coefficients {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (ha : HasBidiscCoefficients f a) (A B : ℂ) :
    HasBidiscCoefficients (fun p => A + B*f p) (affineCoeff A B a) := by
  obtain ⟨ρ,hρ,hρ',hs⟩ := ha
  refine ⟨ρ,hρ,hρ',fun z w hz hw => ?_⟩
  refine ((hasSum_ite_eq (0,0) A).add ((hs z w hz hw).mul_left B)).congr_fun ?_
  rintro ⟨j,k⟩
  cases j <;> cases k <;> simp [affineCoeff] <;> ring

theorem nonconstant_affine (A B : ℂ) (a : ℕ → ℕ → ℂ) (r : ℝ) (N : ℕ) :
    finiteMajorant (withoutConstant (affineCoeff A B a)) r N =
    ‖B‖ * finiteMajorant (withoutConstant a) r N := by
  unfold finiteMajorant
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = 0 ∧ k = 0
  · simp [withoutConstant,h]
  · simp [withoutConstant,affineCoeff,h,mul_assoc]

theorem split_constant (a : ℕ → ℕ → ℂ) (r : ℝ) (N : ℕ) :
    finiteMajorant a r N = ‖a 0 0‖ + finiteMajorant (withoutConstant a) r N := by
  have h : ∀ j k, ‖a j k‖ * r^(j+k) =
      (if j=0 then (if k=0 then ‖a 0 0‖ else 0) else 0) +
        ‖withoutConstant a j k‖ * r^(j+k) := by
    intro j k
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj,hk,withoutConstant]
  unfold finiteMajorant
  simp_rw [h,Finset.sum_add_distrib]
  simp [Finset.sum_ite_eq']

private theorem exists_phase (c : ℂ) : ∃ u : ℂ, ‖u‖=1 ∧ u*c=(‖c‖:ℂ) := by
  by_cases hc : c=0
  · exact ⟨1, by simp, by simp [hc]⟩
  have hcn : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  refine ⟨conj c / (‖c‖:ℂ), ?_, ?_⟩
  · simp [Complex.norm_real,hcn]
  · rw [div_mul_eq_mul_div,mul_comm (conj c),Complex.mul_conj,← Complex.norm_mul_self_eq_normSq]
    push_cast
    field_simp

/-- A uniform bound for normalized positive-real functions proves Schur admissibility. -/
theorem admissible_of_positiveReal {r : ℝ} (hb : HasPositiveRealBound r) :
    IsBohrAdmissible r := by
  intro f a hf ha N
  have hz : ((0,0) : ℂ × ℂ) ∈ unitBidisc := by simp [unitBidisc]
  have h₀ := coefficient_zero ha
  obtain ⟨u,hu,huc⟩ := exists_phase (f (0,0))
  let c := ‖f (0,0)‖
  have hc : c ≤ 1 := hf.2 _ hz
  by_contra! hg
  let s := (1+finiteMajorant a r N)/2
  have hs : 1 < s := by dsimp [s]; linarith
  have hd : 0 < s-c := by linarith
  let A : ℂ := s / ((s-c : ℝ) : ℂ)
  let B : ℂ := -u / ((s-c : ℝ) : ℂ)
  let H (p : ℂ × ℂ) := A+B*f p
  have eqH (p : ℂ × ℂ) : H p = ((s:ℂ)-u*f p) / ((s-c : ℝ) : ℂ) := by
    dsimp [H,A,B]; ring
  have hn : Normalized H := by
    refine ⟨analyticOn_const.add (analyticOn_const.mul hf.1), ?_, fun p hp => ?_⟩
    · rw [eqH,huc]
      have neq : ((s-c:ℝ):ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      change ((s:ℂ)-(c:ℂ))/((s-c:ℝ):ℂ)=1
      rw [← Complex.ofReal_sub,div_self neq]
    · rw [eqH,Complex.div_ofReal_re,Complex.sub_re,Complex.ofReal_re]
      apply div_nonneg _ hd.le
      have hnorm := Complex.re_le_norm (u*f p)
      rw [norm_mul,hu,one_mul] at hnorm
      linarith [hf.2 p hp]
  have h := hb H (affineCoeff A B a) hn (affine_coefficients ha A B) N
  rw [nonconstant_affine] at h
  have hB : ‖B‖ = 1/(s-c) := by
    change ‖-u/((s-c:ℝ):ℂ)‖=1/(s-c)
    rw [norm_div,norm_neg,hu,Complex.norm_real,Real.norm_of_nonneg hd.le]
  rw [hB,one_div,← div_eq_inv_mul] at h
  have h' := (div_le_one hd).mp h
  have hsplit := split_constant a r N
  change _ ≤ s-c at h'
  rw [h₀] at hsplit
  change finiteMajorant a r N = c + _ at hsplit
  dsimp only [s] at h'
  linarith

private theorem small_schur {t ε : ℝ} {v : ℂ} (ht : 0 < t)
    (hε : ε ≤ v.re) (hn : t*‖v‖^2 ≤ ε) (hε0 : 0 < ε) :
    ‖1 - (t:ℂ)*v‖ ≤ 1 := by
  have eqn : ‖1-(t:ℂ)*v‖^2 = 1 + t^2 * ‖v‖^2 - 2*t*v.re := by
    rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_ofReal,
      ← Complex.sq_norm]
    simp [Complex.mul_re, Complex.sq_norm]
    ring
  have h1 := mul_le_mul_of_nonneg_left hn ht.le
  have h2 := mul_le_mul_of_nonneg_left hε ht.le
  nlinarith [mul_pos ht hε0]

private theorem bounded_bound {r : ℝ} (hr : IsBohrAdmissible r)
    {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ} (hH : Normalized H)
    (hb : HasBidiscCoefficients H b) {K : ℝ} (hK : ∀ p ∈ unitBidisc, ‖H p‖ ≤ K)
    (N : ℕ) : finiteMajorant (withoutConstant b) r N ≤ 1 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  have h00 : b 0 0 = 1 := (coefficient_zero hb).trans hH.2.1
  have hK' := hK (0,0) (by simp [unitBidisc])
  rw [hH.2.1,norm_one] at hK'
  let L := (K+ε)^2+1
  have hL : 0 < L := by dsimp [L]; positivity
  have hε1 : 0 < 1+ε := by linarith
  let t := min (1/(1+ε)) (ε/L)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t*(1+ε) ≤ 1 := (le_div_iff₀ hε1).mp (min_le_left _ _)
  have ht2 : t*L ≤ ε := (le_div_iff₀ hL).mp (min_le_right _ _)
  let A : ℂ := ((1-t*ε : ℝ):ℂ)
  let B : ℂ := -(t:ℂ)
  let f (p : ℂ × ℂ) := A+B*H p
  have hf : IsSchur f := by
    refine ⟨analyticOn_const.add (analyticOn_const.mul hH.1), fun p hp => ?_⟩
    have equality : f p = 1-(t:ℂ)*(H p+(ε:ℂ)) := by dsimp [f,A,B]; push_cast; ring
    rw [equality]
    apply small_schur ht _ _ hε
    · simp [Complex.add_re,hH.2.2 p hp]
    · have hnorm : ‖H p+(ε:ℂ)‖ ≤ K+ε := by
        calc ‖H p+(ε:ℂ)‖ ≤ ‖H p‖+‖(ε:ℂ)‖ := norm_add_le _ _
          _ ≤ K+ε := by rw [Complex.norm_real,Real.norm_of_nonneg hε.le]; linarith [hK p hp]
      have hsq : ‖H p+(ε:ℂ)‖^2 ≤ L := by
        dsimp [L]; nlinarith [norm_nonneg (H p+(ε:ℂ))]
      exact (mul_le_mul_of_nonneg_left hsq ht.le).trans ht2
  have h := hr f (affineCoeff A B b) hf (affine_coefficients hb A B) N
  rw [split_constant,nonconstant_affine] at h
  have con : affineCoeff A B b 0 0 = ((1-t*(1+ε):ℝ):ℂ) := by
    simp [affineCoeff,A,B,h00]; ring
  have mag : ‖B‖=t := by
    rw [show B=-(t:ℂ) from rfl,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  rw [con,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht1),mag] at h
  by_contra! hgt
  have := mul_lt_mul_of_pos_left hgt ht
  linarith


def dilate (ρ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ := ((ρ:ℂ)*p.1,(ρ:ℂ)*p.2)

def dilateCoeff (ρ : ℝ) (b : ℕ → ℕ → ℂ) (j k : ℕ) : ℂ :=
  (ρ:ℂ)^(j+k) * b j k

private theorem scale_norm {ρ : ℝ} (hρ : 0 ≤ ρ) (z : ℂ) : ‖(ρ:ℂ)*z‖ = ρ*‖z‖ := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hρ]

theorem dilate_coefficients {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ}
    (hb : HasBidiscCoefficients H b) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    HasBidiscCoefficients (H ∘ dilate ρ) (dilateCoeff ρ b) := by
  obtain ⟨q,hq,hq',hs⟩ := hb
  refine ⟨q,hq,hq',fun z w hz hw => ?_⟩
  have contract (v : ℂ) : ‖(ρ:ℂ)*v‖ ≤ ‖v‖ := by
    rw [scale_norm hρ.le]
    exact mul_le_of_le_one_left (norm_nonneg _) hρ'.le
  have h := hs ((ρ:ℂ)*z) ((ρ:ℂ)*w) ((contract z).trans_lt hz) ((contract w).trans_lt hw)
  refine h.congr_fun ?_
  rintro ⟨j,k⟩
  simp only [dilateCoeff,pow_add,mul_pow]
  ring

private theorem diluted_majorant {ρ : ℝ} (hρ : 0 ≤ ρ) (b : ℕ → ℕ → ℂ) (r : ℝ) (N : ℕ) :
    finiteMajorant (withoutConstant (dilateCoeff ρ b)) r N =
    finiteMajorant (withoutConstant b) (r*ρ) N := by
  unfold finiteMajorant
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j = 0 ∧ k = 0
  · simp [withoutConstant,h]
  · simp only [withoutConstant,h,if_false,dilateCoeff,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_of_nonneg hρ,mul_pow]
    ring

/-- Dilation puts the image in a compact subset of the unit bidisc. -/
theorem dilate_bounded_analytic {H : ℂ × ℂ → ℂ} (hH : AnalyticOn ℂ H unitBidisc)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    AnalyticOn ℂ (H ∘ dilate ρ) unitBidisc ∧
      ∃ K : ℝ, ∀ p ∈ unitBidisc, ‖(H ∘ dilate ρ) p‖ ≤ K := by
  let C := Metric.closedBall (0:ℂ) ρ ×ˢ Metric.closedBall (0:ℂ) ρ
  have hC : C ⊆ unitBidisc := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    rw [Metric.mem_closedBall,dist_zero_right] at hz hw
    exact ⟨hz.trans_lt hρ',hw.trans_lt hρ'⟩
  have mapsC : Set.MapsTo (dilate ρ) unitBidisc C := by
    rintro ⟨z,w⟩ ⟨hz,hw⟩
    have bound (v : ℂ) (hv : ‖v‖<1) : (ρ:ℂ)*v ∈ Metric.closedBall 0 ρ := by
      rw [Metric.mem_closedBall,dist_zero_right,scale_norm hρ.le]
      exact mul_le_of_le_one_right hρ.le hv.le
    exact ⟨bound z hz,bound w hw⟩
  have maps : Set.MapsTo (dilate ρ) unitBidisc unitBidisc := fun _ hp => hC (mapsC hp)
  constructor
  · exact hH.comp ((analyticOn_const.mul analyticOn_fst).prod (analyticOn_const.mul analyticOn_snd)) maps
  · have comp : IsCompact C := (isCompact_closedBall (0:ℂ) ρ).prod (isCompact_closedBall (0:ℂ) ρ)
    obtain ⟨K,hK⟩ := comp.bddAbove_image (hH.continuousOn.mono hC).norm
    exact ⟨K,fun p hp => hK ⟨dilate ρ p,mapsC hp,rfl⟩⟩

private theorem dilate_bound {H : ℂ × ℂ → ℂ} (hH : Normalized H)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) :
    Normalized (H ∘ dilate ρ) ∧
      ∃ K : ℝ, ∀ p ∈ unitBidisc, ‖(H ∘ dilate ρ) p‖ ≤ K := by
  obtain ⟨hA,K,hK⟩ := dilate_bounded_analytic hH.1 hρ hρ'
  refine ⟨⟨hA,?_,?_⟩,K,hK⟩
  · simpa [Function.comp_def,dilate] using hH.2.1
  · intro p hp
    have bound (v : ℂ) (hv : ‖v‖<1) : ‖(ρ:ℂ)*v‖ < 1 := by
      rw [scale_norm hρ.le]
      exact (mul_le_of_le_one_right hρ.le hv.le).trans_lt hρ'
    exact hH.2.2 _ ⟨bound p.1 hp.1,bound p.2 hp.2⟩

/-- The converse follows by applying the Schur bound to bounded dilates of H,
    followed by a finite-sum limit as the dilation factor increases to one. -/
theorem positiveReal_of_admissible {r : ℝ} (hr : IsBohrAdmissible r) :
    HasPositiveRealBound r := by
  intro H b hH hb N
  have aux (ρ : ℝ) (hρ : 0 < ρ) (hρ' : ρ < 1) :
      finiteMajorant (withoutConstant b) (r*ρ) N ≤ 1 := by
    obtain ⟨hNorm,K,hK⟩ := dilate_bound hH hρ hρ'
    have h := bounded_bound hr hNorm (dilate_coefficients hb hρ hρ') hK N
    rwa [diluted_majorant hρ.le] at h
  have cont : Continuous (fun ρ : ℝ => finiteMajorant (withoutConstant b) (r*ρ) N) :=
    (continuous_finiteMajorant (withoutConstant b) N).comp (continuous_const.mul continuous_id)
  have lim : Filter.Tendsto (fun ρ : ℝ => finiteMajorant (withoutConstant b) (r*ρ) N)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (finiteMajorant (withoutConstant b) r N)) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Iio (1:ℝ))
      (cont.continuousAt (x := (1:ℝ))).tendsto)
  apply le_of_tendsto lim
  exact Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
    (fun ρ hρ => aux ρ hρ.1 hρ.2)

theorem admissible_iff_positiveReal (r : ℝ) : IsBohrAdmissible r ↔ HasPositiveRealBound r :=
  ⟨positiveReal_of_admissible,admissible_of_positiveReal⟩

/-- A finite witness in the positive-real class produces a strict upper bound
    for the original radius; strictness uses continuity in the radius. -/
theorem bohrRadius_lt_of_positiveReal_witness {r : ℝ} (hr : 0 < r)
    {H : ℂ × ℂ → ℂ} {b : ℕ → ℕ → ℂ} (hH : Normalized H)
    (hb : HasBidiscCoefficients H b) {N : ℕ}
    (hgt : 1 < finiteMajorant (withoutConstant b) r N) : bohrRadius < r := by
  have hn : ¬ IsBohrAdmissible r :=
    fun h => (not_le_of_gt hgt) (positiveReal_of_admissible h H b hH hb N)
  unfold IsBohrAdmissible at hn
  push Not at hn
  obtain ⟨f,a,hs,hc,n,hg⟩ := hn
  exact bohrRadius_lt_of_finiteMajorant_gt_one f a r n hr hs hc hg

private def firstCoordCoeff (j k : ℕ) : ℂ := if (j,k) = (1,0) then 1 else 0

private theorem admissible_le_one {r : ℝ} (hr : IsBohrAdmissible r) : r ≤ 1 := by
  have hf : IsSchur (fun p : ℂ × ℂ => p.1) := ⟨analyticOn_fst,fun _ hp => hp.1.le⟩
  have hc : HasBidiscCoefficients (fun p : ℂ × ℂ => p.1) firstCoordCoeff := by
    refine ⟨1,zero_lt_one,le_rfl,fun z w _ _ => ?_⟩
    refine (hasSum_ite_eq (1,0) z).congr_fun ?_
    rintro ⟨j,k⟩
    by_cases h : (j,k)=(1,0)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      simp [firstCoordCoeff]
    · simp [firstCoordCoeff,h]
  have h := hr _ _ hf hc 1
  simpa [finiteMajorant,firstCoordCoeff,Finset.sum_range_succ] using h

/-- A positive radius where the full positive-real majorant condition holds is
    a genuine lower bound for the supremum defining the bidisc Bohr radius. -/
theorem le_bohrRadius_of_positiveReal {r : ℝ} (hr : 0 < r) (h : HasPositiveRealBound r) :
    r ≤ bohrRadius := by
  unfold bohrRadius
  apply le_csSup (s := insert 0 {x : ℝ | 0 < x ∧ IsBohrAdmissible x})
  · refine ⟨1,?_⟩
    intro x hx
    rcases hx with rfl | ⟨_,hx⟩
    · norm_num
    · exact admissible_le_one hx
  · exact Set.mem_insert_of_mem _ ⟨hr,admissible_of_positiveReal h⟩

#print axioms admissible_iff_positiveReal
#print axioms bohrRadius_lt_of_positiveReal_witness
#print axioms le_bohrRadius_of_positiveReal
end PositiveReal
end Optim.BohrRadius
