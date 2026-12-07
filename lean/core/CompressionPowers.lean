import C59a
import Mathlib.Tactic.NoncommRing

/-! The active-space versus full-space power estimate used in the bootstrap.
It holds in any normed (possibly noncommutative) unital ring, including bounded
operators on an arbitrary Hilbert space. -/

namespace Bohr135.Bootstrap
variable {A : Type*} [NormedRing A]

private theorem three_contractions {P L Q : A} (hp : ‖P‖≤1) (hl : ‖L‖≤1) (hq : ‖Q‖≤1) :
    ‖P*L*Q‖ ≤ 1 := by
  calc
    ‖P*L*Q‖ ≤ ‖P*L‖*‖Q‖ := norm_mul_le _ _
    _ ≤ (‖P‖*‖L‖)*‖Q‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ (1*1:ℝ)*1 := by gcongr
    _ = _ := by norm_num

private theorem block_power_step (X P Q L : A) (hp : P*P=P) (hq : Q*Q=Q) (hs : P+Q=1) (n : ℕ) :
    X*L^(n+1)*P = (X*L*P)*(P*L^n*P)+(X*L*Q)*(Q*L^n*P) := by
  calc
    X*L^(n+1)*P = X*L*(P*P+Q*Q)*L^n*P := by
      rw [hp,hq,hs,pow_succ']; simp [mul_assoc]
    _ = _ := by noncomm_ring

variable [NormOneClass A]

theorem exterior_power_bound (P Q L : A) (hp : P*P=P) (hq : Q*Q=Q) (hs : P+Q=1)
    (hz : Q*P=0) (hnP : ‖P‖≤1) (hnQ : ‖Q‖≤1) (hnL : ‖L‖≤1)
    (a : ℝ) (ha : ‖Q*L*P‖ ≤ a) (n : ℕ) : ‖Q*L^n*P‖ ≤ (n:ℝ)*a := by
  have hqL := three_contractions hnQ hnL hnQ
  have low (d : ℕ) : ‖P*L^d*P‖ ≤ 1 := by
    apply three_contractions hnP _ hnP
    exact (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hnL)
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [block_power_step Q P Q L hp hq hs n]
    calc
      _ ≤ ‖(Q*L*P)*(P*L^n*P)‖+‖(Q*L*Q)*(Q*L^n*P)‖ := norm_add_le _ _
      _ ≤ ‖Q*L*P‖*‖P*L^n*P‖+‖Q*L*Q‖*‖Q*L^n*P‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ a*1+1*((n:ℝ)*a) := by
        exact add_le_add (mul_le_mul ha (low _) (norm_nonneg _) ((norm_nonneg _).trans ha))
          (mul_le_mul hqL ih (norm_nonneg _) (by norm_num))
      _ = _ := by push_cast; ring

theorem compression_power_bound (P Q L : A) (hp : P*P=P) (hq : Q*Q=Q) (hs : P+Q=1)
    (hz : Q*P=0) (hnP : ‖P‖≤1) (hnQ : ‖Q‖≤1) (hnL : ‖L‖≤1)
    (a b : ℝ) (ha : ‖Q*L*P‖≤a) (hb : ‖P*L*Q‖≤b) (n : ℕ) :
    ‖P*L^n*P-(P*L*P)^n*P‖ ≤ ((n:ℝ)*((n:ℝ)-1)/2)*(a*b) := by
  have hl := three_contractions hnP hnL hnP
  induction n with
  | zero => simp [hp]
  | succ n ih =>
    have he := exterior_power_bound P Q L hp hq hs hz hnP hnQ hnL a ha n
    have hdiff : P*L^(n+1)*P-(P*L*P)^(n+1)*P =
        (P*L*P)*(P*L^n*P-(P*L*P)^n*P)+(P*L*Q)*(Q*L^n*P) := by
      rw [block_power_step P P Q L hp hq hs n,pow_succ']
      noncomm_ring
    rw [hdiff]
    calc
      _ ≤ ‖(P*L*P)*(P*L^n*P-(P*L*P)^n*P)‖+‖(P*L*Q)*(Q*L^n*P)‖ := norm_add_le _ _
      _ ≤ ‖P*L*P‖*‖P*L^n*P-(P*L*P)^n*P‖+‖P*L*Q‖*‖Q*L^n*P‖ :=
        add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1*(((n:ℝ)*((n:ℝ)-1)/2)*(a*b))+b*((n:ℝ)*a) :=
        add_le_add (mul_le_mul hl ih (norm_nonneg _) (by norm_num))
          (mul_le_mul hb he (norm_nonneg _) ((norm_nonneg _).trans hb))
      _ = _ := by push_cast; ring

/-- Lipschitz dependence of a contraction power in any normed unital ring. -/
theorem contraction_pow_sub (X Y : A) (hX : ‖X‖≤1) (hY : ‖Y‖≤1)
    {t : ℝ} (hxy : ‖X-Y‖≤t) (n : ℕ) : ‖X^n-Y^n‖≤(n:ℝ)*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : ‖Y^n‖≤1 := (norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) hY)
    have hh : X^(n+1)-Y^(n+1) = X*(X^n-Y^n)+(X-Y)*Y^n := by
      rw [pow_succ' X,pow_succ' Y]
      noncomm_ring
    rw [hh]
    calc
      _ ≤ ‖X*(X^n-Y^n)‖+‖(X-Y)*Y^n‖ := norm_add_le _ _
      _ ≤ ‖X‖*‖X^n-Y^n‖+‖X-Y‖*‖Y^n‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ 1*((n:ℝ)*t)+t*1 := add_le_add
        (mul_le_mul hX ih (norm_nonneg _) (by norm_num))
        (mul_le_mul hxy hpow (norm_nonneg _) ((norm_nonneg _).trans hxy))
      _ = _ := by push_cast; ring

/-- The active/complement excursion and polar replacement combine with the
sharp degree factor used in the Bohr homogeneous-layer bootstrap. -/
theorem compare_model_power (P Q L U : A) (hp : P*P=P) (hq : Q*Q=Q) (hs : P+Q=1)
    (hz : Q*P=0) (hnP : ‖P‖≤1) (hnQ : ‖Q‖≤1) (hnL : ‖L‖≤1) (hnU : ‖U‖≤1)
    {t : ℝ} (ht : 0≤t) (hleak : ‖Q*L*P‖ ≤ Real.sqrt (2*t))
    (hreturn : ‖P*L*Q‖ ≤ Real.sqrt (2*t)) (hmodel : ‖P*L*P-U‖ ≤ t) (n : ℕ) :
    ‖P*L^n*P-U^n*P‖ ≤ (n:ℝ)^2*t := by
  have hA := compression_power_bound P Q L hp hq hs hz hnP hnQ hnL
    (Real.sqrt (2*t)) (Real.sqrt (2*t)) hleak hreturn n
  rw [← sq, Real.sq_sqrt (by positivity)] at hA
  have hB := contraction_pow_sub (P*L*P) U (three_contractions hnP hnL hnP) hnU hmodel n
  have hC : ‖(P*L*P)^n*P - U^n*P‖ ≤ (n:ℝ)*t := by
    rw [← sub_mul]
    calc
      _ ≤ ‖(P*L*P)^n-U^n‖*‖P‖ := norm_mul_le _ _
      _ ≤ ((n:ℝ)*t)*1 := mul_le_mul hB hnP (norm_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hD := dist_triangle (P*L^n*P) ((P*L*P)^n*P) (U^n*P)
  simp only [dist_eq_norm] at hD
  linarith only [hA,hC,hD]

#print axioms compression_power_bound
#print axioms compare_model_power
end Bohr135.Bootstrap
