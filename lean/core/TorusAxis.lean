import SectorRecurrence
open Finset BidiscBohr.Bernstein
open Bohr135.Sector
namespace BidiscBohr.TorusCertificate

structure Axis where
  re : ℕ → Pol
  im : ℕ → Pol

def recurrenceAxis (a b : ℕ) (P : Axis) (k : ℕ) : Prop :=
  ∀ h : Fin 27,
    conv 2 24 (D a b) (P.re (k+1)) h =
      conv 2 24 (C a b) (P.re k) h - conv 2 24 (S a b) (P.im k) h ∧
    conv 2 24 (D a b) (P.im (k+1)) h =
      conv 2 24 (C a b) (P.im k) h + conv 2 24 (S a b) (P.re k) h

instance (a b : ℕ) (P : Axis) (k : ℕ) : Decidable (recurrenceAxis a b P k) :=
  inferInstanceAs (Decidable (∀ h : Fin 27, _ ∧ _))

structure AxisVerified (a b : ℕ) (P : Axis) : Prop where
  pos : ∀ h : Fin 25, 0<P.re 0 h
  im0 : ∀ h : Fin 25, P.im 0 h=0
  step : ∀ k : Fin 12, recurrenceAxis a b P k

noncomputable def axisEval (P : Axis) (k : ℕ) (u v : ℝ) : ℂ :=
  ⟨evalInt 24 (P.re k) u v,evalInt 24 (P.im k) u v⟩

noncomputable def orbit (a b : ℕ) (u v : ℝ) : ℂ :=
  (⟨evalInt 2 (C a b) u v,evalInt 2 (S a b) u v⟩:ℂ) / (evalInt 2 (D a b) u v:ℂ)

private theorem congr_eval {n : ℕ} (p r : Pol) (u v : ℝ) (he : ∀ i : Fin (n+1),p i = r i) :
    evalInt n p u v = evalInt n r u v := by
  unfold evalInt evalH
  apply Finset.sum_congr rfl
  intro i hi
  have h : p i = r i := he ⟨i,mem_range.mp hi⟩
  dsimp only
  rw [h]

private theorem product_eval (p r : Pol) (u v : ℝ) :
    evalInt 26 (conv 2 24 p r) u v = evalInt 2 p u v * evalInt 24 r u v :=
  evalH_int_conv 2 24 p r u v

theorem orbit_step {a b k : ℕ} {P : Axis} (h : recurrenceAxis a b P k) {u v : ℝ}
    (huv : u+v=1) : axisEval P (k+1) u v = orbit a b u v * axisEval P k u v := by
  let D' := D a b
  let C' := C a b
  let S' := S a b
  have h1 := congr_eval (n:=26) (conv 2 24 D' (P.re (k+1)))
    (fun l => conv 2 24 C' (P.re k) l - conv 2 24 S' (P.im k) l) u v (fun i => (h i).1)
  have h2 := congr_eval (n:=26) (conv 2 24 D' (P.im (k+1)))
    (fun l => conv 2 24 C' (P.im k) l + conv 2 24 S' (P.re k) l) u v (fun i => (h i).2)
  have add' (f g : Pol) : evalInt 26 (fun l => f l + g l) u v = evalInt 26 f u v + evalInt 26 g u v :=
    evalH_int_add 26 f g u v
  have sub' (f g : Pol) : evalInt 26 (fun l => f l - g l) u v = evalInt 26 f u v - evalInt 26 g u v :=
    evalH_int_sub 26 f g u v
  rw [sub',product_eval,product_eval,product_eval] at h1
  rw [add',product_eval,product_eval,product_eval] at h2
  unfold orbit
  rw [div_mul_eq_mul_div]
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (eval_den_pos a b huv).ne')).2
  apply Complex.ext
  · simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,axisEval]
    simpa only [D',C',S',mul_comm (evalInt 2 (D a b) u v)] using h1
  · simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,zero_add,axisEval]
    simpa only [D',C',S',mul_comm (evalInt 2 (D a b) u v)] using h2

theorem axis_powers {a b : ℕ} {P : Axis} (hp : AxisVerified a b P) {u v : ℝ} (huv : u+v=1)
    (k : ℕ) (hk : k≤12) : axisEval P k u v = axisEval P 0 u v * orbit a b u v^k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [orbit_step (hp.step ⟨n,by omega⟩) huv,ih (by omega),pow_succ]; ring

theorem positive_axis_scale {a b : ℕ} {P : Axis} (hp : AxisVerified a b P) {u v : ℝ}
    (hu : 0≤u) (hv : 0≤v) (huv : u+v=1) :
    0 < (axisEval P 0 u v).re ∧ (axisEval P 0 u v).im = 0 := by
  have hd {i : ℕ} (hi : i<25) : 0 < (P.re 0 i:ℝ) := by exact_mod_cast hp.pos ⟨i,hi⟩
  constructor
  · change 0 < ∑ i ∈ range 25, (P.re 0 i:ℝ)*u^(24-i)*v^i
    apply Finset.sum_pos' (fun i hi => by
      have := hd (mem_range.mp hi)
      positivity)
    by_cases h : 0<u
    · exact ⟨0,by decide,by simp; exact mul_pos (hd (i:=0) (by decide)) (pow_pos h _)⟩
    · have he : v=1 := by linarith
      exact ⟨24,by decide,by simp [he]; exact hp.pos ⟨24,by decide⟩⟩
  · change (∑ i ∈ range 25, (P.im 0 i:ℝ)*u^(24-i)*v^i) = 0
    apply Finset.sum_eq_zero
    intro i hi
    have he : P.im 0 i=0 := hp.im0 ⟨i,mem_range.mp hi⟩
    simp [he]
#print axioms axis_powers
end BidiscBohr.TorusCertificate
