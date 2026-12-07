import C59PairBridge
noncomputable section
namespace Bohr135.Polar
open BidiscBohr ComplexConjugate

def tau (a b : ℂ) : ℝ := ‖a‖^2-‖b‖^2
def cross (a b : ℂ) : ℂ := 2*conj a*b
def u (c s : ℝ) (a b : ℂ) := c*tau a b+s*(cross a b).re
def q (c s : ℝ) (a b : ℂ) := -s*tau a b+c*(cross a b).re
def numZ (c s : ℝ) (a b : ℂ) : ℂ := (c:ℂ)*(‖a‖^2:ℝ)+(s:ℂ)*a*conj b
def numW (c s : ℝ) (a b : ℂ) : ℂ := (c:ℂ)*(‖b‖^2:ℝ)-(s:ℂ)*conj a*b

theorem bloch_identity (c s : ℝ) (hcs : c^2+s^2=1) (a b : ℂ)
    (hn : ‖a‖^2+‖b‖^2=1) :
    (u c s a b)^2+(q c s a b)^2+(cross a b).im^2=1 := by
  have hC := Complex.sq_norm (cross a b)
  rw [show ‖cross a b‖=2*‖a‖*‖b‖ by simp [cross,norm_mul],Complex.normSq_apply] at hC
  have ha : (c^2+s^2)*((tau a b)^2+(cross a b).re^2)
      =(tau a b)^2+(cross a b).re^2 := by rw [hcs,one_mul]
  dsimp only [u,q]
  dsimp only [tau] at *
  linear_combination ha - hC + (‖a‖^2+‖b‖^2+1)*hn

theorem numerator_coordinates (c s : ℝ) (a b : ℂ) (hn : ‖a‖^2+‖b‖^2=1) :
    (numZ c s a b).re=(c+u c s a b)/2 ∧ (numW c s a b).re=(c-u c s a b)/2 ∧
    (numZ c s a b).im= -s*(cross a b).im/2 ∧ (numW c s a b).im= -s*(cross a b).im/2 := by
  unfold numZ numW u tau cross
  simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,show (2:ℂ).re=2 by norm_num,show (2:ℂ).im=0 by norm_num]
  constructor
  · linear_combination c/2*hn
  constructor
  · linear_combination c/2*hn
  constructor <;> ring

def observedCoeff (c s : ℝ) (a b : ℂ) (j k : ℕ) : ℂ :=
  numZ c s a b * firstShift c j k + numW c s a b * firstShift c k j - doubleShift c j k

theorem observed_coeff_norm (c s : ℝ) (hcs : c^2+s^2=1) (a b : ℂ)
    (hn : ‖a‖^2+‖b‖^2=1) (j k : ℕ) :
    ‖observedCoeff c s a b j k‖=‖polarModelCoeff c s (u c s a b) (q c s a b) j k‖ := by
  have hs := bloch_identity c s hcs a b hn
  have hr : Real.sqrt (1-(u c s a b)^2-(q c s a b)^2)=|(cross a b).im| := by
    rw [show 1-(u c s a b)^2-(q c s a b)^2=(cross a b).im^2 by linarith,Real.sqrt_sq_eq_abs]
  obtain ⟨ha,hb,hc,hd⟩ := numerator_coordinates c s a b hn
  rw [polarModelCoeff_explicit,hr]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm,Complex.normSq_apply,observedCoeff,Complex.add_re,Complex.sub_re,
    Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,ha,hb,hc,hd,zero_mul,mul_zero,sub_zero,add_zero,zero_add]
  rcases abs_cases (cross a b).im with h|h <;> rw [h.1] <;> ring

#print axioms observed_coeff_norm
end Bohr135.Polar
