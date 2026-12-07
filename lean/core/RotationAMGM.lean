import ODEBounds
import Mathlib.Analysis.SpecialFunctions.Exp
namespace BidiscBohr

/-- Ordinary AM--GM with integral repetitions, obtained from 1+x ≤ exp(x). -/
private theorem amgm_three (i j : ℕ) (a b c : ℝ) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c)
    (hs : (i:ℝ)*a+j*b+c=i+j+1) : a^i*b^j*c ≤ 1 := by
  have xa : a≤Real.exp (a-1) := by linarith only [Real.add_one_le_exp (a-1)]
  have xb : b≤Real.exp (b-1) := by linarith only [Real.add_one_le_exp (b-1)]
  have xc : c≤Real.exp (c-1) := by linarith only [Real.add_one_le_exp (c-1)]
  calc
    _ ≤ (Real.exp (a-1))^i*(Real.exp (b-1))^j*Real.exp (c-1) := by gcongr
    _ = Real.exp ((i:ℝ)*(a-1)+(j:ℝ)*(b-1)+(c-1)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul]
    _ = 1 := by rw [show (i:ℝ)*(a-1)+(j:ℝ)*(b-1)+(c-1)=0 by linarith,Real.exp_zero]

theorem rotation_product_bound (j k : ℕ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : (j:ℝ)*a+k*b=j+k) : a^j*b^k≤1 := by
  simpa using amgm_three j k a b 1 ha hb (by norm_num) (by linarith)

theorem rotation_gradient_bound (j k : ℕ) (a b : ℝ) (ha : 0≤a) (hb : 0≤b)
    (hs : ((j:ℝ)+1)*a+((k:ℝ)+1)*b=(j:ℝ)+k+2) :
    ((j:ℝ)+1)*a^j*b^(k+1)+((k:ℝ)+1)*a^(j+1)*b^k ≤ (j:ℝ)+k+2 := by
  let n := (j:ℝ)+k+2
  let q := (((j:ℝ)+1)*b+((k:ℝ)+1)*a)/n
  have hn : 0<n := by dsimp [n]; positivity
  have hq : 0≤q := by dsimp [q]; positivity
  have hqv : q=a+b-1 := by
    dsimp only [q]
    apply (div_eq_iff hn.ne').mpr
    dsimp only [n]
    linear_combination -hs
  have hg := amgm_three j k a b q ha hb hq (by rw [hqv]; linarith only [hs])
  calc
    _ = n*(a^j*b^k*q) := by dsimp only [q]; rw [pow_succ,pow_succ]; field_simp <;> ring
    _ ≤ n*1 := mul_le_mul_of_nonneg_left hg hn.le
    _ = _ := by simp [n]

theorem rotation_point_norm (j k : ℕ) (A B : ℂ)
    (h : (j:ℝ)*‖A‖^2+k*‖B‖^2=j+k) : ‖A^j*B^k‖≤1 := by
  have hprod := rotation_product_bound j k (‖A‖^2) (‖B‖^2) (sq_nonneg _) (sq_nonneg _) h
  apply le_of_sq_le_sq _ (by norm_num : (0:ℝ)≤1)
  simpa [norm_mul,norm_pow,mul_pow,←pow_mul,Nat.mul_comm] using hprod

theorem rotation_point_derivative (j k : ℕ) (A B U V : ℂ)
    (h : ((j:ℝ)+1)*‖A‖^2+((k:ℝ)+1)*‖B‖^2=(j:ℝ)+k+2)
    (hd : ((j:ℝ)+1)*‖U‖^2+((k:ℝ)+1)*‖V‖^2=(j:ℝ)+k+2) :
    ‖((j:ℂ)+1)*A^j*U*B^(k+1)+((k:ℂ)+1)*A^(j+1)*B^k*V‖≤(j:ℝ)+k+2 := by
  let J := (j:ℝ)+1
  let K := (k:ℝ)+1
  let C := ‖A‖^j*‖B‖^(k+1)
  let D := ‖A‖^(j+1)*‖B‖^k
  let n := (j:ℝ)+k+2
  have hn : 0≤n := by dsimp [n]; positivity
  have hJ : 0≤J := by dsimp [J]; positivity
  have hK : 0≤K := by dsimp [K]; positivity
  have hc : J*C^2+K*D^2≤n := by
    have hh := rotation_gradient_bound j k (‖A‖^2) (‖B‖^2) (sq_nonneg _) (sq_nonneg _) h
    dsimp only [J,K,C,D,n]
    simpa only [mul_pow,←pow_mul,Nat.mul_comm 2, mul_assoc] using hh
  have hv : J*‖U‖^2+K*‖V‖^2=n := hd
  have hdu : 0≤J*‖U‖^2+K*‖V‖^2 := by positivity
  have hCS : (J*C*‖U‖ +K*D*‖V‖)^2≤n^2 := by
    calc
      _ ≤ (J*C^2+K*D^2)*(J*‖U‖^2+K*‖V‖^2) := by
        nlinarith only [mul_nonneg (mul_nonneg hJ hK) (sq_nonneg (C*‖V‖-D*‖U‖))]
      _ ≤ n*n := by rw [hv]; exact mul_le_mul_of_nonneg_right hc hn
      _ = _ := by ring
  apply (norm_add_le _ _).trans
  have hnorm (m : ℕ) : ‖(m:ℂ)+1‖=(m:ℝ)+1 := by
    rw [show (m:ℂ)+1=(((m:ℝ)+1:ℝ):ℂ) by push_cast; rfl,Complex.norm_real,Real.norm_eq_abs]
    apply abs_of_nonneg; positivity
  simp only [norm_mul,norm_pow,hnorm]
  convert! le_of_sq_le_sq hCS hn using 1 <;> dsimp [C,D,J,K,n] <;> ring

end BidiscBohr
