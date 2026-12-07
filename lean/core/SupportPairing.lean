import RadialMoments
import SCTruncated
open MeasureTheory AddCircle Matrix Optim.BohrRadius Optim.BohrRadius.PositiveReal
open scoped ComplexConjugate ComplexOrder BigOperators
namespace BidiscBohr.Support
open SC
noncomputable section
def complexPair (D P : M₂) : ℂ := ∑ i, ∑ j, D i j * P i j

theorem pairing_eq (D P : M₂) : pairing D P = (complexPair D P).re := by
  unfold pairing complexPair Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  refine congrArg Complex.re ?_
  rw [Finset.sum_comm]

def herm (D : M₂) : M₂ := (1/2:ℝ) • (D + D.conjTranspose)

theorem herm_pairing (D P : M₂) (h : P.IsHermitian) : pairing (herm D) P = (complexPair D P).re := by
  rw [pairing_eq]
  have he : complexPair D.conjTranspose P = conj (complexPair D P) := by
    unfold complexPair
    rw [Finset.sum_comm]
    simp only [map_sum,map_mul,Matrix.conjTranspose_apply,Complex.star_def]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [show conj (P i j)=P j i from congrFun (congrFun h j) i]
  have ee : complexPair (herm D) P=(1/2:ℂ)*(complexPair D P + complexPair D.conjTranspose P) := by
    unfold complexPair herm
    simp only [Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,add_mul,Finset.sum_add_distrib,mul_add,Finset.mul_sum,mul_assoc]
    norm_num
  rw [ee,he]
  simp [Complex.mul_re]
  ring

def unitChar (x : AddCircle (1:ℝ)) : ℂ := _root_.fourier (-1) x

theorem unitChar_norm (x : AddCircle (1:ℝ)) : ‖unitChar x‖=1 := Circle.norm_coe _

theorem unitChar_monomial (x : Torus 1) (j k : ℕ) :
    unitChar x.1^j * unitChar x.2^k = character (-(j:ℤ)) (-(k:ℤ)) x := by
  have h (p : AddCircle (1:ℝ)) (n : ℕ) : (unitChar p)^n = _root_.fourier (-(n:ℤ)) p := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,ih,Nat.cast_succ,neg_add,fourier_add]; rfl
  exact congrArg₂ (·*·) (h x.1 j) (h x.2 k)

private def channelTerm (m : ℕ) (E : ℕ → ℕ → ℂ) (z : ℂ) (i : Fin 4) : ℝ :=
  ((hermParts m i E).1/2)*z.re + ((hermParts m i E).2/2)*z.im

theorem herm_entry (D : M₂) (i j : Fin 2) : herm D i j=(1/2:ℂ)*(D i j+conj (D j i)) := by
  change (1/2:ℝ) • (D i j+conj (D j i))=_
  rw [Complex.real_smul]
  norm_num

theorem herm_channel (m : ℕ) (E : ℕ → ℕ → ℂ) (z : ℂ) :
    channelMatrix (channelTerm m E z) =
      herm (fun i j : Fin 2 => (m:ℂ)*z*E i j) := by
  ext i j
  refine Eq.trans ?_ ((herm_entry (fun i j : Fin 2 => (m:ℂ)*z*E i j) i j).symm)
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [channelMatrix,realHerm,channelTerm,hermParts,herm,Complex.real_smul,
      Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
      Complex.star_def,Matrix.add_apply,Matrix.conjTranspose_apply,Matrix.smul_apply] <;> ring

theorem channel_add (u v : Fin 4 → ℝ) : channelMatrix (fun i => u i + v i)=channelMatrix u + channelMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [channelMatrix,realHerm] <;> ring

theorem truncated_eq (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (z w : ℂ) :
    truncatedSymbol A r z w = ((simplex 12).map fun p =>
      herm (fun i j : Fin 2 => (mult p.1 p.2:ℂ)*(z^p.1*w^p.2)*symbolEntry A r p.1 p.2 i j)).sum := by
  let g (s : List Ind) := channelMatrix (fun i => (s.map (fun p => channelTerm (mult p.1 p.2) (symbolEntry A r p.1 p.2) (z^p.1*w^p.2) i)).sum)
  change g (simplex 12)=_
  generalize simplex 12 = s
  induction s with
  | nil => ext i j; fin_cases i <;> fin_cases j <;> simp [g,channelMatrix,realHerm]
  | cons p s ih =>
    simp only [List.map_cons,List.sum_cons]
    change channelMatrix (fun i => _+_) = _
    rw [channel_add,herm_channel,← ih]
    rfl

#print axioms truncated_eq
end
end BidiscBohr.Support
