import SCTruncated
import RadialDensity
open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.SC
open TorusCertificate Support
noncomputable section
variable {T : ℝ} [Fact (0<T)]

def node1 (x : Torus T) : ℂ := _root_.fourier 1 x.1
def node2 (x : Torus T) : ℂ := _root_.fourier 1 x.2

private def annihilates (p f : Torus T → ℂ) : Prop :=
 Continuous f ∧ (∫ x, f x*p x ∂probability T)=0

private theorem cInt {f : Torus T → ℂ} (hf : Continuous f) : Integrable f (probability T) :=
 hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem azero (p : Torus T → ℂ) : annihilates p (fun _ => 0) := by
  exact ⟨continuous_const,by simp⟩

private theorem aplus {p f g : Torus T → ℂ} (hp : Continuous p) (hf : annihilates p f)
    (hg : annihilates p g) : annihilates p (fun x => f x+g x) := by
  refine ⟨hf.1.add hg.1,?_⟩
  simp only [add_mul]
  have h1 : Integrable (fun x => f x*p x) (probability T) := cInt (hf.1.mul hp)
  have h2 : Integrable (fun x => g x*p x) (probability T) := cInt (hg.1.mul hp)
  rw [integral_add h1 h2,hf.2,hg.2,add_zero]

private theorem ascale {p f : Torus T → ℂ} (a : ℂ) (hf : annihilates p f) :
    annihilates p (fun x => a*f x) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  simp only [mul_assoc,integral_const_mul,hf.2,mul_zero]

private theorem fpow (n : ℕ) (x : AddCircle T) :
    (_root_.fourier 1 x)^n=_root_.fourier (n:ℤ) x := by
  induction n with
  | zero => simp [_root_.fourier_zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,_root_.fourier_add]

private theorem expression_formula (m : Mode) (hn : m.neg=true) (x : Torus T) :
    (expression m (node1 x) (node2 x):ℂ)=
      ((m.c:ℂ)/2+(m.s:ℂ)/(2*Complex.I)) * character m.j (-(m.k:ℤ)) x +
      ((m.c:ℂ)/2-(m.s:ℂ)/(2*Complex.I)) * character (-(m.j:ℤ)) m.k x := by
  let z := character (m.j:ℤ) (-(m.k:ℤ)) x
  have h := show conj z = character (-(m.j:ℤ)) m.k x by
    simp only [z,character,wave,_root_.fourier_neg,map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply]
  have h' : expression m (node1 x) (node2 x) = (m.c:ℝ)*z.re+(m.s:ℝ)*z.im := by
    simp only [z,expression,hn,if_true,node1,node2,fpow,character,wave,_root_.fourier_neg]
  rw [← h,h']
  simp only [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.re_eq_add_conj,
    Complex.im_eq_sub_conj]
  ring

private theorem mixed_flags (ch : Fin 4) : ∀ m∈(modes ch).drop 92, m.neg=true ∧ 0<m.j ∧ 0<m.k := by
  have hh : ∀ i : Fin 4, ((modes i).drop 92).all (fun m => decide (m.neg=true ∧ 0<m.j ∧ 0<m.k)) = true := by decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp (hh ch) m hm)

private theorem asum {α : Type} {p : Torus T → ℂ} (hp : Continuous p) (s : List α) (f : α → Torus T → ℂ)
    (h : ∀ t∈s, annihilates p (f t)) : annihilates p (fun x => (s.map (fun t => f t x)).sum) := by
  induction s with
  | nil => simpa using azero p
  | cons a l ih =>
    simpa only [List.map_cons,List.sum_cons] using aplus hp (h a (.head _)) (ih fun t ht => h t (.tail _ ht))

private theorem mixed_channel_ann {p : Torus T → ℂ} (hp : Continuous p)
    (hm : ∀ a b : ℤ, ((a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) → (∫ x, character a b x*p x ∂probability T)=0)
    (ch : Fin 4) : annihilates p (fun x => (mixedChannel ch (node1 x) (node2 x):ℂ)) := by
  have u := asum hp ((modes ch).drop 92) (fun m x => (expression m (node1 x) (node2 x):ℂ)) (by
    intro m h
    obtain ⟨hn,hj,hk⟩ := mixed_flags ch m h
    have v : annihilates p (character m.j (-(m.k:ℤ))) :=
      ⟨char_cont _ _,hm _ _ (Or.inr ⟨by exact_mod_cast hj,by omega⟩)⟩
    have w : annihilates p (character (-(m.j:ℤ)) m.k) :=
      ⟨char_cont _ _,hm _ _ (Or.inl ⟨by omega,by exact_mod_cast hk⟩)⟩
    simp_rw [expression_formula m hn]
    exact aplus hp (ascale _ v) (ascale _ w))
  convert ascale ((2*(G:ℂ))⁻¹) u using 1
  ext x
  have cast_sum (l : List Mode) : ((((l.map (fun m => expression m (node1 x) (node2 x))).sum):ℝ):ℂ) =
      (l.map (fun m => (expression m (node1 x) (node2 x):ℂ))).sum := by
    induction l with
    | nil => simp
    | cons m l ih => simp only [List.sum_cons,List.map_cons,Complex.ofReal_add,ih]
  simp only [mixedChannel,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast,Complex.ofReal_inv,cast_sum,div_eq_mul_inv]
  ring

private theorem mixed_entry_ann {p : Torus T → ℂ} (hp : Continuous p)
    (hm : ∀ a b : ℤ, ((a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) → (∫ x, character a b x*p x ∂probability T)=0)
    (i j : Fin 2) : annihilates p (fun x => mixedSymbol (node1 x) (node2 x) i j) := by
  have u := mixed_channel_ann hp hm
  fin_cases i <;> fin_cases j
  · exact u 0
  · simpa [mixedSymbol,channelMatrix,realHerm,mul_comm] using aplus hp (u 2) (ascale Complex.I (u 3))
  · simpa [mixedSymbol,channelMatrix,realHerm,mul_comm,sub_eq_add_neg] using aplus hp (u 2) (ascale (-Complex.I) (u 3))
  · exact u 1

theorem mixed_symbol_integral {P : Torus T → M}
    (hp : ∀ i j, Continuous (fun x => P x i j))
    (hm : ∀ i j (a b : ℤ), ((a<0 ∧ 0<b) ∨ (0<a ∧ b<0)) →
      (∫ x, character a b x*(P x i j) ∂probability T)=0) :
    (∫ x, pairing (mixedSymbol (node1 x) (node2 x)) (P x) ∂probability T)=0 := by
  have he (i j : Fin 2) := mixed_entry_ann (hp i j) (hm i j) i j
  let f (i j : Fin 2) (x : Torus T) := mixedSymbol (node1 x) (node2 x) i j * P x i j
  have hf (i j : Fin 2) : Continuous (f i j) := (he i j).1.mul (hp i j)
  have hv : Continuous (fun x => ∑ i:Fin 2, ∑ j:Fin 2, f j i x) := by
    fun_prop (disch := exact hf _ _)
  have hu : (∫ x, ∑ i:Fin 2, ∑ j:Fin 2, f j i x ∂probability T) = 0 := by
    rw [integral_finsetSum Finset.univ (f:=fun i x => ∑ j:Fin 2, f j i x) (by intro i _; exact cInt (by fun_prop (disch := exact hf _ _)))]
    apply Finset.sum_eq_zero
    intro i hi
    rw [integral_finsetSum Finset.univ (f:=fun j => f j i) (by intro j _; exact cInt (hf j i))]
    exact Finset.sum_eq_zero fun j _ => (he j i).2
  change (∫ x, (∑ i:Fin 2, ∑ j:Fin 2, f j i x).re ∂probability T)=0
  exact (integral_re (cInt hv)).trans (congrArg Complex.re hu)

#print axioms mixed_symbol_integral
end
end BidiscBohr.SC
