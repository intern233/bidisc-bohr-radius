import SCDiscrepancy
import SCReference
import TorusRectangle
namespace BidiscBohr.SC
open TorusCertificate
open scoped ComplexConjugate
noncomputable section

def standardModes (ch : ℕ) : List Mode :=
 (simplex 12).map fun t => ⟨t.1,t.2,false,(rounded t.1 t.2 ch).re,(rounded t.1 t.2 ch).im⟩
deriving instance DecidableEq for TorusCertificate.Mode

theorem split_modes (ch : Fin 4) :
    modes ch = (modes ch).take 1 ++ standardModes ch ++ (modes ch).drop 92 := by
  exact (by decide +kernel : ∀ i : Fin 4, modes i =
    (modes i).take 1 ++ standardModes i ++ (modes i).drop 92) ch

def correction (ch : ℕ) (z w : ℂ) : ℝ :=
 ((((modes ch).take 1 ++ (modes ch).drop 92).map fun m => expression m z w).sum:ℝ)/(2*G)
def zr (z w : ℂ) (j k : ℕ) : ℝ := (z^j*w^k).re
def zi (z w : ℂ) (j k : ℕ) : ℝ := (z^j*w^k).im

private theorem sum_div_list {α : Type} (s : List α) (f : α → ℝ) (v : ℝ) :
    (s.map (fun x => f x/v)).sum = (s.map f).sum / v := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [ih,add_div]

theorem rounded_channel_identity (ch : Fin 4) (z w : ℂ) :
    scalarSymbol ch z w/(2*G) = correction ch z w +
      fourier (fun j k => roundedWeights j k ch) (zr z w) (zi z w) := by
  have hm : fourier (fun j k => roundedWeights j k ch) (zr z w) (zi z w) =
      ((standardModes ch).map fun m => expression m z w).sum / (2*G) := by
    unfold fourier standardModes
    rw [List.map_map,← sum_div_list]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply,expression,Bool.false_eq_true,if_false,zr,zi,roundedWeights]
    ring
  rw [hm]
  unfold scalarSymbol
  rw [split_modes ch,List.map_append,List.sum_append,List.map_append,List.sum_append]
  simp only [correction,List.map_append,List.sum_append,add_div]
  ring

def rawPhase (r : ℝ) (j k : ℕ) : ℂ :=
 (r^(j+k):ℝ) * conj (Original.coeff referenceAngle j k) / (‖Original.coeff referenceAngle j k‖:ℂ)

def rawProduct (j k p q : ℕ) : ℂ := (calcProduct j k p q).val / (Q:ℂ)

def symbolEntry (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (j k p q : ℕ) : ℂ :=
 ((simplex (12-j-k)).map fun t => A t.1 t.2 p q * rawPhase r (j+t.1) (k+t.2)).sum

private theorem sum_cmul_list {α : Type} (s : List α) (f : α → ℂ) (v : ℂ) :
    (s.map (fun x => v*f x)).sum = v*(s.map f).sum := by
  induction s with
  | nil => simp
  | cons x xs ih => simp [ih,mul_add]

theorem entry_reference (r : ℝ) (j k p q : ℕ) (hjk : j+k≤12) :
    scaledEntry r j k p q = ((W*Q:ℝ):ℂ)*symbolEntry rawProduct r j k p q := by
  unfold scaledEntry symbolEntry
  rw [← sum_cmul_list]
  congr 1
  apply List.map_congr_left
  intro t ht
  have h := mem_simplex ht
  simp only [scaledPhase_reference _ _ _ (by omega : j+t.1+(k+t.2)≤12),rawProduct,rawPhase,Complex.ofReal_mul]
  have hQ : (Q:ℂ)≠0 := by norm_num [Q,D]
  simp only [Complex.ofReal_intCast]
  field_simp
  <;> ring

private theorem herm_smul (m ch : ℕ) (v : ℕ → ℕ → ℂ) (d : ℝ) :
    hermParts m ch (fun p q => (d:ℂ)*v p q) =
    (d*(hermParts m ch v).1,d*(hermParts m ch v).2) := by
  match ch with
  | 0 | 1 | 2 | _+3 =>
    simp only [hermParts,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    apply Prod.ext <;> simp only <;> ring

def trueWeights (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (j k ch : ℕ) : ℝ × ℝ :=
 let b := hermParts (mult j k) ch (symbolEntry A r j k)
 (b.1/2,b.2/2)
theorem weights_reference (r : ℝ) (j k ch : ℕ) (hjk : j+k≤12) :
    weights r j k ch = trueWeights rawProduct r j k ch := by
  have he : scaledEntry r j k = fun p q => ((W*Q:ℝ):ℂ)*symbolEntry rawProduct r j k p q :=
    funext fun p => funext fun q => entry_reference r j k p q hjk
  simp only [weights,he,herm_smul,trueWeights]
  have hW : (W:ℝ)≠0 := by norm_num [W]
  have hQ : (Q:ℝ)≠0 := by norm_num [Q,D]
  apply Prod.ext <;> simp only <;> field_simp <;> ring

def trueShifted (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (ch : ℕ) (z w : ℂ) : ℝ :=
 correction ch z w + fourier (fun j k => trueWeights A r j k ch) (zr z w) (zi z w)

theorem true_torus_error (r : ℝ) (ch : Fin 4) (z w : ℂ)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    |trueShifted rawProduct r ch z w - scalarSymbol ch z w/(2*G)| ≤ 16991855/(10:ℝ)^12 := by
  have norm1 (j k : ℕ) : ‖z^j*w^k‖=1 := by simp [hz,hw]
  have h := uniform_fourier_discrepancy r ch (zr z w) (zi z w) hr
    (fun j k => (Complex.abs_re_le_norm _).trans (norm1 j k).le)
    (fun j k => (Complex.abs_im_le_norm _).trans (norm1 j k).le)
  rw [rounded_channel_identity,trueShifted,add_sub_add_left_eq_sub]
  convert h using 2
  unfold fourier
  congr 2
  apply List.map_congr_left
  intro t ht
  simp only [weights_reference r t.1 t.2 ch (mem_simplex ht)]

#print axioms true_torus_error
end
end BidiscBohr.SC
