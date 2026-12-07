import SCPhaseSound
import SCChecked
namespace BidiscBohr.SC
noncomputable section

theorem mem_simplex {n : ℕ} {t : ℕ × ℕ} (ht : t ∈ simplex n) : t.1+t.2≤n := by
  simp only [simplex,List.mem_flatMap,List.mem_map,List.mem_range] at ht
  obtain ⟨j,hj,k,hk,rfl⟩ := ht
  dsimp
  omega

def scaledEntry (r : ℝ) (j k p q : ℕ) : ℂ :=
 ((simplex (12-j-k)).map fun t => (calcProduct t.1 t.2 p q).val *
   scaledPhase r (j+t.1) (k+t.2)).sum

theorem product_correct (j k p q : ℕ) (h : j+k ≤ 12) :
    product j k p q = calcProduct j k p q := by
  obtain ⟨a,b,c,d⟩ := checkedProduct j k h
  cases p <;> cases q <;> first | exact a | exact b | exact c | exact d

private theorem box_sum {α : Type} (v : List α) (b : α → Rect) (f : α → ℂ)
    (h : ∀ i ∈ v, (b i).covers (f i)) :
    ((v.map b).foldr Rect.add Rect.zero).covers (v.map f).sum := by
  induction v with
  | nil => simp [Rect.covers,Rect.zero,Bounds.covers,Bounds.zero]
  | cons x xs ih =>
    exact rect_add (h x (.head _)) (ih (fun i hi => h i (.tail _ hi)))

theorem entry_sound (r : ℝ) (j k p q : ℕ) (hjk : j+k≤12)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) :
    (calcEntry j k p q).covers (scaledEntry r j k p q) := by
  apply box_sum
  intro t ht
  have h := mem_simplex ht
  have h1 : t.1+t.2≤12 := by omega
  rw [← product_correct _ _ _ _ h1]
  apply rect_mul
  exact phase_sound _ _ r hr (checkedBasis _ _ (by omega)).2.2

def hermParts (m ch : ℕ) (v : ℕ → ℕ → ℂ) : ℝ × ℝ :=
 let b := v 0 1
 let a := v 1 0
 let (x,y) := match ch with
  | 0 => ((v 0 0).re+(v 0 0).re,-((v 0 0).im+(v 0 0).im))
  | 1 => ((v 1 1).re+(v 1 1).re,-((v 1 1).im+(v 1 1).im))
  | 2 => (b.re+a.re,-(b.im+a.im))
  | _ => (b.im+(-a.im),b.re+(-a.re))
 ((m:ℝ)*x,(m:ℝ)*y)

theorem herm_covers (m ch : ℕ) (v : ℕ → ℕ → Rect) (f : ℕ → ℕ → ℂ)
    (h : ∀ p q, (v p q).covers (f p q)) :
    (hermFrom m ch v).x.covers (hermParts m ch f).1 ∧
    (hermFrom m ch v).y.covers (hermParts m ch f).2 := by
  match ch with
  | 0 | 1 | 2 | _+3 =>
    constructor <;> dsimp [hermFrom,hermParts] <;>
    (apply covers_scale (m:ℤ); first | apply covers_neg | skip) <;>
    apply covers_add <;> first | exact (h _ _).1 | exact (h _ _).2 |
      exact covers_neg (h _ _).1 | exact covers_neg (h _ _).2

def weights (r : ℝ) (j k ch : ℕ) : ℝ × ℝ :=
 let v := hermParts (mult j k) ch (scaledEntry r j k)
 (v.1/(2*W*Q), v.2/(2*W*Q))
def roundedWeights (j k ch : ℕ) : ℝ × ℝ :=
 let z := rounded j k ch
 ((z.re:ℝ)/(2*G),(z.im:ℝ)/(2*G))

private theorem absI_real (n : ℤ) : (absI n:ℝ) = |(n:ℝ)| := by
  by_cases hn : n<0
  · rw [absI,if_pos hn,Int.cast_neg,abs_of_neg (by exact_mod_cast hn)]
  · rw [absI,if_neg hn,abs_of_nonneg (by exact_mod_cast (le_of_not_gt hn))]

private theorem scalar_error (b : Bounds) (z : ℤ) (v : ℝ) (h : b.covers v) :
    |v/(2*W*Q) - z/(2*G)| ≤ (errI b z:ℝ)/(2*G*W*Q) := by
  have hg : (0:ℝ) < G := by norm_num [G]
  have hw : (0:ℝ) < W := by norm_num [W]
  have hq : (0:ℝ) < Q := by norm_num [Q,D]
  have hd : (0:ℝ) < 2*G*W*Q := by positivity
  have elt : |(G:ℝ)*v-(W:ℝ)*Q*z| ≤ (errI b z:ℝ) := by
    simp only [errI,Int.cast_max,absI_real,Int.cast_sub,Int.cast_mul]
    rw [abs_le]
    constructor
    · calc
       -max |(G:ℝ)*b.lo-W*Q*z| |(G:ℝ)*b.hi-W*Q*z|
           ≤ -|(G:ℝ)*b.lo-W*Q*z| := neg_le_neg (le_max_left _ _)
       _ ≤ (G:ℝ)*b.lo-W*Q*z := neg_abs_le _
       _ ≤ _ := sub_le_sub_right (mul_le_mul_of_nonneg_left h.1 hg.le) _
    · calc
       _ ≤ (G:ℝ)*b.hi-W*Q*z := sub_le_sub_right (mul_le_mul_of_nonneg_left h.2 hg.le) _
       _ ≤ |(G:ℝ)*b.hi-W*Q*z| := le_abs_self _
       _ ≤ _ := le_max_right _ _
  have hid : v/(2*W*Q) - z/(2*G) = ((G:ℝ)*v-W*Q*z)/(2*G*W*Q) := by
    field_simp <;> ring
  rw [hid,abs_div,abs_of_pos hd]
  exact div_le_div_of_nonneg_right elt hd.le

theorem per_mode_bound (r : ℝ) (j k ch : ℕ) (hjk : j+k≤12)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) :
    |(weights r j k ch).1-(roundedWeights j k ch).1|+
    |(weights r j k ch).2-(roundedWeights j k ch).2| ≤ (rate j k ch:ℝ)/10^12 := by
  have h := herm_covers (mult j k) ch _ _ (entry_sound r j k · · hjk hr)
  obtain ⟨hx,hy⟩ := h
  have a := scalar_error _ (rounded j k ch).re _ hx
  have b := scalar_error _ (rounded j k ch).im _ hy
  have hb := checkedRates j k hjk
  have hc : rateTest j k ch := by
    match ch with
    | 0 => exact hb.1
    | 1 => exact hb.2.1
    | 2 => exact hb.2.2.1
    | _+3 => exact hb.2.2.2
  let x := errI (herm j k ch).x (rounded j k ch).re
  let y := errI (herm j k ch).y (rounded j k ch).im
  change (10:ℤ)^12*(x+y) ≤ (rate j k ch:ℤ)*(2*G*W*Q) at hc
  have hreal : (10:ℝ)^12*((x:ℝ)+y) ≤ (rate j k ch:ℝ)*(2*G*W*Q) := by exact_mod_cast hc
  apply (add_le_add a b).trans
  change (x:ℝ)/(2*G*W*Q) + (y:ℝ)/(2*G*W*Q) ≤ _
  rw [← add_div]
  apply (div_le_div_iff₀ (by norm_num [G,W,Q,D]) (by norm_num)).mpr
  linarith only [hreal]

def fourier (v : ℕ → ℕ → ℝ × ℝ) (x y : ℕ → ℕ → ℝ) : ℝ :=
 ((simplex 12).map fun (i : ℕ×ℕ) => (v i.1 i.2).1*x i.1 i.2 + (v i.1 i.2).2*y i.1 i.2).sum

private theorem sum_bound {α : Type} (v : List α) (a b : α → ℝ) (u : α → ℕ)
    (h : ∀ i ∈ v, |a i-b i| ≤ (u i:ℝ)/10^12) :
    |(v.map a).sum - (v.map b).sum| ≤ ((v.map u).sum:ℝ)/10^12 := by
  induction v with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_div]
    rw [show a x+(xs.map a).sum-(b x+(xs.map b).sum)=
      (a x-b x)+((xs.map a).sum-(xs.map b).sum) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h x (.head _)) (ih fun i hi => h i (.tail _ hi)))

theorem uniform_fourier_discrepancy (r : ℝ) (ch : ℕ) (x y : ℕ → ℕ → ℝ)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ))
    (hx : ∀ j k, |x j k| ≤ 1) (hy : ∀ j k, |y j k| ≤ 1) :
    |fourier (fun j k => weights r j k ch) x y -
     fourier (fun j k => roundedWeights j k ch) x y| ≤ 16991855/(10:ℝ)^12 := by
  have h := sum_bound (simplex 12)
    (fun i => (weights r i.1 i.2 ch).1*x i.1 i.2+(weights r i.1 i.2 ch).2*y i.1 i.2)
    (fun i => (roundedWeights i.1 i.2 ch).1*x i.1 i.2+(roundedWeights i.1 i.2 ch).2*y i.1 i.2)
    (fun i => rate i.1 i.2 ch) (by
      intro i hi
      rw [show (weights r i.1 i.2 ch).1*x i.1 i.2+(weights r i.1 i.2 ch).2*y i.1 i.2-
        ((roundedWeights i.1 i.2 ch).1*x i.1 i.2+(roundedWeights i.1 i.2 ch).2*y i.1 i.2) =
        ((weights r i.1 i.2 ch).1-(roundedWeights i.1 i.2 ch).1)*x i.1 i.2+
        ((weights r i.1 i.2 ch).2-(roundedWeights i.1 i.2 ch).2)*y i.1 i.2 by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hx ..))
        (mul_le_of_le_one_right (abs_nonneg _) (hy ..))).trans (per_mode_bound _ _ _ _ (mem_simplex hi) hr))
  apply h.trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast totalRate_le ch

#print axioms uniform_fourier_discrepancy
end
end BidiscBohr.SC
