import TorusBernstein
import TorusOrbit
import TorusSymbolData
open Bohr135.Sector
open scoped BigOperators ComplexOrder
namespace BidiscBohr.TorusCertificate
noncomputable section

def scalarSymbol (l : ℕ) (z w : ℂ) : ℝ := ((modes l).map (fun m => expression m z w)).sum

def symbol (z w : ℂ) : M :=
  !![(scalarSymbol 0 z w:ℂ),(scalarSymbol 2 z w:ℂ)+(scalarSymbol 3 z w:ℂ)*Complex.I;
     (scalarSymbol 2 z w:ℂ)-(scalarSymbol 3 z w:ℂ)*Complex.I,(scalarSymbol 1 z w:ℂ)]

def component (p : Control) : ℕ → ℤ
  | 0 => p.a
  | 1 => p.b
  | 2 => p.c
  | _ => p.d

private theorem modes_eval_aux (ms : List Mode) (a b : ℕ) {e f g h : ℕ} {X Y : Axis}
    (hX : AxisVerified e f X) (hY : AxisVerified g h Y) {u v x y : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1)
    (hd : ∀ m∈ms, m.j≤12 ∧ m.k≤12) :
    realCombine (ms.flatMap (fun m => m.atoms a b)) (fun s => axisValue X s u v) (fun s => axisValue Y s x y) =
    ((axisEval X 0 u v).re * (axisEval Y 0 x y).re) *
    (ms.map (fun m => expression m (Complex.I^a*orbit e f u v) (Complex.I^b*orbit g h x y))).sum := by
  induction ms with
  | nil => simp [realCombine]
  | cons m ms ih =>
    have hm := hd m (by simp)
    simp only [List.flatMap_cons,realCombine_append,List.map_cons,List.sum_cons,mul_add]
    rw [mode_evaluation m a b hX hY hu hv hx hy huv hxy hm.1 hm.2,ih (fun t ht => hd t (by simp [ht]))]

private theorem data_degrees (l : Fin 4) : ∀ m∈modes l, m.j≤12 ∧ m.k≤12 := by
  have h : ∀ l : Fin 4, (modes l).all (fun m => decide (m.j≤12 ∧ m.k≤12)) = true := by decide +kernel
  intro m hm
  exact of_decide_eq_true (List.all_eq_true.mp (h l) m hm)

theorem component_identity (C : Fin 25 → Fin 25 → Control) (l : Fin 4) (a b : ℕ) {e f g h : ℕ} {X Y : Axis}
    (hX : AxisVerified e f X) (hY : AxisVerified g h Y) {u v x y : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1)
    (hc : ∀ i j : Fin 25, component (C i j) l = combine (atomsFor l a b) (fun s => channel X s i) (fun s => channel Y s j)) :
    (∑ i : Fin 25, ∑ j : Fin 25, (component (C i j) l:ℝ) * (weight 24 u v i *weight 24 x y j)) =
      (axisEval X 0 u v).re*(axisEval Y 0 x y).re*scalarSymbol l
        (Complex.I^a*orbit e f u v) (Complex.I^b*orbit g h x y) := by
  simp_rw [hc]
  simp only [weight]
  have h1 := tensor_eval (atomsFor l a b) X Y u v x y
  rw [← Fin.sum_univ_eq_sum_range] at h1
  simp_rw [← Fin.sum_univ_eq_sum_range] at h1
  unfold scalarSymbol
  rw [← modes_eval_aux _ a b hX hY hu hv hx hy huv hxy (data_degrees l)]
  change _ = realCombine (atomsFor l a b) _ _
  rw [← h1]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring


private def basis (l : ℕ) : M :=
  match l with
  | 0 => !![1,0;0,0]
  | 1 => !![0,0;0,1]
  | 2 => !![0,1;1,0]
  | _ => !![0,Complex.I;-Complex.I,0]

private theorem control_expand (p : Control) :
    p.matrix = ∑ l : Fin 4, (component p l:ℝ) • basis l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,Control.matrix,basis,component,Complex.real_smul] <;> push_cast <;> ring

private theorem symbol_expand (z w : ℂ) :
    symbol z w = ∑ l : Fin 4, scalarSymbol l z w • basis l := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_succ,symbol,basis,Complex.real_smul] <;> ring

private theorem weighted_expand (p : Fin 25 → Fin 25 → Control) (wx wy : Fin 25 → ℝ) :
    (∑ i : Fin 25, ∑ j : Fin 25, (wx i*wy j) • (p i j).matrix) =
    ∑ l : Fin 4, (∑ i : Fin 25, ∑ j : Fin 25, (component (p i j) l:ℝ)*(wx i*wy j)) • basis l := by
  simp_rw [control_expand,Finset.smul_sum,smul_smul]
  simp only [Finset.sum_smul]
  conv_lhs =>
    enter [2,i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro l _
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [mul_comm]

theorem chart_sound (P : Fin 25 → Fin 25 → Control) (a b : ℕ) {e f g h : ℕ} {X Y : Axis}
    (hX : AxisVerified e f X) (hY : AxisVerified g h Y) {u v x y : ℝ}
    (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1)
    (hp : ∀ i j, (P i j).valid=true)
    (hc : ∀ (l : Fin 4) (i j : Fin 25), component (P i j) l =
      combine (atomsFor l a b) (fun s => channel X s i) (fun s => channel Y s j)) :
    (symbol (Complex.I^a*orbit e f u v) (Complex.I^b*orbit g h x y)).PosSemidef := by
  let t := (axisEval X 0 u v).re*(axisEval Y 0 x y).re
  have ht : 0<t := mul_pos (positive_axis_scale hX hu hv huv).1 (positive_axis_scale hY hx hy hxy).1
  have hz := rectangle_psd (m:=24) (n:=24) P hp hu hv hx hy
  change (∑ i : Fin 25, ∑ j : Fin 25, ((fun i : Fin 25 => weight 24 u v i) i*(fun j : Fin 25 => weight 24 x y j) j) • (P i j).matrix).PosSemidef at hz
  rw [weighted_expand] at hz
  have hs (l : Fin 4) := component_identity P l a b hX hY hu hv hx hy huv hxy (hc l)
  simp_rw [hs,← smul_smul,← Finset.smul_sum,← symbol_expand] at hz
  have hz' := hz.smul (inv_pos.mpr ht).le
  simpa only [smul_smul,show t⁻¹*((axisEval X 0 u v).re*(axisEval Y 0 x y).re)=1 from inv_mul_cancel₀ ht.ne',one_smul] using hz'

#print axioms chart_sound
end
end BidiscBohr.TorusCertificate
