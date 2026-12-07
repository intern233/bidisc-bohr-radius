import ADValidity
import ADIntervals
import SCAngleData
namespace Bohr135.Axis.Difference
open Raw.Difference BidiscBohr BidiscBohr.SC
open scoped ComplexConjugate
noncomputable section

private theorem eqI_true {u v : Raw.I} (h : eqI u v=true) : u=v := by
  cases u; cases v
  simp [eqI] at h
  simp [h.1,h.2]
private theorem eqZ_true {u v : Z} (h : eqZ u v=true) : u=v := by
  obtain ⟨h,g⟩ := Bool.and_eq_true_iff.mp h
  exact Prod.ext (eqI_true h) (eqI_true g)
private theorem band_at {d : Nat} {f : Nat → Nat → Bool} (h : band d f=true)
    {j k : Nat} (hn : j+k=d) : f j k=true := by
  have m := List.all_eq_true.mp h j (List.mem_range.mpr (by omega))
  simpa only [show d-j=k by omega] using m

private theorem recH {r : Row} {G : Input.Grid} (hg : Input.Valid r G) {x : ℝ}
    (hx : (Input.parameter r).Inside x) (j k : ℕ) (hn : j+k≤15) :
    holds (Raw.lookup G false j k) (reciprocalCoeff (Real.cos (2*Real.arctan x)) j k) :=
  Input.actual_inverse r G hg x hx j k hn

private theorem square_H {r : Row} {G : Input.Grid} (hg : Input.Valid r G) {x : ℝ}
    (hx : (Input.parameter r).Inside x) {j k : ℕ} (hn : j+k≤10) :
    holds (f2 G j k) (angleSquare (2*Real.arctan x) j k) := by
  apply sumH
  intro v hv
  obtain ⟨h1,h2⟩ := mem_rectIndices (show v∈rectIndices j k from hv)
  exact timesH (recH hg hx _ _ (by omega)) (recH hg hx _ _ (by omega))

private theorem checked_square {r : Row} {G : Input.Grid} {w : Witness} (hw : Checked (toRaw r) G w)
    {x : ℝ} (hg : Input.Valid r G) (hx : (Input.parameter r).Inside x) {j k : ℕ} (hn : j+k≤10) :
    holds (getI w.squares j k) (angleSquare (2*Real.arctan x) j k) := by
  have h := band_at (hw.sqPh (j+k) (by omega)) (j:=j) (k:=k) rfl
  rw [eqI_true (Bool.and_eq_true_iff.mp h).1]
  exact square_H hg hx hn

theorem checked_phase {r : Row} {G : Input.Grid} {w : Witness} (hw : Checked (toRaw r) G w)
    {x ρ : ℝ} (hg : Input.Valid r G) (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ)) {j k : ℕ} (h0n : 0<j+k) (hn : j+k≤10) :
    fits (getZ w.phases j k) (ph (2*Real.arctan x) ρ j k) := by
  have h := (Bool.and_eq_true_iff.mp (band_at (hw.sqPh (j+k) (by omega)) (j:=j) (k:=k) rfl)).2
  have h' := Bool.or_eq_true_iff.mp h
  have eq := eqZ_true (h'.resolve_left (by simp; omega))
  rw [eq]
  exact phaseF hg hx h0 hρ _ _ (by omega)

private theorem chartC {r : Row} {x : ℝ} (hx : (Input.parameter r).Inside x) :
    holds (Raw.cos (toRaw r)) (Real.cos (2*Real.arctan x)) :=
  intersectsH (Input.rawChart_mem _ hx).1 (wholeH (Real.abs_cos_le_one _))
private theorem chartS {r : Row} {x : ℝ} (hx : (Input.parameter r).Inside x) (h0 : 0≤x) :
    holds (Raw.sin (toRaw r)) (Real.sin (2*Real.arctan x)) := by
  apply intersectsH (u:=Raw.rawSin (Raw.parameter (toRaw r))) (v:=Raw.nonnegUnit)
  · exact (Input.rawChart_mem _ hx).2
  have s := Real.sin_nonneg_of_mem_Icc (show 2*Real.arctan x ∈ Set.Icc 0 Real.pi from
    ⟨by linarith [Real.arctan_nonneg.mpr h0],by linarith [Real.arctan_lt_pi_div_two x]⟩)
  change ((0:ℤ):ℝ)≤(Fixed.S:ℝ)*_ ∧ (Fixed.S:ℝ)*_≤(Fixed.S:ℝ)
  rw [Int.cast_zero]
  have hs : 0≤(Fixed.S:ℝ) := by norm_num [Fixed.S]
  exact ⟨mul_nonneg hs s,mul_le_of_le_one_right hs (Real.sin_le_one _)⟩

private def xi (r : Raw.Row) (p : ℕ) (t : ℕ × ℕ) : Z :=
 let c := Raw.cos r
 let s := Raw.sin r
 if p=0 then if t=(1,0) then (Raw.I.point (-1),Raw.constZero) else (c,s.neg)
 else if t=(0,1) then (Raw.constZero,Raw.I.point (-1)) else (s,c)
private def yi (r : Raw.Row) (q : ℕ) (t : ℕ × ℕ) : Z :=
 let c := Raw.cos r
 let s := Raw.sin r
 if q=0 then if t=(0,0) then (c.neg,s.neg) else (Raw.constOne,Raw.constZero)
 else if t=(0,0) then (s.neg,c) else (Raw.constZero,Raw.I.point (-1))

private theorem xFit {r : Row} {x : ℝ} (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (p : ℕ) (t : ℕ × ℕ) (hm : t∈xPositions p) : fits (xi (toRaw r) p t) (angleX (2*Real.arctan x) p t) := by
  have c := chartC hx
  have s := chartS hx h0
  have o : holds Raw.constZero 0 := by simpa [Raw.constZero] using ptH 0
  have n : holds (Raw.I.point (-1)) (-1) := by simpa using ptH (-1)
  cases p <;> simp [xPositions] at hm <;> rcases hm with rfl | rfl <;>
    simp [xi,angleX,fits,Complex.I_re,Complex.I_im] <;> constructor <;> first | exact c | exact s | exact negH s | exact o | exact n
private theorem yFit {r : Row} {x : ℝ} (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (p : ℕ) (t : ℕ × ℕ) (hm : t∈yPositions p) : fits (yi (toRaw r) p t) (angleY (2*Real.arctan x) p t) := by
  have c := chartC hx
  have s := chartS hx h0
  have o : holds Raw.constZero 0 := by simpa [Raw.constZero] using ptH 0
  have e : holds Raw.constOne 1 := by simpa [Raw.constOne] using ptH 1
  have n : holds (Raw.I.point (-1)) (-1) := by simpa using ptH (-1)
  cases p <;> simp [yPositions] at hm <;> rcases hm with rfl | rfl <;>
    simp [yi,angleY,fits,Complex.I_re,Complex.I_im] <;> constructor <;> first | exact c | exact negH c | exact negH s | exact o | exact n | exact e

private def pairs (p q : ℕ) := (xPositions p).flatMap fun x => (yPositions q).map fun y => (x,y)
private theorem num_unroll (r : Raw.Row) (p q : ℕ) : num r p q =
    (pairs p q).map (fun t => ((t.1.1+t.2.1,t.1.2+t.2.2), smul Raw.constOne.halve (times (xi r p t.1) (yi r q t.2)))) := by
  cases p <;> cases q <;> rfl

theorem checked_product {r : Row} {G : Input.Grid} {w : Witness} (hw : Checked (toRaw r) G w)
    {x : ℝ} (hg : Input.Valid r G) (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    {c j k : ℕ} (hc : c<4) (hn : j+k≤10) :
    fits (getZ (w.polys c) j k) (angleProduct (2*Real.arctan x) j k (c/2) (c%2)) := by
  let θ := 2*Real.arctan x
  let p := c/2
  let q := c%2
  rw [eqZ_true (band_at (hw.op c hc (j+k) (by omega)) (j:=j) (k:=k) rfl)]
  let f (t : (ℕ×ℕ)×(ℕ×ℕ)) := ((1/2:ℂ)*(angleX θ p t.1*angleY θ q t.2))*
      angleLag θ j k (t.1.1+t.2.1) (t.1.2+t.2.2)
  have eq : angleProduct θ j k p q=((pairs p q).map f).sum := by
    unfold pairs angleProduct
    simp only [List.map_flatMap,List.map_map,Function.comp_def,flatMap_sum,
      List.sum_map_mul_left,f,mul_assoc]
  unfold wo sumZ
  rw [num_unroll,List.map_map]
  change fits _ (angleProduct θ j k p q)
  rw [eq]
  apply sumF
  intro t ht
  obtain ⟨u,hu,hh⟩ := List.mem_flatMap.mp ht
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hh
  subst t
  dsimp only [Function.comp_apply,Prod.fst,Prod.snd]
  have hhalf : holds Raw.constOne.halve (1/2:ℝ) := by
    change (Fixed.point 1).halve.Inside (1/2:ℝ)
    simpa only [Int.cast_one] using Fixed.half_mem (Fixed.point_mem 1)
  have hxy := smulF hhalf (timesF (xFit hx h0 p u hu) (yFit hx h0 q v hv))
  unfold f angleLag
  split <;> rename_i h
  · have hh := smulF (checked_square hw hg hx (j:=j-(u.1+v.1)) (k:=k-(u.2+v.2)) (by omega)) hxy
    simpa only [if_pos h,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,mul_comm] using hh
  · simpa only [if_neg h,mul_zero] using zeroF

end
end Bohr135.Axis.Difference
