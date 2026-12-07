import ADTableSemantics
import OuterTransfer
namespace Bohr135.Axis.Difference
open Raw.Difference BidiscBohr BidiscBohr.SC SupportLayers
open scoped BigOperators
noncomputable section

def trueEntry (θ ρ : ℝ) (j k c d : ℕ) : ℂ :=
 ((nonconstant (10-j-k)).map fun q => angleProduct θ q.1 q.2 c d * ph θ ρ (j+q.1) (k+q.2)).sum
def termMatrix (θ ρ : ℝ) (p : ℕ × ℕ) : Mat := fun i j => trueEntry θ ρ p.1 p.2 i j
def discrepancy (θ θ' ρ : ℝ) : ℝ :=
 ((qs 9).map fun p => (mult p.1 p.2:ℝ)*frob (termMatrix θ ρ p-termMatrix θ' ρ p)).sum

private theorem qs_mem {n : ℕ} {t : ℕ × ℕ} (ht : t∈qs n) : t.1+t.2≤n := by
  obtain ⟨d,hd,j,hj,rfl⟩ := (by simpa only [qs,List.mem_flatMap,List.mem_map,List.mem_range] using ht : ∃ a<n+1, ∃ b<a+1, (b,a-b)=t)
  dsimp;omega
private theorem nc_mem {n : ℕ} (hn : n≤10) {t : ℕ × ℕ} (ht : t∈nonconstant n) : 0<t.1+t.2 ∧ t.1+t.2≤n := by
  have hh : ∀ m : Fin 11, (nonconstant m).all (fun u => decide (0<u.1+u.2 ∧ u.1+u.2≤m.val)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (hh ⟨n,by omega⟩) t ht)

private theorem eqZ_iff {u v : Z} (h : eqZ u v=true) : u=v := by
  obtain ⟨u1,u2⟩ := u;obtain ⟨v1,v2⟩ := v
  cases u1;cases u2;cases v1;cases v2
  simpa [eqZ,eqI,and_assoc] using h

theorem checked_moment {r : Row} {G : Input.Grid} {w : Witness} (hw : Checked (toRaw r) G w)
    {x ρ : ℝ} (hg : Input.Valid r G) (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ))
    {c j k : ℕ} (hc : c<4) (hn : j+k≤9) :
    fits (getZ (w.moments c) j k) (trueEntry (2*Real.arctan x) ρ j k (c/2) (c%2)) := by
  have h := List.all_eq_true.mp (hw.moment c hc (j+k) (by omega)) j (List.mem_range.mpr (by omega))
  simp only [Nat.add_sub_cancel_left] at h
  rw [eqZ_iff h]
  apply sumF
  intro t ht
  have hm := nc_mem (by omega : 10-j-k≤10) ht
  exact timesF (checked_product hw hg hx h0 hc (by omega)) (checked_phase hw hg hx h0 hρ (by omega) (by omega))

private theorem sum_lo {α : Type} (l : List α) (f : α → Raw.I) (h : ∀ p∈l, 0≤(f p).lo) : 0≤(sumI l f).lo := by
  induction l with
  | nil => change (0:ℤ)≤0; exact le_rfl
  | cons p l ih => exact add_nonneg (h p (.head _)) (ih fun u hu => h u (.tail _ hu))

private theorem fsum (A : Mat) :
    ((List.range 4).map (fun c =>
      let v := A ⟨c/2%2,Nat.mod_lt _ (by decide)⟩ ⟨c%2,Nat.mod_lt _ (by decide)⟩
      v.re^2+v.im^2)).sum = frob A^2 := by
  rw [frob_sq]
  simp only [Fin.sum_univ_two,Complex.sq_norm,Complex.normSq_apply]
  change _+(_+(_+(_+0))) = _
  norm_num <;> ring

theorem matrix_norm_enclosed (w w' : Witness) (j k : ℕ) (A B : Mat)
    (h : ∀ c : ℕ, (hc : c<4) →
      fits (getZ (w.moments c) j k) (A ⟨c/2,by omega⟩ ⟨c%2,Nat.mod_lt _ (by decide)⟩))
    (h' : ∀ c : ℕ, (hc : c<4) →
      fits (getZ (w'.moments c) j k) (B ⟨c/2,by omega⟩ ⟨c%2,Nat.mod_lt _ (by decide)⟩)) :
    holds (wd w w' j k) (frob (A-B)) := by
  let f := fun c : ℕ =>
    let a := getZ (w.moments c) j k; let b := getZ (w'.moments c) j k
    ((a.1.minus b.1).sqr).plus (a.2.minus b.2).sqr
  let g := fun c : ℕ =>
    let v := (A-B) ⟨c/2%2,Nat.mod_lt _ (by decide)⟩ ⟨c%2,Nat.mod_lt _ (by decide)⟩
    v.re^2+v.im^2
  have hh : holds (sumI (List.range 4) f) ((List.range 4).map g).sum := by
    apply sumH
    intro c hc
    have hil := List.mem_range.mp hc
    have h0 := h c hil; have h1 := h' c hil
    change holds _ (_^2+_^2)
    simp only [g,Matrix.sub_apply,Complex.sub_re,Complex.sub_im,Nat.mod_eq_of_lt (show c/2<2 by omega)]
    exact plusH (sqH (minusH h0.1 h1.1)) (sqH (minusH h0.2 h1.2))
  have lo : 0≤(sumI (List.range 4) f).lo := by
    apply sum_lo; intro c _
    exact add_nonneg (Int.ediv_nonneg (sq_nonneg _) (by decide)) (Int.ediv_nonneg (sq_nonneg _) (by decide))
  have e : ((List.range 4).map g).sum=frob (A-B)^2 := fsum _
  rw [e] at hh
  have hn := rootH lo hh (sq_nonneg _)
  simpa only [wd,f,Real.sqrt_sq (frob_nonneg _)] using hn

theorem difference_enclosed {r r' : Row} {G G' : Input.Grid} {w w' : Witness} {x x' ρ : ℝ}
    (hw : Checked (toRaw r) G w) (hg : Input.Valid r G) (hx : (Input.parameter r).Inside x) (h0 : 0≤x)
    (hw' : Checked (toRaw r') G' w') (hg' : Input.Valid r' G') (hx' : (Input.parameter r').Inside x') (h0' : 0≤x')
    (hρ : (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ)) :
    (Fixed.S:ℝ)*discrepancy (2*Real.arctan x) (2*Real.arctan x') ρ ≤ (Raw.Difference.wt w w':ℝ) := by
  let θ := 2*Real.arctan x; let θ' := 2*Real.arctan x'
  let f := fun t : ℕ × ℕ => (wd w w' t.1 t.2).times (Raw.I.point (if t.1+t.2=0 then 1 else 2))
  let g := fun t : ℕ × ℕ => (mult t.1 t.2:ℝ)*frob (termMatrix θ ρ t - termMatrix θ' ρ t)
  have h : holds (sumI (qs 9) f) ((qs 9).map g).sum := by
    apply sumH
    intro t ht
    have he := qs_mem ht
    have k := matrix_norm_enclosed w w' t.1 t.2 (termMatrix θ ρ t) (termMatrix θ' ρ t)
      (fun c hc => checked_moment hw hg hx h0 hρ hc he)
      (fun c hc => checked_moment hw' hg' hx' h0' hρ hc he)
    by_cases hz : t.1+t.2=0
    · simpa only [f,g,mult,if_pos hz,Nat.cast_one,Int.cast_one,mul_comm] using timesH k (ptH 1)
    · simpa only [f,g,mult,if_neg hz,Nat.cast_ofNat,Int.cast_ofNat,mul_comm] using timesH k (ptH 2)
  exact h.2

#print axioms difference_enclosed
end
end Bohr135.Axis.Difference
