import SharpUpper

namespace BidiscBohr.DiagonalWitness
open Optim.BohrRadius

/-- Soundness of the public finite checker at the level of the actual
normalized coefficient sum, before passing to the Bohr-radius corollary. -/
theorem degree_sum_gt {L T p q scale : ℕ} {rows : List (List ℕ)}
    (hL : 0<L) (hT : 0<T) (hq : 0<q) (hscale : 0<scale)
    (accept : checkCert L T p q scale rows = true) :
    ∃ N : ℕ, 1 < ∑ d ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (d+1),
      diagTerm L T ((p:ℝ)/q) d j := by
  obtain _ | ⟨a,_ | ⟨b,rest⟩⟩ := rows
  · simp [checkCert] at accept
  · simp [checkCert] at accept
  let M := L*L+T*T
  let t : ℤ := T
  let d1 : List (ℤ × ℤ) := [(1,0),(-1,0)]
  let d2 : List (ℤ × ℤ) := [(0,t),(2*(L:ℤ),0),(0,t)]
  have hr1 := checkRow_diag_sound (r_num := p) (scale := scale) hL hT hq (isDiag_d1 L T) a 0
  have hr2 := checkRow_diag_sound (r_num := p) (scale := scale) hL hT hq (isDiag_d2 L T) b
  let cost (d : ℕ) : ℝ := ∑ j ∈ Finset.range (d+1), diagTerm L T ((p:ℝ)/q) d j
  unfold checkCert at accept
  dsimp only at accept
  cases e1 : checkRow 1 0 (q*q) (scale*scale) (p*p) d1 a 0 with
  | none => rw [show checkRow 1 0 (q*q) (scale*scale) (p*p) _ a 0 = none from e1] at accept; contradiction
  | some a₁ =>
    rw [show checkRow 1 0 (q*q) (scale*scale) (p*p) _ a 0 = some a₁ from e1] at accept
    dsimp only at accept
    have ha : (a₁:ℝ) ≤ (scale:ℝ)*cost 1 := by
      simpa [cost] using hr1 a₁ (by simpa [d1] using e1)
    cases e2 : checkRow 2 0 (M*(q*q*(q*q))) (scale*scale) (p*p*(p*p)) d2 b a₁ with
    | none => rw [show checkRow 2 0 _ _ _ _ b a₁ = none from e2] at accept; contradiction
    | some a₂ =>
      rw [show checkRow 2 0 _ _ _ _ b a₁ = some a₂ from e2] at accept
      dsimp only at accept
      have hb : (a₂:ℝ) ≤ (a₁:ℝ)+(scale:ℝ)*cost 2 := hr2 a₁ a₂
        (by simpa [d2,M,t,pow_two] using e2)
      cases e3 : checkLoop t (M:ℤ) M (p*p) (q*q) (scale*scale) 3 d2 d1
          M (p*p*(p*p)) (q*q*(q*q)) rest a₂ with
      | none => rw [show checkLoop _ _ _ _ _ _ 3 _ _ _ _ _ rest a₂ = none from e3] at accept; contradiction
      | some last =>
        rw [show checkLoop _ _ _ _ _ _ 3 _ _ _ _ _ rest a₂ = some last from e3] at accept
        have hn : scale < last := of_decide_eq_true accept
        have htail : (last:ℝ) ≤ (a₂:ℝ) + (scale:ℝ) * ∑ n ∈ Finset.Ico 3 (3+rest.length), cost n :=
          checkLoop_sound hL hT hq rest 3 _ _ a₂ last le_rfl (isDiag_d2 L T) (isDiag_d1 L T)
            (by simpa [d1,d2,M,t,pow_two] using e3)
        have idx : Finset.Icc 1 (rest.length+2) =
            insert 1 (insert 2 (Finset.Ico 3 (3+rest.length))) := by ext; simp; omega
        have hcombine :
            (last:ℝ) ≤ (scale:ℝ) * ∑ n ∈ Finset.Icc 1 (rest.length+2), cost n := by
          rw [idx,Finset.sum_insert (by simp),Finset.sum_insert (by simp)]
          linarith only [ha,hb,htail]
        have hsr : (0:ℝ)<scale := by exact_mod_cast hscale
        have hlr : (scale:ℝ)<last := by exact_mod_cast hn
        exact ⟨rest.length+2,(lt_of_mul_lt_mul_left (by simpa using hlr.trans_le hcombine) hsr.le)⟩

end BidiscBohr.DiagonalWitness
