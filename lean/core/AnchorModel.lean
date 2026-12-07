import AnchorStability
open Optim.BohrRadius

namespace BidiscBohr.Anchor

private theorem source_recurrence (θ : ℝ) (j k : ℕ) :
    Original.coeff θ j k = (Real.cos θ : ℂ)*(left (Original.coeff θ) j k+down (Original.coeff θ) j k) -
      diag (Original.coeff θ) j k + (if j+k=1 then Original.phase θ/2 else 0) -
        (if j=1 ∧ k=1 then 1 else 0) := by
  cases j with
  | zero =>
    cases k with
    | zero => simp [left,down,diag]
    | succ k =>
      cases k <;> simp [Original.coeff,ratCoeff,left,down,diag] <;> ring
  | succ j =>
    cases k with
    | zero => cases j <;> simp [Original.coeff,ratCoeff,left,down,diag] <;> ring
    | succ k =>
      unfold Original.coeff
      rw [ratCoeff.eq_4]
      have hN : j+1+(k+1) ≠ 1 := by omega
      simp [left,down,diag,hN]
      split_ifs <;> ring

noncomputable def scaled (r θ S : ℝ) (j k : ℕ) : ℂ :=
  2*(S:ℂ)*(r:ℂ)^(j+k)*Original.coeff θ j k

theorem scaled_recurrence (θ r S : ℝ) (j k : ℕ) :
    scaled r θ S j k = ((r*Real.cos θ:ℝ):ℂ)*(left (scaled r θ S) j k+down (scaled r θ S) j k)
      - ((r^2:ℝ):ℂ)*diag (scaled r θ S) j k
      + (if j+k=1 then (S:ℂ)*(r:ℂ)*Original.phase θ else 0)
      - (if j=1 ∧ k=1 then 2*(S:ℂ)*(r:ℂ)^2 else 0) := by
  unfold scaled
  rw [source_recurrence θ j k]
  cases j with
  | zero =>
    cases k with
    | zero => simp [left,down,diag]
    | succ k =>
      cases k <;> simp [left,down,diag,pow_succ] <;> ring
  | succ j =>
    cases k with
    | zero => cases j <;> simp [left,down,diag,pow_succ] <;> ring
    | succ k =>
      simp [left,down,diag,Nat.succ_add,pow_succ]
      split_ifs with h
      · obtain ⟨rfl,rfl⟩ := h
        simp
        ring
      · ring

theorem scaled_norm (θ r S : ℝ) (hr : 0≤r) (hS : 0≤S) (j k : ℕ) :
    ‖scaled r θ S j k‖ = S * (2*Original.weight (Original.coeff θ) r (j,k)) := by
  simp [scaled,Original.weight,norm_mul,norm_pow,Real.norm_eq_abs,abs_of_nonneg hr,abs_of_nonneg hS]
  ring

end BidiscBohr.Anchor
