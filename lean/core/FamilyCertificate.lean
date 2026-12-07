import FamilyRotation
import FamilyEnvelope
import DiagonalWitness

open Optim.BohrRadius
namespace BidiscBohr.Original
noncomputable section

/-- A successful Jacob certificate implies a strict violation by the exact
one-angle family at the very same radius. -/
theorem family_gt_of_check {L T p q scale : ℕ} {rows : List (List ℕ)}
    (hL : 0<L) (hT : 0<T) (hq : 0<q) (hscale : 0<scale)
    (hr : (p:ℝ)/q ∈ Set.Ioo (0:ℝ) 1)
    (hc : checkCert L T p q scale rows = true) : 1 < familyMaximum ((p:ℝ)/q) := by
  let r : ℝ := (p:ℝ)/q
  obtain ⟨θ,hθ,hg⟩ := exists_angle_gCoeff (show 0<(L:ℝ) by exact_mod_cast hL)
    (show 0<(T:ℝ) by exact_mod_cast hT)
  obtain ⟨N,hN⟩ := DiagonalWitness.degree_sum_gt hL hT hq hscale hc
  let term (j k : ℕ) := 2*‖coeff θ j k‖ * r^(j+k)
  have heq (d : ℕ) (hd : d ∈ Finset.Icc 1 N) (j : ℕ) (hj : j ∈ Finset.range (d+1)) :
      diagTerm L T r d j = term j (d-j) := by
    have hn : j+(d-j)=d := by simp only [Finset.mem_range] at hj; omega
    have hsum : 1 ≤ j+(d-j) := by rw [hn]; exact (Finset.mem_Icc.mp hd).1
    have hp := norm_gCoeff_zero (show 0 < (L:ℝ) by exact_mod_cast hL) j (d-j) hsum (T := (T:ℝ))
    rw [hg,hn] at hp
    unfold diagTerm term
    rw [hn,hp]
  have hb : 1 < ∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), term j k := by
    apply hN.trans_le
    calc
      _ = ∑ d ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range (d+1), term j (d-j) :=
        Finset.sum_congr rfl (fun d hd => Finset.sum_congr rfl (heq d hd))
      _ ≤ _ := diag_sum_le_rect_sum _ (fun j k => by dsimp [term]; positivity [hr.1]) _
  have positive : 1 < phi r θ := by
    by_contra! hn
    have hz : (∑' i, weight (coeff θ) r i) ≤ 1/2 := by unfold phi at hn; linarith
    have hs := phi_summable family_uniform_envelope hr hθ
    have hp := hs.sum_le_tsum (Finset.range (N+1) ×ˢ Finset.range (N+1))
       (fun i _ => weight_nonneg _ hr.1.le _)
    rw [Finset.sum_product] at hp
    have hsum : (∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), term j k) =
        2 * ∑ j ∈ Finset.range (N+1), ∑ k ∈ Finset.range (N+1), weight (coeff θ) r (j,k) := by
      simp [weight,term,Finset.mul_sum,mul_assoc]
    linarith [hsum]
  obtain ⟨η,_,heq,hmax⟩ := family_attains family_uniform_envelope hr
  exact positive.trans_le ((hmax hθ).trans heq.le)

end
end BidiscBohr.Original
