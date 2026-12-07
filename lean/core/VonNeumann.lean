import FourierBound
import AndoDilation

/-! The polynomial von Neumann inequality for two commuting contractions. -/
noncomputable section
namespace Bidisc.Proof
open Finset Bidisc.FourierBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The cost of deleting a fixed-width boundary from a growing square tends
to zero. This elementary form needs no convergence assumptions. -/
private theorem remove_boundary (p q d : ℝ) (hp : 0 ≤ p) (hd : 0 ≤ d)
    (h : ∀ n : ℕ, 0 < n → (n : ℝ)^2 * q ≤ ((n : ℝ)+d)^2 * p) : q ≤ p := by
  by_contra! hq
  obtain ⟨n, hn⟩ := exists_nat_gt ((2*d+d^2)*p/(q-p) + 1)
  have hpos : 0 < q-p := by linarith
  have hp' : 0 ≤ (2*d+d^2)*p/(q-p) := by positivity
  have hn' : (1 : ℝ) < n := by linarith
  have hn0 : 0 < n := by exact_mod_cast (lt_trans zero_lt_one hn')
  have hl : (2*d+d^2)*p < (n : ℝ)*(q-p) := (div_lt_iff₀ hpos).mp (by linarith)
  have ht := h n hn0
  have he : d^2*p ≤ (n : ℝ)*(d^2*p) := le_mul_of_one_le_left (by positivity) hn'.le
  nlinarith [mul_lt_mul_of_pos_left hl (lt_trans zero_lt_one hn')]

/-- A bivariate polynomial applied to commuting isometries satisfies the
bidisc sup-norm bound. The finite group used in the proof is the square
cyclic grid `ZMod (n+d) × ZMod (n+d)`. -/
theorem von_neumann_pair_isometries (S T : E →ₗᵢ[ℂ] E) (hst : Commute S T)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
        ‖∑ i ∈ s, c i * (z ^ i.1 * w ^ i.2)‖ ≤ M) (x : E) :
    ‖∑ i ∈ s, c i • ((S ^ i.1) ((T ^ i.2) x))‖ ≤ M * ‖x‖ := by
  classical
  let d := s.sup fun y => max y.1 y.2
  let v : E := ∑ i ∈ s, c i • ((S^i.1) ((T^i.2) x))
  have inequality (n : ℕ) (hn : 0 < n) :
      (n : ℝ)^2 * ‖v‖^2 ≤ ((n : ℝ)+(d:ℝ))^2 * (M^2 * ‖x‖^2) := by
    let N := n + d
    have hN : 0 < N := by dsimp [N]; omega
    let _ : NeZero N := ⟨hN.ne'⟩
    let G := ZMod N × ZMod N
    let a (i : ℕ × ℕ) : G := ((i.1 : ZMod N),(i.2 : ZMod N))
    let f (g : G) : E := (S ^ g.1.val) ((T ^ g.2.val) x)
    let embed (p : Fin n × Fin n) : G := ((p.1.val : ZMod N),(p.2.val : ZMod N))
    have small (j : Fin n) : j.val < N := lt_of_lt_of_le j.isLt (by dsimp [N]; omega)
    have hinj : Function.Injective embed := by
      intro p q h
      apply Prod.ext <;> apply Fin.ext
      · simpa only [embed,ZMod.val_natCast_of_lt (small p.1), ZMod.val_natCast_of_lt (small q.1)] using congrArg (fun g : G => g.1.val) h
      · simpa only [embed,ZMod.val_natCast_of_lt (small p.2), ZMod.val_natCast_of_lt (small q.2)] using congrArg (fun g : G => g.2.val) h
    have hmul (χ : AddChar G ℂ) : ‖∑ i ∈ s, c i * χ (-a i)‖ ≤ M := by
      have hc (i : ℕ × ℕ) : -a i = i.1 • ((-1,0):G) + i.2 • ((0,-1):G) := by
        ext <;> simp [a, nsmul_eq_mul] <;> rfl
      simp_rw [hc, AddChar.map_add_eq_mul, AddChar.map_nsmul_eq_pow]
      exact hb _ _ (χ.norm_apply _) (χ.norm_apply _)
    let weight (g : G) := ‖∑ i ∈ s, c i • f (g + a i)‖ ^ 2
    have htotal := convolution_bound s c a M hmul f
    change ∑ g, weight g ≤ _ at htotal
    have hfd (g : G) : ‖f g‖ = ‖x‖ := by simp [f]
    have hinterior (p : Fin n × Fin n) : weight (embed p) = ‖v‖ ^ 2 := by
      have translate (i : ℕ × ℕ) (hi : i ∈ s) : f (embed p + a i) =
          (S ^ p.1.val) ((T ^ p.2.val) ((S ^ i.1) ((T ^ i.2) x))) := by
        have hdi : max i.1 i.2 ≤ d := Finset.le_sup (f := fun y : ℕ × ℕ => max y.1 y.2) hi
        have h1 : p.1.val+i.1 < N := by dsimp [N]; have := p.1.isLt; omega
        have h2 : p.2.val+i.2 < N := by dsimp [N]; have := p.2.isLt; omega
        change (S ^ ((p.1.val : ZMod N) + (i.1 : ZMod N)).val) ((T ^ ((p.2.val : ZMod N) + (i.2 : ZMod N)).val) x) = _
        simp only [← Nat.cast_add,
          ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2, pow_add, LinearIsometry.coe_mul,
          Function.comp_apply]
        exact congrArg (S ^ p.1.val) (DFunLike.congr_fun (hst.pow_pow i.1 p.2.val).eq ((T ^ i.2) x))
      have eq : (∑ i ∈ s, c i • f (embed p + a i)) = (S ^ p.1.val) ((T ^ p.2.val) v) := by
        simp only [v, map_sum, map_smul]
        exact sum_congr rfl fun i hi => congrArg (c i • ·) (translate i hi)
      simp [weight,eq]
    have hsub : ∑ p : Fin n × Fin n, weight (embed p) ≤ ∑ g : G, weight g := by
      let e : (Fin n × Fin n) ↪ G := ⟨embed,hinj⟩
      have h' := sum_le_univ_sum_of_nonneg (s := Finset.univ.map e) (f := weight)
        (fun g => sq_nonneg _)
      simpa [e] using h'
    have ht := hsub.trans htotal
    dsimp only [G] at ht
    simp only [hinterior,hfd,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,ZMod.card,
      nsmul_eq_mul,N,Nat.cast_mul,Nat.cast_add] at ht
    convert ht using 1 <;> try ring
    exact LE.ext rfl
  have r := remove_boundary (M^2 * ‖x‖^2) (‖v‖^2) (d:ℝ) (by positivity) (by positivity) inequality
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  simpa only [mul_pow] using r

/-- Andô's scalar polynomial inequality for every pair of commuting contractions
on a complex Hilbert space. No spectral theorem for two operators is assumed. -/
theorem von_neumann_pair_contractions [CompleteSpace E]
    (S T : E →L[ℂ] E) (hs : ‖S‖ ≤ 1) (ht : ‖T‖ ≤ 1) (hst : Commute S T)
    (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (M : ℝ)
    (hM : 0 ≤ M) (hb : ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ = 1 →
      ‖∑ i ∈ s, c i * (z ^ i.1 * w ^ i.2)‖ ≤ M) (x : E) :
    ‖∑ i ∈ s, c i • ((S ^ i.1) ((T ^ i.2) x))‖ ≤ M * ‖x‖ := by
  obtain ⟨V₁, V₂, hc, _, _, hpow⟩ := ando_commuting_isometric_dilation S T hs ht hst
  let j : AndoShift.State E (AndoShift.Pair E) := WithLp.toLp 2 (x,0)
  have hc' : Commute V₁ V₂ := by ext y; exact hc y
  let v := ∑ i ∈ s, c i • ((V₁ ^ i.1) ((V₂ ^ i.2) j))
  have hv := von_neumann_pair_isometries V₁ V₂ hc' s c M hM hb j
  have hhead (i : ℕ × ℕ) : ((V₁ ^ i.1) ((V₂ ^ i.2) j)).fst =
      (S ^ i.1) ((T ^ i.2) x) := by
    simpa only [LinearIsometry.coe_pow, FunLike.coe_pow_eq_iterate] using hpow i.1 i.2 x
  have head : v.fst = ∑ i ∈ s, c i • ((S ^ i.1) ((T ^ i.2) x)) := by
    change (WithLp.fstL 2 ℂ _ _) v = _
    simp only [v, map_sum, map_smul, WithLp.fstL_apply, hhead]
  rw [← head]
  calc
    ‖v.fst‖ ≤ ‖v‖ := WithLp.norm_fst_le E v
    _ ≤ M * ‖j‖ := hv
    _ = M * ‖x‖ := by rw [show ‖j‖ = ‖x‖ from WithLp.norm_toLp_fst 2 _ _ _]

end Bidisc.Proof
#print axioms Bidisc.Proof.von_neumann_pair_isometries

#print axioms Bidisc.Proof.von_neumann_pair_contractions
