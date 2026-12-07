import FamilyEnvelope
namespace BidiscBohr.Anchor
open Original

noncomputable def layer (r θ : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), 2*weight (coeff θ) r (j,n-j)

theorem grouped {r θ : ℝ} (hr : r ∈ Set.Ioo (0:ℝ) 1) (hθ : θ ∈ angles) :
    HasSum (layer r θ) (phi r θ) := by
  let F (i : ℕ × ℕ) := 2 * weight (coeff θ) r i
  have h : HasSum F (phi r θ) := (phi_summable family_uniform_envelope hr hθ).hasSum.mul_left 2
  have h' := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.2 h
  have hg : HasSum (fun n => ∑ jk ∈ Finset.antidiagonal n, F jk) (phi r θ) := by
    refine h'.sigma fun n => ?_
    change HasSum (fun c : Finset.antidiagonal n => F c.val) (∑ jk ∈ Finset.antidiagonal n, F jk)
    simpa [Finset.sum_coe_sort,Finset.sum_attach] using hasSum_fintype (fun c : Finset.antidiagonal n => F c)
  apply hg.congr_fun
  intro n
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

theorem angular_tail {r θ : ℝ} (hr : 0<r) (hR : r≤5/16) (hθ : θ∈angles) :
    0 ≤ phi r θ - ∑ n ∈ Finset.range 161, layer r θ n ∧
    phi r θ - ∑ n ∈ Finset.range 161, layer r θ n ≤ 1000/(10:ℝ)^80 := by
  let R : ℝ := 5/16
  have hpR : 0≤R := by norm_num [R]
  have hlow (n : ℕ) : 0 ≤ layer r θ n := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (by norm_num) (weight_nonneg _ hr.le _)
  have hbound (n : ℕ) : layer r θ n ≤ 2*((n:ℝ)+1)*R^n := by
    unfold layer
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), 2*R^n := by
        apply Finset.sum_le_sum; intro j hj
        have hh : j+(n-j)=n := by have := Finset.mem_range.mp hj; omega
        rw [weight,hh]
        gcongr
        exact (mul_le_of_le_one_left (pow_nonneg hr.le n) (family_coeff_le_one θ j (n-j))).trans
          (pow_le_pow_left₀ hr.le hR n)
      _ = _ := by simp; ring
  have hgeom (j : ℕ) : 2*(((j+161:ℕ):ℝ)+1)*R^(j+161) ≤ 324*R^161*(1/2:ℝ)^j := by
    induction j with
    | zero => norm_num
    | succ j ih =>
      have he : j.succ+161 = (j+161)+1 := by omega
      rw [he,Nat.cast_add,Nat.cast_one,pow_succ R,pow_succ (1/2:ℝ),←mul_assoc (324*R^161)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right ih (by norm_num : 0≤(1/2:ℝ)))
      have hcoef : 2*((j:ℝ)+163)*R ≤ ((j:ℝ)+162) := by
        dsimp [R]; linarith only [Nat.cast_nonneg (α:=ℝ) j]
      have hmul := mul_le_mul_of_nonneg_right hcoef (pow_nonneg hpR (j+161))
      push_cast
      convert! hmul using 1 <;> ring
  have hs := grouped ⟨hr,by linarith⟩ hθ
  have hgeo := (summable_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).mul_left (324*R^161)
  have hsum := (summable_nat_add_iff 161).mpr hs.summable
  have ht := hsum.tsum_le_tsum (fun j => (hbound (j+161)).trans (hgeom j)) hgeo
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at ht
  have htotal := hs.summable.sum_add_tsum_nat_add 161
  rw [hs.tsum_eq] at htotal
  have htlo : 0 ≤ ∑' j : ℕ, layer r θ (j+161) := tsum_nonneg (fun j => hlow (j+161))
  have hval : (324*R^161)*(1-(1/2:ℝ))⁻¹ ≤ 1000/(10:ℝ)^80 := by norm_num [R]
  constructor <;> linarith only [htotal, htlo, ht, hval]

end BidiscBohr.Anchor
