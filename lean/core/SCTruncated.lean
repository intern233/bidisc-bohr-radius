import SCMatrixError
namespace BidiscBohr.SC
open TorusCertificate
open scoped ComplexOrder
noncomputable section

def mixedChannel (ch : ℕ) (z w : ℂ) : ℝ :=
 ((((modes ch).drop 92).map fun m => expression m z w).sum:ℝ)/(2*G)
def mixedSymbol (z w : ℂ) : M := channelMatrix (fun i => mixedChannel i z w)
def trueChannel (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (ch : ℕ) (z w : ℂ) : ℝ :=
 fourier (fun j k => trueWeights A r j k ch) (zr z w) (zi z w)
def truncatedSymbol (A : ℕ → ℕ → ℕ → ℕ → ℂ) (r : ℝ) (z w : ℂ) : M :=
 channelMatrix (fun i => trueChannel A r i z w)

theorem mixed_frequencies (ch : Fin 4) :
    ((modes ch).drop 92).map (fun m => (m.j,m.k,m.neg)) =
      [(1,1,true),(1,2,true),(2,1,true),(2,2,true)] := by
  exact (by decide +kernel : ∀ i : Fin 4, ((modes i).drop 92).map (fun m => (m.j,m.k,m.neg)) =
    [(1,1,true),(1,2,true),(2,1,true),(2,2,true)]) ch

theorem correction_identity (ch : Fin 4) (z w : ℂ) :
    correction ch z w = mixedChannel ch z w - (if ch.val<2 then 54/1000 else 0) := by
  have first : (modes ch).take 1 = [⟨0,0,false,(if ch.val<2 then -1080000 else 0),0⟩] := by
    exact (by decide +kernel : ∀ i : Fin 4, (modes i).take 1 =
      [⟨0,0,false,(if i.val<2 then -1080000 else 0),0⟩]) ch
  simp only [correction,mixedChannel,List.map_append,List.sum_append,first,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,add_zero,expression,pow_zero,Bool.false_eq_true,if_false,mul_one,Complex.one_re,
    Int.cast_zero,zero_mul,mul_one,add_zero,add_div]
  split <;> norm_num [G] <;> ring

theorem truncated_lift_psd (r : ℝ) (z w : ℂ)
    (hr : (L:ℝ)/(K:ℝ)≤r ∧ r≤(U:ℝ)/(K:ℝ)) (hz : ‖z‖=1) (hw : ‖w‖=1) :
    ((truncatedSymbol rawProduct r z w + mixedSymbol z w) -
      (53919/1000000:ℝ) • (1:M)).PosSemidef := by
  have corr (i : Fin 4) : trueShifted rawProduct r i z w =
      mixedChannel i z w - (if i.val<2 then 54/1000 else 0) + trueChannel rawProduct r i z w := by
    exact congrArg (· + _) (correction_identity i z w)
  have h0 := corr 0; have h1 := corr 1; have h2 := corr 2; have h3 := corr 3
  norm_num at h0 h1 h2 h3
  convert true_shifted_psd r z w hr hz hw using 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [truncatedSymbol,mixedSymbol,channelMatrix,realHerm,h0,h1,h2,h3,Complex.real_smul] <;> ring

#print axioms truncated_lift_psd
end
end BidiscBohr.SC
