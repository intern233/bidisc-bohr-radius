import CompactKernels
import KernelBounds

open scoped ComplexConjugate ComplexOrder
open Matrix Bidisc.FiniteAgler
namespace Bidisc.KernelCompactness
noncomputable section
variable {ι : Type*}

/-- Finite Agler cones on the open bidisc determine a pair of globally
positive scalar kernels on an arbitrary interpolation domain. -/
theorem global_of_finite_cone (z w f : ι → ℂ) (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1)
    (hf : ∀ s : Finset ι,
      rankOne (1 : s → ℂ) - rankOne (fun i : s => f i) ∈
        cone (fun i : s => z i) (fun i : s => w i)) :
    ∃ K L : Matrix ι ι ℂ, K.PosSemidef ∧ L.PosSemidef ∧ ∀ i j,
      (1-z i * conj (z j))*K i j + (1-w i * conj (w j))*L i j = 1-f i*conj (f j) := by
  classical
  let cap (p : ι × ι) := entryCap z w p.1 + entryCap z w p.2
  obtain ⟨K,L,hK,hL,_,he⟩ := glue_bounded (coordWeight z) (coordWeight w) (coordWeight f) cap
    (fun p => add_nonneg (entryCap_nonneg hz hw _) (entryCap_nonneg hz hw _))
    (fun s => by
      obtain ⟨P,hp,heq⟩ := hf s
      have hc (i j : s) :
        coordWeight z i j * P.1 i j + coordWeight w i j * P.2 i j = coordWeight f i j := by
        have eq := congrFun (congrFun heq i) j
        change coordWeight z i j * P.1 i j + coordWeight w i j * P.2 i j =
          1 * conj (1:ℂ) - f i * conj (f j) at eq
        simpa [coordWeight] using eq
      exact ⟨P.1,P.2,hp.1,hp.2,
        schur_entry_bound (z:=fun i : s => z i) (w:=fun i : s => w i)
          (f:=fun i : s => f i) (fun i => hz i) (fun i => hw i)
          hp.1 hp.2 (fun i => hc i i),hc⟩)
  exact ⟨K,L,hK,hL,he⟩

#print axioms global_of_finite_cone
end
end Bidisc.KernelCompactness
