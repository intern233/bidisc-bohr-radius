import FiniteAnalytic
import GlobalSchurKernels
import AnalyticGerm
noncomputable section
open Optim.BohrRadius Set
open scoped ComplexConjugate ComplexOrder
namespace Bidisc.FiniteAgler

/-- The two positive global Agler kernels on an arbitrary family of interpolation nodes. -/
theorem global_schur_of_germ {ι : Type*} {f : ℂ × ℂ → ℂ} {a : ℕ → ℕ → ℂ}
    (hf : IsSchur f) (ha : HasBidiscCoefficients f a) (z w : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    ∃ K L : Matrix ι ι ℂ, K.PosSemidef ∧ L.PosSemidef ∧ ∀ i j,
      (1-z i*conj (z j))*K i j + (1-w i*conj (w j))*L i j =
        1-f (z i,w i)*conj (f (z j,w j)) := by
  classical
  apply Bidisc.KernelCompactness.global_of_finite_cone z w (fun i => f (z i,w i)) hz hw
  intro s
  exact finite_schur_of_germ hf ha (fun i : s => hz i) (fun i : s => hw i)

/-- Every holomorphic Schur function on the bidisc admits positive Agler kernels
    on every interpolation family. No germ, kernel, or operator assumptions enter. -/
theorem global_schur {ι : Type*} {f : ℂ × ℂ → ℂ} (hf : IsSchur f) (z w : ι → ℂ)
    (hz : ∀ i, ‖z i‖ < 1) (hw : ∀ i, ‖w i‖ < 1) :
    ∃ K L : Matrix ι ι ℂ, K.PosSemidef ∧ L.PosSemidef ∧ ∀ i j,
      (1-z i*conj (z j))*K i j + (1-w i*conj (w j))*L i j =
        1-f (z i,w i)*conj (f (z j,w j)) := by
  have hopen : IsOpen unitBidisc := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  obtain ⟨a,ha⟩ := exists_bidisc_coefficients (hf.1.analyticAt (hopen.mem_nhds (by simp [unitBidisc])))
  exact global_schur_of_germ hf ha z w hz hw

#print axioms global_schur
end Bidisc.FiniteAgler
