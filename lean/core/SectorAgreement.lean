import SectorAngles
import SectorRecurrence
import C59PairBridge

namespace Bohr135.Sector
open BidiscBohr BidiscBohr.Original

theorem numEval_eq_original {θ u v : ℝ} {a b : ℕ} {P : Packet}
    (hθ : θ ∈ angles) (hp : Verified a b P) (hc : Chart (halfAngle θ) a b u v)
    (i : Term) (hn : i.1.val ≠ 0) :
    numEval P u v i = (baseEval P u v : ℂ)*2*coeff θ (J i) (K i) := by
  obtain ⟨hcos,hsin⟩ := chart_parameters hθ hc
  change evalInt 2 (C a b) u v / evalInt 2 (D a b) u v = Real.cos θ at hcos
  change evalInt 2 (S a b) u v / evalInt 2 (D a b) u v = Real.sin θ at hsin
  have hm := eval_model hp hc.2.2.1 i hn
  dsimp only at hm
  rw [hcos,hsin,polarModelCoeff_eq_original] at hm
  exact hm

#print axioms numEval_eq_original
end Bohr135.Sector
