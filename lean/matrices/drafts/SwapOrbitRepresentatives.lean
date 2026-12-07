import SwapFrozenShift
namespace BidiscBohr.Certificate.Frozen
def swap64 (k : Fin 64) : Fin 64 := ⟨swapModeNat k%64,Nat.mod_lt _ (by decide)⟩
theorem swap64_spec : ∀ k,swap64 (swap64 k)=k ∧ (swap64 k).val=swapModeNat k := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

def OrbitAt (q : Fin 64) := ∀ i j : Fin 66,readWord (modelRow q i) j =
    readWord (modelRow (swap64 q) (swap66 i)) (swap66 j)

theorem orbit_reverse (q : Fin 64) (h : OrbitAt (swap64 q)) : OrbitAt q := by
  intro i j
  have he := (h (swap66 i) (swap66 j)).symm
  simpa only [(swap64_spec q).1,(swap_facts.1 _).1] using he

theorem from_representatives (hh : ∀ q : Fin 64,q≤swap64 q → OrbitAt q) : ZInvariant := by
  apply raw_orbits_invariant
  intro q i j
  have h : OrbitAt q := by
    by_cases hs : q≤swap64 q
    · exact hh q hs
    · apply orbit_reverse
      apply hh
      rw [(swap64_spec q).1]
      exact (le_of_not_ge hs)
  simpa only [(swap64_spec q).2,(swap_facts.1 _).2.1] using h i j

theorem orbit_of_words (q : Fin 64) (a b : Nat → SourceWord)
    (hw : modelRowMatch q a b=true) (he : KernelMatrix.allUpTo (fun i => permuteRowMatch (a i) (b i)) 66=true) :
    OrbitAt q := by
  intro i j
  simpa only [(swap64_spec q).2,(swap_facts.1 _).2.1] using raw_orbit q a b hw he i j
end BidiscBohr.Certificate.Frozen
