import RawSwapCore
import OriginalRowWordSound
import FrozenPhaseGoal
import UpwardShift
import RawCubeLink
open scoped BigOperators MatrixOrder ComplexOrder ComplexConjugate
namespace BidiscBohr.Certificate.Frozen
open Bidisc.CoeffGram Bohr135.Sector KernelMatrix
def swap66 (i : Fin 66) : Fin 66 := ⟨swapIndexNat i%66,Nat.mod_lt _ (by decide)⟩
def swap63 (i : Fin 63) : Fin 63 := ⟨(swapModeNat i)%63,Nat.mod_lt _ (by decide)⟩
theorem swap_facts :
    (∀ i : Fin 66, swap66 (swap66 i)=i ∧ (swap66 i).val=swapIndexNat i ∧
      monomial (swap66 i) = ((monomial i).2,(monomial i).1) ∧
      (lowIndex (swap66 i) ↔ lowIndex i) ∧
      successorIndex true (swap66 i)=(successorIndex false i).map swap66) ∧
    (∀ k : Fin 63, swap63 (swap63 k)=k ∧ (swap63 k).val=swapModeNat k ∧ swap66 (hotIndex k)=hotIndex (swap63 k)) := by
  set_option maxRecDepth 200000 in
  set_option maxHeartbeats 0 in decide +kernel

def swap66Equiv : Fin 66 ≃ Fin 66 := ⟨swap66,swap66,fun i => (swap_facts.1 i).1,fun i => (swap_facts.1 i).1⟩
def swap63Equiv : Fin 63 ≃ Fin 63 := ⟨swap63,swap63,fun i => (swap_facts.2 i).1,fun i => (swap_facts.2 i).1⟩

def ZInvariant : Prop :=
    (∀ i j : Fin 66, base (swap66 i) (swap66 j)=base i j) ∧
    (∀ (k : Fin 63) (i j : Fin 66), z (swap63 k) (swap66 i) (swap66 j)=z k i j)

theorem raw_orbit (q : Nat) (a b : Nat → SourceWord)
    (hw : modelRowMatch q a b=true)
    (he : allUpTo (fun i => permuteRowMatch (a i) (b i)) 66=true) (i j : Fin 66) :
    readWord (modelRow q i) j =
    readWord (modelRow (swapModeNat q) (swapIndexNat i)) (swapIndexNat j) := by
  have hs := of_decide_eq_true ((allUpTo_spec _ _).mp hw i i.isLt)
  have hc := of_decide_eq_true ((allUpTo_spec _ _).mp ((allUpTo_spec _ _).mp he i i.isLt) j j.isLt)
  simpa only [hs.1,hs.2] using hc

def RawOrbits := ∀ q : Fin 64, ∀ i j : Fin 66,readWord (modelRow q i) j =
    readWord (modelRow (swapModeNat q) (swapIndexNat i)) (swapIndexNat j)

theorem raw_orbits_invariant (h : RawOrbits) : ZInvariant := by
  constructor
  · intro i j
    have he := h 63 i j
    rw [(swap_facts.1 i).2.1,(swap_facts.1 j).2.1]
    exact he.symm
  · intro k i j
    let q : Fin 64 := ⟨k,by omega⟩
    have he := h q i j
    have hkn : k.val≠63 := by omega
    have hsk : swapModeNat k≠63 := by rw [← (swap_facts.2 k).2.1]; omega
    change readWord (modelRow k i) j = readWord (modelRow (swapModeNat k) (swapIndexNat i)) (swapIndexNat j) at he
    simp only [modelRow,if_neg hkn,if_neg hsk] at he
    rw [←(swap_facts.2 k).2.1,←(swap_facts.1 i).2.1,←(swap_facts.1 j).2.1,z_read,z_read] at he
    exact he.symm

theorem swapRad (i : Fin 66) : packetRad (swap66 i)=packetRad i := by
  unfold packetRad
  rw [(swap_facts.1 i).2.2.1,add_comm]
theorem swap_zero (i : Fin 66) : swap66 i=0 ↔ i=0 := by
  have hz : swap66 0=0 := rfl
  constructor
  · intro h
    rw [←(swap_facts.1 i).1,h,hz]
  · rintro rfl; exact hz
theorem swapBaseColumn (i : Fin 66) : baseColumn packetRad packetB (swap66 i)=baseColumn packetRad packetB i := by
  simp only [baseColumn,swap_zero,(swap_facts.1 i).2.2.2.1,swapRad]
theorem swappedBase (h : ZInvariant) (i j : Fin 66) : matrixBase (swap66 i) (swap66 j)=matrixBase i j := by
  simp only [matrixBase,borderBase,swap_zero,swapBaseColumn,dyadic,h.1]
theorem swappedMode (h : ZInvariant) (k : Fin 63) (i j : Fin 66) :
    matrixMode (swap63 k) (swap66 i) (swap66 j)=matrixMode k i j := by
  unfold matrixMode weighted
  rw [dyadic_mode_border,dyadic_mode_border,←(swap_facts.2 k).2.2,swapRad]
  simp only [Matrix.smul_apply,modeUnweighted,dyadic,h.2]

theorem swappedDual (h : ZInvariant) (u : Fin 66 → ℂ) (i j : Fin 66) :
    frozenDual (fun l => u (swap66 l)) (swap66 i) (swap66 j) = frozenDual u i j := by
  simp only [frozenDual,phaseDual,Matrix.add_apply,swappedBase h,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.conjTranspose_apply]
  congr 1
  rw [←swap63Equiv.sum_comp (fun k : Fin 63 =>
      u (swap66 (hotIndex k)) • matrixMode k (swap66 i) (swap66 j) +
      star (u (swap66 (hotIndex k))) • star (matrixMode k (swap66 j) (swap66 i)))]
  apply Finset.sum_congr rfl
  intro k _
  simp only [swap63Equiv,Equiv.coe_fn_mk,←(swap_facts.2 k).2.2,(swap_facts.1 _).1,swappedMode h]

theorem swappedShift (h : ZInvariant) (u : Fin 66 → ℂ) :
    frozenShift u false=(frozenShift (fun i => u (swap66 i)) true).submatrix swap66 swap66 := by
  ext i j
  simp only [frozenShift,Matrix.submatrix_apply,shiftDual_successor,
    (swap_facts.1 i).2.2.2.2,(swap_facts.1 j).2.2.2.2,swappedDual h]
  cases successorIndex false i <;> cases successorIndex false j <;> simp [swappedDual h]

#print axioms swappedShift
end BidiscBohr.Certificate.Frozen
