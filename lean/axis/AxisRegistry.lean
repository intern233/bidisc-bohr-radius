import AxisRawRegistry
import AxisIndexed
import AxisRawLink

namespace Bohr135.Axis.Input
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

def gridAt (i : ℕ) : Grid := (Raw.entryAt i).grid
def statsAt (i : ℕ) : Raw.LayerStats := (Raw.entryAt i).stats
def rowProjection (e : Raw.Entry) : Row :=
  ⟨e.lo,e.hi,e.gapLo,e.angleLo,e.matrixHi,e.nonlinearHi⟩

-- Both independently stored enumerations must agree on all 6 integer endpoints.
private theorem identical_rows : Raw.registry.map (fun a => rowProjection a.val)=rows := rfl

private theorem projecting (i : ℕ) (hi : i<679) : rowProjection (Raw.entryAt i)=rowAt i := by
  have h : i<Raw.registry.length := Raw.registry_size ▸ hi
  unfold rowAt Raw.entryAt
  rw [←identical_rows,List.getElem?_map,List.getElem?_eq_getElem h]
  rfl

theorem verified_gridAt (i : ℕ) (hi : i<679) : Valid (rowAt i) (gridAt i) := by
  rw [←projecting i hi]
  exact from_raw _ _ (Raw.verified_entryAt i hi).1

theorem verified_statsAt (i : ℕ) (hi : i<679) :
    Raw.checkStats (rowOf (rowAt i)) (gridAt i) (statsAt i) := by
  rw [←projecting i hi]
  exact (Raw.verified_entryAt i hi).2.1

theorem verified_gapAt (i : ℕ) (hi : i<679) : ((rowAt i).gap:ℤ)≤Raw.gap Raw.refStats (statsAt i) := by
  rw [←projecting i hi]
  exact (Raw.verified_entryAt i hi).2.2.1

theorem verified_errorAt (i : ℕ) (hi : i<679) (hh : 0<(rowAt i).angle) :
    Raw.nonlinear (statsAt i)≤((rowAt i).nonlinear:ℤ) := by
  rw [←projecting i hi] at hh ⊢
  exact (Raw.verified_entryAt i hi).2.2.2 hh

#print axioms verified_gridAt
#print axioms verified_errorAt
end Bohr135.Axis.Input
