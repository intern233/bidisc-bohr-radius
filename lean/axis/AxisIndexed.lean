import AxisData
import AxisInput
namespace Bohr135.Axis.Input
def rowAt (i : ℕ) : Row := rows[i]?.getD ⟨0,0,0,0,0,0⟩

theorem indexed_cover (x : ℝ) (hx : 0≤x) (hy : x≤1) : ∃ i<679,
    (parameter (rowAt i)).Inside x ∧ Good (rowAt i) := by
  obtain ⟨r,hr,hlo,hhi,hgood⟩ := terminal_cover x hx hy
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hr
  have hh : rowAt i=r := by simpa [rowAt,List.getElem?_eq_getElem hi] using he
  refine ⟨i,count ▸ hi,?_⟩
  rw [hh]
  exact ⟨⟨by simpa [parameter,Fixed.S,scale] using hlo,by simpa [parameter,Fixed.S,scale] using hhi⟩,hgood⟩

#print axioms indexed_cover
end Bohr135.Axis.Input
