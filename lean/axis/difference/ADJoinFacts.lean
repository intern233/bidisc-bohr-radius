import ADIndexed
import ADRawClass
import ADMirror
namespace Bohr135.Axis.Difference
open BidiscBohr SC Raw.Difference
def project (e : DRow) : Row := ⟨e.lo,e.hi,e.gap,e.angle,e.matrix,e.nonlinear⟩

def RowBound (r : Row) : Prop := 0<r.angle → ∀ {x ρ : ℝ}, (Input.parameter r).Inside x → 0≤x →
    (lowerRadius:ℝ)≤ρ ∧ ρ≤(upperRadius:ℝ) →
    discrepancy (2*Real.arctan x) referenceAngle ρ ≤ ((toQ r.matrix:ℚ):ℝ)

theorem record_D (a : CertifiedRow) : RowBound (project a.val) := by
  intro h x ρ hx h0 hρ
  obtain ⟨g,w,hg,hw,hn⟩ := a.property (fun {_} => half_moments) h
  exact row_D_of_checked (r:=project a.val) (w:=w) (G:=g)
    (Input.from_raw _ g hg) hw hn hx h0 hρ

theorem members_D {cs : List CertifiedRow} {rs : List Row}
    (h : cs.map (fun c => project c.val)=rs) {r : Row} (hm : r∈rs) : RowBound r := by
  rw [←h] at hm
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
  exact record_D a

theorem verified_row_registry (cs : List CertifiedRow) (he : cs.map (fun a => project a.val)=rows)
    (i : ℕ) (hi : i<679) : RowDifference i := by
  have hin : i<rows.length := count ▸ hi
  have hm : Input.rowAt i ∈ rows := by
    simp only [Input.rowAt,List.getElem?_eq_getElem hin,Option.getD_some]
    exact List.getElem_mem hin
  exact members_D (rs:=rows) (r:=Input.rowAt i) he hm
#print axioms verified_row_registry
end Bohr135.Axis.Difference
