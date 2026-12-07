import ADBlock00
import ADBlock01
import ADBlock02
import ADBlock03
import ADBlock04
import ADBlock05
import ADBlock06
import ADBlock07
import ADBlock08
import ADBlock09
import ADBlock10
import ADBlock11
import ADBlock12
import ADBlock13
import ADBlock14
import ADBlock15
import ADBlock16
import ADBlock17
import ADBlock18
import ADBlock19
import ADBlock20
import ADBlock21
import ADBlock22
import ADBlock23
import ADBlock24
import ADBlock25
import ADBlock26
import ADBlock27
import ADBlock28
import ADBlock29
import ADBlock30
import ADBlock31
import ADBlock32
import ADBlock33
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw.Difference
def registry : List CertifiedRow :=
  DBlock00.rows ++ DBlock01.rows ++ DBlock02.rows ++ DBlock03.rows ++ DBlock04.rows ++ DBlock05.rows ++ DBlock06.rows ++ DBlock07.rows ++ DBlock08.rows ++ DBlock09.rows ++ DBlock10.rows ++ DBlock11.rows ++ DBlock12.rows ++ DBlock13.rows ++ DBlock14.rows ++ DBlock15.rows ++ DBlock16.rows ++ DBlock17.rows ++ DBlock18.rows ++ DBlock19.rows ++ DBlock20.rows ++ DBlock21.rows ++ DBlock22.rows ++ DBlock23.rows ++ DBlock24.rows ++ DBlock25.rows ++ DBlock26.rows ++ DBlock27.rows ++ DBlock28.rows ++ DBlock29.rows ++ DBlock30.rows ++ DBlock31.rows ++ DBlock32.rows ++ DBlock33.rows
theorem registry_size : registry.length=679 := rfl
def recordAt (i : Nat) : DRow := (registry[i]?.map Subtype.val).getD default
theorem record_verified (i : Nat) (hi : i<679) : (recordAt i).Verified := by
  have hin : i<registry.length := registry_size ▸ hi
  simpa [recordAt,List.getElem?_eq_getElem hin] using (registry[i]'hin).property
end Bohr135.Axis.Raw.Difference
