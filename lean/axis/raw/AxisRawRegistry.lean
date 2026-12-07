import AxisRegistryBlock00
import AxisRegistryBlock01
import AxisRegistryBlock02
import AxisRegistryBlock03
import AxisRegistryBlock04
import AxisRegistryBlock05
import AxisRegistryBlock06
import AxisRegistryBlock07
import AxisRegistryBlock08
import AxisRegistryBlock09
import AxisRegistryBlock10
import AxisRegistryBlock11
import AxisRegistryBlock12
import AxisRegistryBlock13
import AxisRegistryBlock14
import AxisRegistryBlock15
import AxisRegistryBlock16
import AxisRegistryBlock17
import AxisRegistryBlock18
import AxisRegistryBlock19
import AxisRegistryBlock20
import AxisRegistryBlock21
import AxisRegistryBlock22
import AxisRegistryBlock23
import AxisRegistryBlock24
import AxisRegistryBlock25
import AxisRegistryBlock26
import AxisRegistryBlock27
import AxisRegistryBlock28
import AxisRegistryBlock29
import AxisRegistryBlock30
import AxisRegistryBlock31
import AxisRegistryBlock32
import AxisRegistryBlock33
set_option maxRecDepth 100000
namespace Bohr135.Axis.Raw
def registry : List VerifiedEntry := Batch00.block ++ Batch01.block ++ Batch02.block ++ Batch03.block ++ Batch04.block ++ Batch05.block ++ Batch06.block ++ Batch07.block ++ Batch08.block ++ Batch09.block ++ Batch10.block ++ Batch11.block ++ Batch12.block ++ Batch13.block ++ Batch14.block ++ Batch15.block ++ Batch16.block ++ Batch17.block ++ Batch18.block ++ Batch19.block ++ Batch20.block ++ Batch21.block ++ Batch22.block ++ Batch23.block ++ Batch24.block ++ Batch25.block ++ Batch26.block ++ Batch27.block ++ Batch28.block ++ Batch29.block ++ Batch30.block ++ Batch31.block ++ Batch32.block ++ Batch33.block
theorem registry_size : registry.length=679 := rfl
def entryAt (i : Nat) : Entry := (registry[i]?.map Subtype.val).getD default
theorem verified_entryAt (i : Nat) (hi : i<679) : (entryAt i).Verified := by
  have hin : i<registry.length := registry_size ▸ hi
  simpa [entryAt,List.getElem?_eq_getElem hin] using (registry[i]'hin).property
end Bohr135.Axis.Raw
