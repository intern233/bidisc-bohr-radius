import Sector10to11Checks0
import Sector10to11Checks1
import Sector10to11Checks2
import Sector10to11Checks3
namespace Bohr135.Sector.Sector10to11
open BidiscBohr.RawSector
theorem actualChecks : ∀ h : Fin 41, controlSum data h ≤ (99989/100000:ℚ) := by
  intro h
  fin_cases h
  · exact v0
  · exact v1
  · exact v2
  · exact v3
  · exact v4
  · exact v5
  · exact v6
  · exact v7
  · exact v8
  · exact v9
  · exact v10
  · exact v11
  · exact v12
  · exact v13
  · exact v14
  · exact v15
  · exact v16
  · exact v17
  · exact v18
  · exact v19
  · exact v20
  · exact v21
  · exact v22
  · exact v23
  · exact v24
  · exact v25
  · exact v26
  · exact v27
  · exact v28
  · exact v29
  · exact v30
  · exact v31
  · exact v32
  · exact v33
  · exact v34
  · exact v35
  · exact v36
  · exact v37
  · exact v38
  · exact v39
  · exact v40
theorem rawVerified : RawBounds data := fun h => (actualChecks h).trans (by norm_num [cap])
end Bohr135.Sector.Sector10to11
