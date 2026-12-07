import TorusControlBounds
import AllTorusCells
import TorusRawBridge
import TorusRectangle
import TorusCover
open scoped ComplexOrder
open BidiscBohr.ChartNumerics
namespace BidiscBohr.TorusCertificate
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem atom_bounds : ∀ l a b : Fin 4, (atomsFor l a b).all atomOK=true ∧ (atomsFor l a b).length≤384 := by decide +kernel
private theorem abs_from_raw {v : ℤ} (h : Int.natAbs v≤2^130) : |v|≤2^130 := by
  have h₁ := Int.ofNat_le.mpr h
  simpa only [Int.ofNat_eq_natCast,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using h₁
private theorem chart00 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^0*orbit 0 32 u v) (Complex.I^0*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 0 i j) 0 0 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 0)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link00.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 0 0 Full.big Full.small := by
    fin_cases l
    · exact Link00.eq0
    · exact Link00.eq1
    · exact Link00.eq2
    · exact Link00.eq3
  have H := raw_sound l 0 0 Full.digit Full.digit Full.big Full.small (Link00.entry l) (atom_bounds l 0 0).1 (atom_bounds l 0 0).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link00.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart01 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^0*orbit 0 32 u v) (Complex.I^1*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 1 i j) 0 1 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 1)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link01.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 0 1 Full.big Full.small := by
    fin_cases l
    · exact Link01.eq0
    · exact Link01.eq1
    · exact Link01.eq2
    · exact Link01.eq3
  have H := raw_sound l 0 1 Full.digit Full.digit Full.big Full.small (Link01.entry l) (atom_bounds l 0 1).1 (atom_bounds l 0 1).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link01.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart02 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^0*orbit 0 32 u v) (Complex.I^2*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 2 i j) 0 2 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 2)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link02.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 0 2 Full.big Full.small := by
    fin_cases l
    · exact Link02.eq0
    · exact Link02.eq1
    · exact Link02.eq2
    · exact Link02.eq3
  have H := raw_sound l 0 2 Full.digit Full.digit Full.big Full.small (Link02.entry l) (atom_bounds l 0 2).1 (atom_bounds l 0 2).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link02.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart03 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^0*orbit 0 32 u v) (Complex.I^3*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 3 i j) 0 3 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 3)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link03.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 0 3 Full.big Full.small := by
    fin_cases l
    · exact Link03.eq0
    · exact Link03.eq1
    · exact Link03.eq2
    · exact Link03.eq3
  have H := raw_sound l 0 3 Full.digit Full.digit Full.big Full.small (Link03.entry l) (atom_bounds l 0 3).1 (atom_bounds l 0 3).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link03.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart04 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^1*orbit 0 32 u v) (Complex.I^0*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 4 i j) 1 0 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 4)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link04.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 1 0 Full.big Full.small := by
    fin_cases l
    · exact Link04.eq0
    · exact Link04.eq1
    · exact Link04.eq2
    · exact Link04.eq3
  have H := raw_sound l 1 0 Full.digit Full.digit Full.big Full.small (Link04.entry l) (atom_bounds l 1 0).1 (atom_bounds l 1 0).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link04.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart05 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^1*orbit 0 32 u v) (Complex.I^1*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 5 i j) 1 1 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 5)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link05.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 1 1 Full.big Full.small := by
    fin_cases l
    · exact Link05.eq0
    · exact Link05.eq1
    · exact Link05.eq2
    · exact Link05.eq3
  have H := raw_sound l 1 1 Full.digit Full.digit Full.big Full.small (Link05.entry l) (atom_bounds l 1 1).1 (atom_bounds l 1 1).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link05.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart06 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^1*orbit 0 32 u v) (Complex.I^2*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 6 i j) 1 2 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 6)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link06.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 1 2 Full.big Full.small := by
    fin_cases l
    · exact Link06.eq0
    · exact Link06.eq1
    · exact Link06.eq2
    · exact Link06.eq3
  have H := raw_sound l 1 2 Full.digit Full.digit Full.big Full.small (Link06.entry l) (atom_bounds l 1 2).1 (atom_bounds l 1 2).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link06.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart07 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^1*orbit 0 32 u v) (Complex.I^3*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 7 i j) 1 3 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 7)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link07.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 1 3 Full.big Full.small := by
    fin_cases l
    · exact Link07.eq0
    · exact Link07.eq1
    · exact Link07.eq2
    · exact Link07.eq3
  have H := raw_sound l 1 3 Full.digit Full.digit Full.big Full.small (Link07.entry l) (atom_bounds l 1 3).1 (atom_bounds l 1 3).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link07.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart08 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 0 32 u v) (Complex.I^0*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 8 i j) 2 0 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 8)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link08.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 0 Full.big Full.small := by
    fin_cases l
    · exact Link08.eq0
    · exact Link08.eq1
    · exact Link08.eq2
    · exact Link08.eq3
  have H := raw_sound l 2 0 Full.digit Full.digit Full.big Full.small (Link08.entry l) (atom_bounds l 2 0).1 (atom_bounds l 2 0).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link08.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart09 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 0 32 u v) (Complex.I^1*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 9 i j) 2 1 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 9)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link09.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 1 Full.big Full.small := by
    fin_cases l
    · exact Link09.eq0
    · exact Link09.eq1
    · exact Link09.eq2
    · exact Link09.eq3
  have H := raw_sound l 2 1 Full.digit Full.digit Full.big Full.small (Link09.entry l) (atom_bounds l 2 1).1 (atom_bounds l 2 1).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link09.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart10 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 0 16 u v) (Complex.I^2*orbit 0 16 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 10 i j) 2 2 (from_verified _ _ _ Left.start Left.step) (from_verified _ _ _ Left.start Left.step) hu hv hx hy huv hxy (all_controls 10)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link10.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 2 Left.big Left.small := by
    fin_cases l
    · exact Link10.eq0
    · exact Link10.eq1
    · exact Link10.eq2
    · exact Link10.eq3
  have H := raw_sound l 2 2 Left.digit Left.digit Left.big Left.small (Link10.entry l) (atom_bounds l 2 2).1 (atom_bounds l 2 2).2 (raw_bound _ Left.bounded) (raw_bound _ Left.bounded) (fun i j => abs_from_raw (Link10.bounded l i j)) (fun s => (Left.scales s).1) (fun s => (Left.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart11 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 0 16 u v) (Complex.I^2*orbit 16 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 11 i j) 2 2 (from_verified _ _ _ Left.start Left.step) (from_verified _ _ _ Right.start Right.step) hu hv hx hy huv hxy (all_controls 11)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link11.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 2 Left.big Right.small := by
    fin_cases l
    · exact Link11.eq0
    · exact Link11.eq1
    · exact Link11.eq2
    · exact Link11.eq3
  have H := raw_sound l 2 2 Left.digit Right.digit Left.big Right.small (Link11.entry l) (atom_bounds l 2 2).1 (atom_bounds l 2 2).2 (raw_bound _ Left.bounded) (raw_bound _ Right.bounded) (fun i j => abs_from_raw (Link11.bounded l i j)) (fun s => (Left.scales s).1) (fun s => (Right.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart12 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 16 32 u v) (Complex.I^2*orbit 0 16 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 12 i j) 2 2 (from_verified _ _ _ Right.start Right.step) (from_verified _ _ _ Left.start Left.step) hu hv hx hy huv hxy (all_controls 12)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link12.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 2 Right.big Left.small := by
    fin_cases l
    · exact Link12.eq0
    · exact Link12.eq1
    · exact Link12.eq2
    · exact Link12.eq3
  have H := raw_sound l 2 2 Right.digit Left.digit Right.big Left.small (Link12.entry l) (atom_bounds l 2 2).1 (atom_bounds l 2 2).2 (raw_bound _ Right.bounded) (raw_bound _ Left.bounded) (fun i j => abs_from_raw (Link12.bounded l i j)) (fun s => (Right.scales s).1) (fun s => (Left.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart13 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 16 32 u v) (Complex.I^2*orbit 16 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 13 i j) 2 2 (from_verified _ _ _ Right.start Right.step) (from_verified _ _ _ Right.start Right.step) hu hv hx hy huv hxy (all_controls 13)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link13.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 2 Right.big Right.small := by
    fin_cases l
    · exact Link13.eq0
    · exact Link13.eq1
    · exact Link13.eq2
    · exact Link13.eq3
  have H := raw_sound l 2 2 Right.digit Right.digit Right.big Right.small (Link13.entry l) (atom_bounds l 2 2).1 (atom_bounds l 2 2).2 (raw_bound _ Right.bounded) (raw_bound _ Right.bounded) (fun i j => abs_from_raw (Link13.bounded l i j)) (fun s => (Right.scales s).1) (fun s => (Right.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart14 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^2*orbit 0 32 u v) (Complex.I^3*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 14 i j) 2 3 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 14)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link14.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 2 3 Full.big Full.small := by
    fin_cases l
    · exact Link14.eq0
    · exact Link14.eq1
    · exact Link14.eq2
    · exact Link14.eq3
  have H := raw_sound l 2 3 Full.digit Full.digit Full.big Full.small (Link14.entry l) (atom_bounds l 2 3).1 (atom_bounds l 2 3).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link14.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart15 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^3*orbit 0 32 u v) (Complex.I^0*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 15 i j) 3 0 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 15)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link15.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 3 0 Full.big Full.small := by
    fin_cases l
    · exact Link15.eq0
    · exact Link15.eq1
    · exact Link15.eq2
    · exact Link15.eq3
  have H := raw_sound l 3 0 Full.digit Full.digit Full.big Full.small (Link15.entry l) (atom_bounds l 3 0).1 (atom_bounds l 3 0).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link15.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart16 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^3*orbit 0 32 u v) (Complex.I^1*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 16 i j) 3 1 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 16)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link16.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 3 1 Full.big Full.small := by
    fin_cases l
    · exact Link16.eq0
    · exact Link16.eq1
    · exact Link16.eq2
    · exact Link16.eq3
  have H := raw_sound l 3 1 Full.digit Full.digit Full.big Full.small (Link16.entry l) (atom_bounds l 3 1).1 (atom_bounds l 3 1).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link16.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart17 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^3*orbit 0 32 u v) (Complex.I^2*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 17 i j) 3 2 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 17)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link17.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 3 2 Full.big Full.small := by
    fin_cases l
    · exact Link17.eq0
    · exact Link17.eq1
    · exact Link17.eq2
    · exact Link17.eq3
  have H := raw_sound l 3 2 Full.digit Full.digit Full.big Full.small (Link17.entry l) (atom_bounds l 3 2).1 (atom_bounds l 3 2).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link17.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
private theorem chart18 {u v x y : ℝ} (hu : 0≤u) (hv : 0≤v) (hx : 0≤x) (hy : 0≤y) (huv : u+v=1) (hxy : x+y=1) :
    (symbol (Complex.I^3*orbit 0 32 u v) (Complex.I^3*orbit 0 32 x y)).PosSemidef := by
  apply chart_sound (fun i j => chartControl 18 i j) 3 3 (from_verified _ _ _ Full.start Full.step) (from_verified _ _ _ Full.start Full.step) hu hv hx hy huv hxy (all_controls 18)
  intro l
  have he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (Link18.entry l i) 25 0) 25 0 =
      ChartNumerics.expansion l 3 3 Full.big Full.small := by
    fin_cases l
    · exact Link18.eq0
    · exact Link18.eq1
    · exact Link18.eq2
    · exact Link18.eq3
  have H := raw_sound l 3 3 Full.digit Full.digit Full.big Full.small (Link18.entry l) (atom_bounds l 3 3).1 (atom_bounds l 3 3).2 (raw_bound _ Full.bounded) (raw_bound _ Full.bounded) (fun i j => abs_from_raw (Link18.bounded l i j)) (fun s => (Full.scales s).1) (fun s => (Full.scales s).2) he
  intro i j
  convert H i j using 1
  fin_cases l <;> rfl
/-- Kernel verification of the actual single rounded Fourier symbol on the entire two-torus. -/
theorem rounded_symbol_psd (z w : ℂ) (hz : ‖z‖=1) (hw : ‖w‖=1) : (symbol z w).PosSemidef := by
  obtain ⟨a,p,rfl,hp₀,hp₁,hp⟩ := quadrant z hz
  obtain ⟨b,q,rfl,hq₀,hq₁,hq⟩ := quadrant w hw
  obtain ⟨⟨u,v,hu,hv,huv,ep⟩,hp'⟩ := full_and_half_charts hp₀ hp₁ hp
  obtain ⟨⟨x,y,hx,hy,hxy,eq⟩,hq'⟩ := full_and_half_charts hq₀ hq₁ hq
  fin_cases a <;> fin_cases b
  · simpa only [ep,eq] using chart00 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart01 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart02 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart03 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart04 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart05 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart06 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart07 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart08 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart09 hu hv hx hy huv hxy
  · rcases hp' with ⟨u,v,hu,hv,huv,ep⟩ | ⟨u,v,hu,hv,huv,ep⟩ <;> rcases hq' with ⟨x,y,hx,hy,hxy,eq⟩ | ⟨x,y,hx,hy,hxy,eq⟩
    · simpa only [ep,eq] using chart10 hu hv hx hy huv hxy
    · simpa only [ep,eq] using chart11 hu hv hx hy huv hxy
    · simpa only [ep,eq] using chart12 hu hv hx hy huv hxy
    · simpa only [ep,eq] using chart13 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart14 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart15 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart16 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart17 hu hv hx hy huv hxy
  · simpa only [ep,eq] using chart18 hu hv hx hy huv hxy
#print axioms rounded_symbol_psd
end
end BidiscBohr.TorusCertificate
