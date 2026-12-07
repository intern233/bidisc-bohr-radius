import PhaseSelectedModes
import CirclePacketRoots
import RealFrozenShift
open scoped MatrixOrder ComplexOrder ComplexConjugate BigOperators
namespace BidiscBohr.Certificate.Frozen
open KernelMatrix Bands ArcPacket Bidisc.CoeffGram Bohr135.Sector
noncomputable section

def bandIndex (k : Fin 7) : Fin 63 := ⟨k.val,by omega⟩
def bandEmbed : Fin 7 ↪ Fin 63 := ⟨bandIndex,by intro a b h; exact Fin.ext (congrArg (fun x : Fin 63 => x.val) h)⟩
def bandMode (k : Fin 7) := hotIndex (bandIndex k)
def sourceMode (m : Nat) : Fin 63 := ⟨(m-3)%63,Nat.mod_lt _ (by decide)⟩
theorem sourceBand (k : Fin 7) : sourceMode (k.val+3)=bandIndex k := by ext; simp [sourceMode,bandIndex,Nat.mod_eq_of_lt (by omega : k.val<63)]
abbrev cB (m : Nat) := actualB (sourceMode m)
abbrev cF (m : Nat) := phasePencil (actualU (sourceMode m))
def required (obs : Bool) := if obs then Obs false true else E00
def AcceptedRows := ∀ i v, sourceRow i=some v → recordedLMI actualM cB cF required v

theorem absorb_one (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) (hc : ∀ k,(originalCube true k).PosDef)
    (k : Fin 63) (E : M66) (h : (actualM+actualB k-E+phasePencil (actualU k) (u (hotIndex k))).PosSemidef) :
    (frozenShift u true-E).PosSemidef := by
  have hn := selected_modes_lower u hu hc {k}
  simp only [Finset.sum_singleton,Rmode] at hn
  convert hn.add h using 1
  abel

theorem absorb_pair (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) (hc : ∀ k,(originalCube true k).PosDef)
    (k l : Fin 63) (hkl : k≠l) (E : M66)
    (h : (actualM+actualB k-E+actualB l+phasePencil (actualU k) (u (hotIndex k))+
       phasePencil (actualU l) (u (hotIndex l))).PosSemidef) :
    (frozenShift u true-E).PosSemidef := by
  have hn := selected_modes_lower u hu hc {k,l}
  simp only [Finset.sum_insert (by simpa using hkl : k∉({l}:Finset _)),Finset.sum_singleton,Rmode] at hn
  convert hn.add h using 1
  abel

theorem abs_piece (hc : ∀ k,(originalCube true k).PosDef) (vr : AcceptedRows)
    (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) (k : Fin 7) (s : Fin 3)
    (t : ℝ) (hl : ((absArc k s).lo:ℝ)≤t) (hh : t≤(absArc k s).hi)
    (h : u (bandMode k)=curve (absArc k s) t) : Excl u true := by
  have hp := single_pencil_rows actualM cB cF required vr false (k.val+3) (absTree k s) (absArc k s)
    (sane_abs k s) (absTree_ok k s) t hl hh
  apply absorb_one u hu hc (bandIndex k) E00
  rw [show hotIndex (bandIndex k)=bandMode k from rfl,h]
  simpa only [cB,cF,sourceBand,required,Bool.false_eq_true,if_false] using hp

theorem oriented_unit (f : Bool) {z : ℂ} (h : ‖z‖=1) : ‖oriented f z‖=1 := by
  cases f <;> simp [oriented,h]

theorem one_abs_bad (hc : ∀ k,(originalCube true k).PosDef) (vr : AcceptedRows)
    (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) (k : Fin 7)
    (h : Outside (lowerBand k) (upperBand k) (u (bandMode k))) : Excl u true := by
  cases h with
  | low f t h0 hl he =>
    apply reflect_excl f
    apply abs_piece hc vr (fun i => oriented f (u i)) (fun i => oriented_unit f (hu i)) k 0 t
    · simpa [absArc] using h0
    · simpa [absArc,(band_cast k).1] using hl
    · rw [he,oriented_involutive]; simp [absArc,curve_band,oriented]
  | high f t hh h1 he =>
    apply reflect_excl f
    apply abs_piece hc vr (fun i => oriented f (u i)) (fun i => oriented_unit f (hu i)) k 1 t
    · simpa [absArc,(band_cast k).2] using hh
    · simpa [absArc] using h1
    · rw [he,oriented_involutive]; simp [absArc,curve_band,oriented]
  | left f t h0 h1 he =>
    apply reflect_excl f
    apply abs_piece hc vr (fun i => oriented f (u i)) (fun i => oriented_unit f (hu i)) k 2 t
    · simpa [absArc] using h0
    · simpa [absArc] using h1
    · rw [he,oriented_involutive]; simp [absArc,curve_turn]

theorem one_rel_bad (hc : ∀ k,(originalCube true k).PosDef) (vr : AcceptedRows)
    (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) (k : Fin 7) (hk : k≠1)
    (h1 : Fits (lowerBand 1) (upperBand 1) (u (bandMode 1)) true)
    (h2 : Fits (lowerBand k) (upperBand k) (u (bandMode k)) (!(negativeBand k))) : Excl u true := by
  obtain ⟨s,hs,hs',he⟩ := h1
  obtain ⟨t,ht,ht',he'⟩ := h2
  have hp := pair_pencil_rows actualM cB cF required vr k hk s t hs hs' ht ht'
  apply absorb_pair u hu hc (bandIndex 1) (bandIndex k) (fun e => hk (bandEmbed.injective e.symm)) E00
  change (actualM+actualB (bandIndex 1)-E00+actualB (bandIndex k)+
    phasePencil (actualU (bandIndex 1)) (u (bandMode 1))+
    phasePencil (actualU (bandIndex k)) (u (bandMode k))).PosSemidef
  rw [he,he']
  simpa only [cB,cF,sourceBand,required,Bool.false_eq_true,if_false,show sourceMode 4=bandIndex 1 from rfl] using hp

theorem one_observe (hc : ∀ k,(originalCube true k).PosDef) (vr : AcceptedRows)
    (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1)
    (h : Fits (lowerBand 1) (upperBand 1) (u (bandMode 1)) true) : Pred u false true := by
  obtain ⟨s,hs,hs',he⟩ := h
  have hp := single_pencil_rows actualM cB cF required vr true 4 tree27 anchorArc sane_anchor observerTree_ok s
    (by simpa only [anchorArc,(band_cast 1).1] using hs)
    (by simpa only [anchorArc,(band_cast 1).2] using hs')
  apply absorb_one u hu hc (bandIndex 1)
  change (actualM+actualB (bandIndex 1)-Obs false true+phasePencil (actualU (bandIndex 1)) (u (bandMode 1))).PosSemidef
  rw [he]
  simpa only [cB,cF,required,if_true,anchorArc,curve_band,show sourceMode 4=bandIndex 1 from rfl] using hp
end
end BidiscBohr.Certificate.Frozen
