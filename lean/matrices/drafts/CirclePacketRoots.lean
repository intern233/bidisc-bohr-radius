import ActualArcFinal
import UnitPhaseWindows
import ArcPencilRoot
open scoped BigOperators ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.ArcPacket
open BidiscBohr.Certificate.Bands
noncomputable section
def dummy : Arc := ⟨0,1,false,false⟩
def loQ (k : Fin 7) : Rat := ![3/10,11/25,3/10,139/200,6/25,6/25,139/200] k
def hiQ (k : Fin 7) : Rat := ![21/50,64/125,21/50,191/200,73/200,73/200,191/200] k
def absArc (k : Fin 7) (s : Fin 3) : Arc :=
  if s=0 then ⟨0,loQ k,false,false⟩ else if s=1 then ⟨hiQ k,1,false,false⟩ else ⟨0,1,true,false⟩
def anchorArc : Arc := ⟨loQ 1,hiQ 1,false,true⟩
def relativeArc (k : Fin 7) : Arc := ⟨loQ k,hiQ k,false,!(negativeBand k)⟩
def absTree (k : Fin 7) (s : Fin 3) : Tree :=
  match k.val,s.val with
  | 0,0 => tree0
  | 0,1 => tree1
  | 0,2 => tree2
  | 1,0 => tree3
  | 1,1 => tree4
  | 1,2 => tree5
  | 2,0 => tree6
  | 2,1 => tree7
  | 2,2 => tree8
  | 3,0 => tree9
  | 3,1 => tree10
  | 3,2 => tree11
  | 4,0 => tree12
  | 4,1 => tree13
  | 4,2 => tree14
  | 5,0 => tree15
  | 5,1 => tree16
  | 5,2 => tree17
  | 6,0 => tree18
  | 6,1 => tree19
  | 6,2 => tree20
  | _,_ => tree0
def relativeTree (k : Fin 7) : Tree :=
  match k.val with
  | 0 => tree21
  | 2 => tree22
  | 3 => tree23
  | 4 => tree24
  | 5 => tree25
  | 6 => tree26
  | _ => tree21
theorem absTree_ok (k : Fin 7) (s : Fin 3) :
    checkTree sourceRow false (k.val+3) 0 (absTree k s) (absArc k s) dummy=true := by
  fin_cases k <;> fin_cases s
  · exact root0
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20
theorem relativeTree_ok (k : Fin 7) (hk : k≠1) :
    checkTree sourceRow false 4 (k.val+3) (relativeTree k) anchorArc (relativeArc k)=true := by
  fin_cases k
  · exact root21
  · exact (hk rfl).elim
  · exact root22
  · exact root23
  · exact root24
  · exact root25
  · exact root26
theorem observerTree_ok : checkTree sourceRow true 4 0 tree27 anchorArc dummy=true := root27
theorem sane_dummy : sane dummy := by norm_num [sane,dummy]
theorem sane_abs (k : Fin 7) (s : Fin 3) : sane (absArc k s) := by
  fin_cases k <;> fin_cases s <;> norm_num [sane,absArc,loQ,hiQ]
theorem sane_relative (k : Fin 7) : sane (relativeArc k) := by
  fin_cases k <;> norm_num [sane,relativeArc,loQ,hiQ]
theorem sane_anchor : sane anchorArc := by norm_num [sane,anchorArc,loQ,hiQ]
theorem band_cast (k : Fin 7) : ((loQ k:Rat):ℝ)=lowerBand k ∧ ((hiQ k:Rat):ℝ)=upperBand k := by
  fin_cases k <;> norm_num [loQ,hiQ,lowerBand,upperBand]
theorem curve_band (a b : Rat) (neg : Bool) (t : ℝ) :
    curve ⟨a,b,false,neg⟩ t=oriented neg (phasePoint t) := by
  cases neg <;> apply Complex.ext <;> simp [curve,rotatePhase,oriented]
theorem curve_turn (a b : Rat) (t : ℝ) :
    curve ⟨a,b,true,false⟩ t=Complex.I*phasePoint t := by
  apply Complex.ext <;> simp [curve,rotatePhase,Complex.mul_re,Complex.mul_im]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def recordedLMI (M : Matrix ι ι ℂ) (B : Nat → Matrix ι ι ℂ) (F : Nat → ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (penalty : Bool → Matrix ι ι ℂ) (v : Row) : Prop :=
  ((M+B v.firstMode-penalty v.observer)+F v.firstMode (pointC v.firstPhase)+
     (if v.secondMode=0 then 0 else B v.secondMode+F v.secondMode (pointC v.secondPhase))).PosSemidef

theorem single_pencil_rows (M : Matrix ι ι ℂ) (B : Nat → Matrix ι ι ℂ) (F : Nat → ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (penalty : Bool → Matrix ι ι ℂ) (hrows : ∀ i v,sourceRow i=some v → recordedLMI M B F penalty v)
    (obs : Bool) (k : Nat) (tree : Tree) (a : Arc) (ha : sane a)
    (h : checkTree sourceRow obs k 0 tree a dummy=true) (t : ℝ) (hl : (a.lo:ℝ)≤t) (hh : t≤a.hi) :
    (M+B k-penalty obs+F k (curve a t)).PosSemidef := by
  apply root_single_psd _ _ obs k _ tree a dummy ha sane_dummy h t hl hh
  intro i v hv ho hm hn
  simpa only [recordedLMI,ho,hm,hn,if_pos rfl,if_true,add_zero] using hrows i v hv

theorem pair_pencil_rows (M : Matrix ι ι ℂ) (B : Nat → Matrix ι ι ℂ) (F : Nat → ℂ →ₗ[ℝ] Matrix ι ι ℂ)
    (penalty : Bool → Matrix ι ι ℂ) (hrows : ∀ i v,sourceRow i=some v → recordedLMI M B F penalty v)
    (k : Fin 7) (hk : k≠1) (s t : ℝ)
    (ha : lowerBand 1≤s) (ha' : s≤upperBand 1) (hb : lowerBand k≤t) (hb' : t≤upperBand k) :
    (M+B 4-penalty false+B (k.val+3)+F 4 (oriented true (phasePoint s))+
      F (k.val+3) (oriented (!(negativeBand k)) (phasePoint t))).PosSemidef := by
  have h := root_pair_psd (M+B 4-penalty false+B (k.val+3)) (F 4) (F (k.val+3))
    false 4 (k.val+3) (by omega) (row:=sourceRow) (by
      intro i v hv ho hm hn
      have h := hrows i v hv
      simp only [recordedLMI,ho,hm,hn,show k.val+3≠0 by omega,if_false] at h
      convert h using 1 <;> abel)
    (relativeTree k) anchorArc (relativeArc k) sane_anchor (sane_relative k) (relativeTree_ok k hk)
    s t (by simpa only [anchorArc,(band_cast 1).1] using ha)
      (by simpa only [anchorArc,(band_cast 1).2] using ha')
      (by simpa only [relativeArc,(band_cast k).1] using hb)
      (by simpa only [relativeArc,(band_cast k).2] using hb')
  simpa only [anchorArc,relativeArc,curve_band] using h
end
end BidiscBohr.Certificate.ArcPacket
