import AxisInputSemantics
import AxisRawNumeric

namespace Bohr135.Axis.Input
def ofI (i : Raw.I) : Fixed := ⟨i.lo,i.hi⟩
def rowOf (r : Row) : Raw.Row := ⟨r.lo,r.hi⟩
@[simp] theorem ofPlus (a b : Raw.I) : ofI (a.plus b)=(ofI a).plus (ofI b) := rfl
@[simp] theorem ofMinus (a b : Raw.I) : ofI (a.minus b)=(ofI a).minus (ofI b) := rfl
@[simp] theorem ofTimes (a b : Raw.I) : ofI (a.times b)=(ofI a).times (ofI b) := rfl
@[simp] theorem ofIntersect (a b : Raw.I) : ofI (a.intersection b)=(ofI a).intersection (ofI b) := rfl
@[simp] theorem ofExpand (a : Raw.I) (v : ℤ) : ofI (Raw.expand a v)=expand (ofI a) v := rfl
@[simp] theorem ofZero : ofI Raw.constZero=constZero := rfl
@[simp] theorem ofOne : ofI Raw.constOne=constOne := rfl
@[simp] theorem ofWhole : ofI Raw.whole=whole := rfl
@[simp] theorem ofWeight (r : Row) (n : ℕ) : Raw.wt (rowOf r) n=wt r n := rfl
@[simp] theorem ofCos (r : Row) : ofI (Raw.cos (rowOf r))=cos r := rfl
@[simp] theorem ofMCos (r : Row) : ofI (Raw.midpointCos (rowOf r))=midpointCos r := rfl
@[simp] theorem ofLook (G : Grid) (b : Bool) (j k : ℕ) :
    ofI (Raw.lookup G b j k)=lookup G b j k := by cases b <;> rfl
private theorem enc (a b : Raw.I) : Raw.enclosure a b=enclosure (ofI a) (ofI b) := rfl
@[simp] theorem ofStep (v : Raw.I) (G : Grid) (b : Bool) (j k : ℕ) :
    ofI (Raw.step v (Raw.lookup G b) j k)=step (ofI v) (lookup G b) j k := by
  by_cases hj : j=0 <;> by_cases hk : k=0 <;>
    simp [Raw.step,step,Raw.left,left,Raw.down,down,Raw.cross,cross,hj,hk]

theorem raw_at (r : Row) (G : Grid) (j k : ℕ) :
    Raw.ValidAt ⟨r.lo,r.hi⟩ G j k = ValidAt r G j k := by
  change Raw.ValidAt (rowOf r) G j k=_
  by_cases hn : j+k=0 <;> simp [Raw.ValidAt,ValidAt,hn,enc]

theorem from_raw (r : Row) (G : Grid) (h : Raw.Valid ⟨r.lo,r.hi⟩ G) : Valid r G := by
  simpa only [Raw.Valid,Valid,raw_at] using h
#print axioms from_raw
end Bohr135.Axis.Input
