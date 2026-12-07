import PhaseMemoCore
import BlockGridFactor
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix
theorem pack_agrees (x : Int) (m : Nat) (f g : Nat → Int)
    (h : ∀ i,i<m → f i=g i) : pack x f m 0=pack x g m 0 := by
  rw [pack_eq_sum,pack_eq_sum]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.zero_add,h _ (Finset.mem_range.mp hj)]

theorem doubled_basis_memo (cut m : Nat) (hm : m=66-cut) (w : Nat) (t : Basis)
    (imag : Bool) (f : Nat → Int) (z : Int) (v : Int)
    (hr : memoRowsValid m cut ((2:Int)^w) t f=true)
    (hz : z=pack ((2:Int)^(w*(m+m+1))) f m 0)
    (hv : v=(if imag then ((2:Int)^(w*(m+m+1)))^m-((2:Int)^w)^m
             else 1+(((2:Int)^(w*(m+m+1)))*((2:Int)^w))^m)*z) :
    v=basisGrid (m+m) cut true imag t ((2:Int)^(w*(m+m+1))) ((2:Int)^w) := by
  rw [hv,hz,basis_realification_grid cut m hm]
  congr 1
  exact pack_agrees _ _ _ _ (fun i hi => of_decide_eq_true ((allUpTo_spec _ _).mp hr _ hi))

theorem real_basis_memo (cut m : Nat) (hm : m=66-cut) (w : Nat) (t : Basis)
    (f : Nat → Int) (v : Int) (hr : memoRowsValid m cut ((2:Int)^w) t f=true)
    (hv : v=pack ((2:Int)^(w*(m+1))) f m 0) :
    v=basisGrid m cut false false t ((2:Int)^(w*(m+1))) ((2:Int)^w) := by
  rw [hv]
  unfold basisGrid
  apply pack_agrees
  intro i hi
  have e := of_decide_eq_true ((allUpTo_spec _ _).mp hr _ hi)
  rw [e]
  apply pack_agrees
  intro j hj
  simp only [smallGridRow,realBasis,←hm,hi,hj,if_true,Bool.not_false,Bool.false_eq_true,if_false]

end BidiscBohr.Certificate.FrozenPhase
