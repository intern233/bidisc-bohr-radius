import PhaseGridSound
import WholeShape
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.FrozenPhase
open KernelMatrix

theorem source_posDef_of_fast_guard (r : Recipe) (w : Nat) (hw : 0<w)
    (a A : Nat) (b c : Nat → Nat) (bm cm : Nat) (f : Basis → Bool → Int)
    (hA : 0<A) (hAg : 2*A<2^w) (hc : (A:Int)+recipeBound r.terms<(2:Int)^w)
    (hg : wholeGuardCheck (dim r) w (1 <<< (w*(dim r))) (1 <<< (w*(dim r+1)*(dim r)))
      ((2*A-1)*repunit2 w (dim r)) bm cm a b c=true)
    (hs : ∀ t∈r.terms,f t.basis t.imag=basisGrid (dim r) r.cut r.doubled t.imag t.basis
      ((2:Int)^(w*(dim r+1))) ((2:Int)^w))
    (he : (a:Int)-(A:Int)*Int.ofNat (repunit2 w (dim r))*Int.ofNat (repunit2 (w*(dim r+1)) (dim r))=
        evalCore r.terms f)
    (hp : (complexify (wholeTable (2^(w*(dim r+1))) (2^w) a A (dim r))).PosDef) :
    (complexify (restrict (dim r) (originalPhaseInteger r))).PosDef := by
  let n := dim r
  let x : Nat := 2^(w*(n+1))
  let y : Nat := 2^w
  have hw2 : 0<w*(dim r+1) := Nat.mul_pos hw (by omega)
  simp only [wholeGuardCheck,Bool.and_eq_true,decide_eq_true_eq,allUpTo_spec,
    Nat.shiftLeft_eq,one_mul,←pow_mul,repunit2_spec hw,←repeatedDigit_eq_geo] at hg
  have hz : a<x^n := by simpa only [x,pow_mul,n] using hg.1
  have g (i : Fin n) : ndigit x a i<y^n ∧
      ndigit x a i &&& repeatedDigit y (2*A-1) n=ndigit x a i := by
    have h := hg.2 i i.isLt
    constructor
    · simpa only [ndigit,Nat.shiftRight_eq_div_pow,pow_mul,x,y,n] using h.1
    · simpa only [ndigit,Nat.shiftRight_eq_div_pow,pow_mul,x,y,n] using h.2.1
  apply source_posDef_of_fingerprint r w a A f hz (fun i => (g i).1) _ hc hs _ hp
  · intro i j
    have h := masked_digit_bound (w:=w) (lt_of_le_of_lt (Nat.sub_le _ _) hAg) j.isLt (g i).2
    change |(ndigit (2^w) (ndigit x a i) j:Int)-(A:Int)|≤(A:Int)
    exact abs_le.mpr ⟨by omega,by omega⟩
  · simpa only [repunit2_spec hw,repunit2_spec hw2,Int.ofNat_eq_natCast,natGeo_int,
      Nat.cast_pow,Nat.cast_ofNat] using he
end BidiscBohr.Certificate.FrozenPhase
