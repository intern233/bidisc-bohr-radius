import WholeExactSound
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.KernelMatrix

def repunit2 (w n : Nat) : Nat := ((1 <<< (w*n))-1)/((1 <<< w)-1)
def natGeo (b : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => 1+b*natGeo b n

theorem natGeo_mul (b n : Nat) (hb : 1≤b) : natGeo b n*(b-1)=b^n-1 := by
  induction n with
  | zero => simp [natGeo]
  | succ n ih =>
    have hp := Nat.one_le_pow n b (by omega : 0<b)
    rw [natGeo,add_mul,one_mul,Nat.mul_assoc,ih]
    rw [Nat.mul_sub,pow_succ',Nat.mul_one]
    have hb2 : b≤b*b^n := Nat.le_mul_of_pos_right b (by omega)
    omega

theorem repunit2_spec {w : Nat} (hw : 0<w) (n : Nat) : repunit2 w n=natGeo (2^w) n := by
  have hp : 1<(2:Nat)^w := Nat.one_lt_pow (by omega) (by decide)
  unfold repunit2
  simp only [Nat.shiftLeft_eq,one_mul,pow_mul]
  rw [← natGeo_mul _ _ hp.le,Nat.mul_div_cancel _ (by omega)]

theorem natGeo_int (b n : Nat) : ((natGeo b n:Nat):Int)=geo (b:Int) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [natGeo,geo,Nat.cast_add,Nat.cast_one,Nat.cast_mul,ih]

theorem repeatedDigit_eq_geo (b d n : Nat) : repeatedDigit b d n=d*natGeo b n := by
  induction n with
  | zero => simp [repeatedDigit,natGeo]
  | succ n ih => simp only [repeatedDigit,natGeo,ih]; ring

theorem accelerated_word_sound {n w : Nat} {s δ : Int} (a : Nat) (b c : Nat → Nat)
    (A B C : Nat) (hn : 0<n) (hw : 0<w) (hs : 0<s) (hdom : (n:Int)*(C:Int)<δ)
    (hsize : 2*s^2*(A:Int)+2*(n:Int)*(B:Int)^2+2*δ+2*(C:Int)<(2:Int)^w)
    (hA : 0<A) (hB : 0<B) (hC : 0<C)
    (hAg : 2*A<2^w) (hBg : 2*B<2^w) (hCg : 2*C<2^w)
    (hg : wholeGuardCheck n w (1 <<< (w*n)) (1 <<< (w*(n+1)*n))
      ((2*A-1)*repunit2 w n) ((2*B-1)*repunit2 (w*(n+1)) n)
      ((2*C-1)*repunit2 (w*(n+1)) n) a b c=true)
    (he : wholeIdentity n w ((1 <<< (w*n))-1) s δ A B C
      (Int.ofNat (repunit2 w n)) (Int.ofNat (repunit2 (w*(n+1)) n))
      (Int.ofNat (repunit2 (w*(n+2)) n)) a b c=true) :
    (complexify (wholeTable (2^(w*(n+1))) (2^w) a A n)).PosDef := by
  have h1 : 0<w*(n+1) := Nat.mul_pos hw (by omega)
  have h2 : 0<w*(n+2) := Nat.mul_pos hw (by omega)
  apply wholeExactSound (s:=s) (δ:=δ) a b c A B C hn hs hdom hsize hA hB hC hAg hBg hCg
  · simpa only [Nat.shiftLeft_eq,one_mul,←pow_mul,repeatedDigit_eq_geo,repunit2_spec hw,repunit2_spec h1]
      using hg
  · simpa only [Nat.shiftLeft_eq,one_mul,←pow_mul,repunit2_spec hw,repunit2_spec h1,
      repunit2_spec h2,Int.ofNat_eq_natCast,natGeo_int,Nat.cast_pow,Nat.cast_ofNat] using he
end BidiscBohr.Certificate.KernelMatrix
