import TorusPacked
import TorusSymbolData
import TorusRawRecurrence
open Bohr135.Sector BidiscBohr.Bernstein
namespace BidiscBohr.TorusCertificate
open BidiscBohr.Certificate.KernelMatrix
abbrev RMode := BidiscBohr.ChartNumerics.Mode

def fromDigits (f : ℕ → ℕ → ℤ) : Axis := ⟨fun k => f (2*k),fun k => f (2*k+1)⟩

theorem digit_channel (f : ℕ → ℕ → ℤ) (s : ℕ) : channel (fromDigits f) s=f s := by
  funext i
  unfold channel fromDigits
  split <;> rename_i he
  · change f (2*(s/2)) i=f s i
    rw [show 2*(s/2)=s by omega]
  · change f (2*(s/2)+1) i=f s i
    rw [show 2*(s/2)+1=s by omega]

private theorem cconv (p q : ℕ → ℤ) (h : ℕ) : conv 2 24 p q h = ChartNumerics.tripleConv p q h := by
  simp [conv,ChartNumerics.tripleConv,ChartNumerics.convTerm,Finset.sum_range_succ]

private theorem raw_quad (p q r : ℤ) : Bohr135.Sector.triple p q r = ChartNumerics.quadratic p q r := by
  funext i; cases i with
  | zero => rfl
  | succ i => cases i with
    | zero => rfl
    | succ i => cases i <;> rfl

private theorem den_same (a b : ℕ) : D a b=ChartNumerics.den a b := by rw [D,raw_quad];rfl
private theorem real_same (a b : ℕ) : C a b=ChartNumerics.realPart a b := by rw [C,raw_quad];rfl
private theorem imag_same (a b : ℕ) : S a b=ChartNumerics.imagPart a b := by rw [S,raw_quad];rfl

theorem from_verified (f : ℕ → ℕ → ℤ) (a b : ℕ)
    (h₀ : ∀ i : Fin 25, ChartNumerics.baseOK f i=true)
    (h : ∀ k : Fin 12, ∀ i : Fin 27, ChartNumerics.recurrent a b f k i=true) :
    AxisVerified a b (fromDigits f) := by
  constructor
  · intro i; exact (of_decide_eq_true (h₀ i)).1
  · intro i; exact (of_decide_eq_true (h₀ i)).2
  · intro k i
    simp only [den_same,real_same,imag_same,cconv,fromDigits]
    exact of_decide_eq_true (h k i)

theorem raw_bound (f : ℕ → ℕ → ℤ)
    (h : ∀ s : Fin 26, ∀ i : Fin 25, Int.natAbs (f s i)≤2^54) :
    axisBound (fromDigits f) := by
  intro i s
  rw [digit_channel]
  have he := Int.ofNat_le.mpr (h s i)
  simpa only [Int.ofNat_eq_natCast,Int.natCast_natAbs,Nat.cast_pow,Nat.cast_ofNat] using he

theorem pack_raw (B : ℤ) (f : ℕ → ℤ) (n i : ℕ) :
    pack B f n i=ChartNumerics.pack B f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [pack,ChartNumerics.pack,ih]

def liftMode (m : RMode) : Mode := ⟨m.j,m.k,m.neg,m.c,m.s⟩

private theorem rotate_eq (c s : ℤ) : ∀ n, rotate c s n=ChartNumerics.rotate c s n
  | 0 | 1 | 2 | _+3 => rfl

theorem lift_modes (l : Fin 4) : (ChartNumerics.modes l).map liftMode = modes l := by
  fin_cases l <;> rfl

private theorem combine_app (L R : List Atom) (x y : ℕ → ℤ) :
    combine (L++R) x y=combine L x y+combine R x y := by simp [combine]

private theorem eval_raw (T : List RMode) (a b : ℕ) (X Y : ℕ → ℤ) :
    combine ((T.map liftMode).flatMap (fun m => m.atoms a b)) X Y =
      (T.map (fun m => ChartNumerics.term m a b X Y)).sum := by
  induction T with
  | nil => rfl
  | cons m T ih =>
    simp only [List.map_cons,List.flatMap_cons,combine_app,List.sum_cons,ih]
    congr 1
    simp only [Mode.atoms,liftMode,quarter,ChartNumerics.term,ChartNumerics.shift,
      rotate_eq,combine,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    simp only [add_assoc]
    rfl

theorem raw_expansion (l : Fin 4) (a b : ℕ) (X Y : ℕ → ℤ) :
    combine (atomsFor l a b) X Y=ChartNumerics.expansion l a b X Y := by
  unfold atomsFor
  rw [← lift_modes l]
  exact eval_raw _ a b X Y

theorem raw_sound (l : Fin 4) (a b : ℕ) (X Y : ℕ → ℕ → ℤ)
    (XP YP : ℕ → ℤ) (A : ℕ → ℕ → ℤ)
    (ht : (atomsFor l a b).all atomOK=true) (hN : (atomsFor l a b).length≤384)
    (hX : axisBound (fromDigits X)) (hY : axisBound (fromDigits Y))
    (hA : ∀ i j : Fin 25, |A i j|≤2^130)
    (hx : ∀ s : Fin 26, XP s=ChartNumerics.pack ChartNumerics.C (X s) 25 0)
    (hy : ∀ s : Fin 26, YP s=ChartNumerics.pack ChartNumerics.B (Y s) 25 0)
    (he : ChartNumerics.pack ChartNumerics.C (fun i => ChartNumerics.pack ChartNumerics.B (A i) 25 0) 25 0 =
      ChartNumerics.expansion l a b XP YP) :
    ∀ i j : Fin 25, A i j = combine (atomsFor l a b) (fun s => channel (fromDigits X) s i) (fun s => channel (fromDigits Y) s j) := by
  apply packed_certified _ _ _ _ ht hN hX hY hA
  simp_rw [digit_channel,pack_raw]
  rw [show bits=ChartNumerics.B from rfl,show ChartNumerics.B^25=ChartNumerics.C from rfl,he,← raw_expansion]
  unfold combine
  congr 1
  apply List.map_congr_left
  intro t hmem
  have : |t.c|≤2^24 ∧ t.x<26 ∧ t.y<26 := of_decide_eq_true (show atomOK t=true from List.all_eq_true.mp ht t hmem)
  rw [hx ⟨t.x,this.2.1⟩,hy ⟨t.y,this.2.2⟩]

end BidiscBohr.TorusCertificate
