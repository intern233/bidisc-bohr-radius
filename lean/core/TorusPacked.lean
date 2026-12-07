import TorusFourier
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.TorusCertificate

def atomOK (t : Atom) : Bool := decide (|t.c|≤2^24 ∧ t.x<26 ∧ t.y<26)

def axisBound (P : Axis) := ∀ i : Fin 25, ∀ s : Fin 26, |channel P s i|≤2^54

instance (P : Axis) : Decidable (axisBound P) :=
  inferInstanceAs (Decidable (∀ i : Fin 25, ∀ s : Fin 26, |channel P s i|≤2^54))

def bits : ℤ := 2^160

theorem packed_certified (T : List Atom) (X Y : Axis) (A : ℕ → ℕ → ℤ)
    (hT : T.all atomOK = true) (hN : T.length≤384)
    (hX : axisBound X) (hY : axisBound Y) (hA : ∀ i j : Fin 25, |A i j|≤2^130)
    (hp : pack (bits^25) (fun i => pack bits (A i) 25 0) 25 0 =
      combine T (fun s => pack (bits^25) (channel X s) 25 0) (fun s => pack bits (channel Y s) 25 0)) :
    ∀ i j : Fin 25, A i j = combine T (fun s => channel X s i) (fun s => channel Y s j) := by
  have hb : ∀ i<25, ∀ j<25, |A i j -
      combine T (fun s => channel X s i) (fun s => channel Y s j)| < bits := by
    intro i hi j hj
    have h := combine_bound T (fun s => channel X s i) (fun s => channel Y s j)
      (2^24) (2^54) (by decide) (by decide) (by
        intro t ht
        have hh := of_decide_eq_true (show atomOK t = true from List.all_eq_true.mp hT t ht)
        exact ⟨hh.1,hX ⟨i,hi⟩ ⟨t.x,hh.2.1⟩,hY ⟨j,hj⟩ ⟨t.y,hh.2.2⟩⟩)
    have ha := hA ⟨i,hi⟩ ⟨j,hj⟩
    have hn : (T.length:ℤ) ≤ 384 := by exact_mod_cast hN
    apply lt_of_le_of_lt (show |A i j - _| ≤ |A i j| + |combine T (fun s => channel X s i) (fun s => channel Y s j)| from by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (A i j) 0 (combine T (fun s => channel X s i) (fun s => channel Y s j)))
    dsimp at ha
    unfold bits
    norm_num at h ha ⊢
    linarith only [ha,h,hn]
  intro i j
  exact tensor_sound (B:=bits) (by decide) T (channel X) (channel Y) A 25 25 hb hp i i.isLt j j.isLt

end BidiscBohr.TorusCertificate
