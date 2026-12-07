import WeakCell0Batch
import WeakCell1Batch
import WeakCell2Batch
import WeakRowsBatch
namespace BidiscBohr.PureCurve.Weak
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem allRows (n : Fin 12) : ∀ j : Fin (n.val+1), rowOK tab n j := by
  by_cases h0 : n.val=0
  · have e : n=0 := Fin.ext h0
    subst n
    exact row0
  by_cases h1 : n.val=1
  · have e : n=1 := Fin.ext h1
    subst n
    exact row1
  by_cases h2 : n.val=2
  · have e : n=2 := Fin.ext h2
    subst n
    exact row2
  by_cases h3 : n.val=3
  · have e : n=3 := Fin.ext h3
    subst n
    exact row3
  by_cases h4 : n.val=4
  · have e : n=4 := Fin.ext h4
    subst n
    exact row4
  by_cases h5 : n.val=5
  · have e : n=5 := Fin.ext h5
    subst n
    exact row5
  by_cases h6 : n.val=6
  · have e : n=6 := Fin.ext h6
    subst n
    exact row6
  by_cases h7 : n.val=7
  · have e : n=7 := Fin.ext h7
    subst n
    exact row7
  by_cases h8 : n.val=8
  · have e : n=8 := Fin.ext h8
    subst n
    exact row8
  by_cases h9 : n.val=9
  · have e : n=9 := Fin.ext h9
    subst n
    exact row9
  by_cases h10 : n.val=10
  · have e : n=10 := Fin.ext h10
    subst n
    exact row10
  have e : n=11 := Fin.ext (by omega)
  subst n
  exact row11
theorem cell0 (n : Fin 12) : ∀j:Fin (n.val+1), checked 0 n j := by
  by_cases h0 : n.val=0
  · have e : n=0 := Fin.ext h0
    subst n
    exact d0_0
  by_cases h1 : n.val=1
  · have e : n=1 := Fin.ext h1
    subst n
    exact d0_1
  by_cases h2 : n.val=2
  · have e : n=2 := Fin.ext h2
    subst n
    exact d0_2
  by_cases h3 : n.val=3
  · have e : n=3 := Fin.ext h3
    subst n
    exact d0_3
  by_cases h4 : n.val=4
  · have e : n=4 := Fin.ext h4
    subst n
    exact d0_4
  by_cases h5 : n.val=5
  · have e : n=5 := Fin.ext h5
    subst n
    exact d0_5
  by_cases h6 : n.val=6
  · have e : n=6 := Fin.ext h6
    subst n
    exact d0_6
  by_cases h7 : n.val=7
  · have e : n=7 := Fin.ext h7
    subst n
    exact d0_7
  by_cases h8 : n.val=8
  · have e : n=8 := Fin.ext h8
    subst n
    exact d0_8
  by_cases h9 : n.val=9
  · have e : n=9 := Fin.ext h9
    subst n
    exact d0_9
  by_cases h10 : n.val=10
  · have e : n=10 := Fin.ext h10
    subst n
    exact d0_10
  have e : n=11 := Fin.ext (by omega)
  subst n
  exact d0_11
theorem cell1 (n : Fin 12) : ∀j:Fin (n.val+1), checked 1 n j := by
  by_cases h0 : n.val=0
  · have e : n=0 := Fin.ext h0
    subst n
    exact d1_0
  by_cases h1 : n.val=1
  · have e : n=1 := Fin.ext h1
    subst n
    exact d1_1
  by_cases h2 : n.val=2
  · have e : n=2 := Fin.ext h2
    subst n
    exact d1_2
  by_cases h3 : n.val=3
  · have e : n=3 := Fin.ext h3
    subst n
    exact d1_3
  by_cases h4 : n.val=4
  · have e : n=4 := Fin.ext h4
    subst n
    exact d1_4
  by_cases h5 : n.val=5
  · have e : n=5 := Fin.ext h5
    subst n
    exact d1_5
  by_cases h6 : n.val=6
  · have e : n=6 := Fin.ext h6
    subst n
    exact d1_6
  by_cases h7 : n.val=7
  · have e : n=7 := Fin.ext h7
    subst n
    exact d1_7
  by_cases h8 : n.val=8
  · have e : n=8 := Fin.ext h8
    subst n
    exact d1_8
  by_cases h9 : n.val=9
  · have e : n=9 := Fin.ext h9
    subst n
    exact d1_9
  by_cases h10 : n.val=10
  · have e : n=10 := Fin.ext h10
    subst n
    exact d1_10
  have e : n=11 := Fin.ext (by omega)
  subst n
  exact d1_11
theorem cell2 (n : Fin 12) : ∀j:Fin (n.val+1), checked 2 n j := by
  by_cases h0 : n.val=0
  · have e : n=0 := Fin.ext h0
    subst n
    exact d2_0
  by_cases h1 : n.val=1
  · have e : n=1 := Fin.ext h1
    subst n
    exact d2_1
  by_cases h2 : n.val=2
  · have e : n=2 := Fin.ext h2
    subst n
    exact d2_2
  by_cases h3 : n.val=3
  · have e : n=3 := Fin.ext h3
    subst n
    exact d2_3
  by_cases h4 : n.val=4
  · have e : n=4 := Fin.ext h4
    subst n
    exact d2_4
  by_cases h5 : n.val=5
  · have e : n=5 := Fin.ext h5
    subst n
    exact d2_5
  by_cases h6 : n.val=6
  · have e : n=6 := Fin.ext h6
    subst n
    exact d2_6
  by_cases h7 : n.val=7
  · have e : n=7 := Fin.ext h7
    subst n
    exact d2_7
  by_cases h8 : n.val=8
  · have e : n=8 := Fin.ext h8
    subst n
    exact d2_8
  by_cases h9 : n.val=9
  · have e : n=9 := Fin.ext h9
    subst n
    exact d2_9
  by_cases h10 : n.val=10
  · have e : n=10 := Fin.ext h10
    subst n
    exact d2_10
  have e : n=11 := Fin.ext (by omega)
  subst n
  exact d2_11
theorem allEntries (c : Fin 3) (n : Fin 12) : ∀j:Fin (n.val+1), checked c n j := by
  by_cases h0 : c.val=0
  · have e : c=0 := Fin.ext h0
    subst c
    exact cell0 n
  by_cases h1 : c.val=1
  · have e : c=1 := Fin.ext h1
    subst c
    exact cell1 n
  have e : c=2 := Fin.ext (by omega)
  subst c
  exact cell2 n
#print axioms allEntries
#print axioms allRows
end BidiscBohr.PureCurve.Weak
