import FiniteDual
open Matrix Finset
open scoped BigOperators ComplexOrder
namespace Bidisc.CoeffGram
noncomputable section

/-! Index 0 is the constant term. Along each total degree the z-index
decreases, starting with the pure z monomial, as in the supplied SDP. -/
def decodeNat : ℕ → Multi
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (0,1)
  | 3 => (2,0)
  | 4 => (1,1)
  | 5 => (0,2)
  | 6 => (3,0)
  | 7 => (2,1)
  | 8 => (1,2)
  | 9 => (0,3)
  | 10 => (4,0)
  | 11 => (3,1)
  | 12 => (2,2)
  | 13 => (1,3)
  | 14 => (0,4)
  | 15 => (5,0)
  | 16 => (4,1)
  | 17 => (3,2)
  | 18 => (2,3)
  | 19 => (1,4)
  | 20 => (0,5)
  | 21 => (6,0)
  | 22 => (5,1)
  | 23 => (4,2)
  | 24 => (3,3)
  | 25 => (2,4)
  | 26 => (1,5)
  | 27 => (0,6)
  | 28 => (7,0)
  | 29 => (6,1)
  | 30 => (5,2)
  | 31 => (4,3)
  | 32 => (3,4)
  | 33 => (2,5)
  | 34 => (1,6)
  | 35 => (0,7)
  | 36 => (8,0)
  | 37 => (7,1)
  | 38 => (6,2)
  | 39 => (5,3)
  | 40 => (4,4)
  | 41 => (3,5)
  | 42 => (2,6)
  | 43 => (1,7)
  | 44 => (0,8)
  | 45 => (9,0)
  | 46 => (8,1)
  | 47 => (7,2)
  | 48 => (6,3)
  | 49 => (5,4)
  | 50 => (4,5)
  | 51 => (3,6)
  | 52 => (2,7)
  | 53 => (1,8)
  | 54 => (0,9)
  | 55 => (10,0)
  | 56 => (9,1)
  | 57 => (8,2)
  | 58 => (7,3)
  | 59 => (6,4)
  | 60 => (5,5)
  | 61 => (4,6)
  | 62 => (3,7)
  | 63 => (2,8)
  | 64 => (1,9)
  | 65 => (0,10)
  | _ => (0,0)

def monomial (i : Fin 66) : Multi := decodeNat i
def rank (p : Multi) : ℕ := (p.1+p.2)*(p.1+p.2+1)/2+p.2
def index (p : Multi) : Fin 66 := ⟨rank p % 66, Nat.mod_lt _ (by decide)⟩

theorem triangle_index : ∀ d : Fin 11, ∀ k : Fin (d.val+1),
    monomial (index (d.val-k.val,k.val)) = (d.val-k.val,k.val) := by decide +kernel

theorem index_triangle : ∀ i : Fin 66, index (monomial i)=i := by decide +kernel

theorem total_degree_le : ∀ i : Fin 66, (monomial i).1+(monomial i).2≤10 := by decide +kernel

theorem origin : ∀ i : Fin 66, monomial i=(0,0) ↔ i=0 := by decide +kernel

def predecessor (b : Bool) (p : Multi) : Multi := if b then (p.1-1,p.2) else (p.1,p.2-1)
def active (b : Bool) (p : Multi) : Prop := if b then 0<p.1 else 0<p.2
instance (b : Bool) (p : Multi) : Decidable (active b p) := by unfold active; split <;> infer_instance

theorem predecessor_closed : ∀ b : Bool, ∀ i : Fin 66,
    monomial (index (predecessor b (monomial i))) = predecessor b (monomial i) := by decide +kernel

def J (b : Bool) : Matrix (Fin 66) (Fin 66) ℂ := fun i j =>
  if active b (monomial i) then (if j = index (predecessor b (monomial i)) then 1 else 0) else 0

def small (G : Matrix Multi Multi ℂ) := G.submatrix monomial monomial

theorem small_psd {G : Matrix Multi Multi ℂ} (hG : G.PosSemidef) : (small G).PosSemidef :=
  hG.submatrix monomial

theorem finite_shift (G : Matrix Multi Multi ℂ) (b : Bool) (i j : Fin 66) :
    (J b*small G*(J b).conjTranspose) i j = lowerShift b G (monomial i) (monomial j) := by
  have h (i j : Fin 66) : (J b*small G*(J b).conjTranspose) i j =
      if active b (monomial i) ∧ active b (monomial j) then
        G (predecessor b (monomial i)) (predecessor b (monomial j)) else 0 := by
    by_cases hi : active b (monomial i) <;> by_cases hj : active b (monomial j) <;>
      simp [Matrix.mul_apply,J,Matrix.conjTranspose_apply,hi,hj,small,ite_mul,mul_ite,
        Finset.sum_ite_eq',predecessor_closed]
  rw [h]
  cases b <;> rfl

theorem finite_gram_identity (G₁ G₂ : Matrix Multi Multi ℂ) (a : ℕ → ℕ → ℂ)
    (hg : ∀ i j, G₁ i j + G₂ i j - lowerShift true G₁ i j - lowerShift false G₂ i j = boundary a i j) :
    small G₁ + small G₂ - J true*small G₁*(J true).conjTranspose -
      J false*small G₂*(J false).conjTranspose =
      firstBoundary (0 : Fin 66) (fun i => a (monomial i).1 (monomial i).2) := by
  rw [← boundary_reindex monomial 0 origin]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply]
  rw [finite_shift,finite_shift]
  exact hg (monomial i) (monomial j)

#print axioms finite_gram_identity
end
end Bidisc.CoeffGram
