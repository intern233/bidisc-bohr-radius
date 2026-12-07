import SchurModeRelations
import SchurFrozenBridge
open Finset Matrix BidiscBohr.Certificate.KernelMatrix
open BidiscBohr.Certificate.Frozen
noncomputable section
namespace BidiscBohr.SchurCert.Whole

def asTbl (a : Word) : Tbl := fun i j => (ndigit y (lowRow a i) j:ℤ)-a.offset
def fromMode (m : Mode) : RowPacket where
  xp := asTbl m.xp
  xq := asTbl m.xq
  rp := asTbl m.rp
  rq := asTbl m.rq
  quad := asTbl m.quad
  mid := asTbl m.mid
  px := fun _ => 0
  qx := fun _ => 0
  cv := fun _ => 0
  ct := fun _ => 0
  pv := fun _ => 0
  qv := fun _ => 0

def intMat (t : Tbl) : A (n:=n) := fun i j => t i j
theorem asTbl_mat (a : Word) : intMat (asTbl a)=mat a := rfl
theorem int_mm (a b : Tbl) : intMat (mm a b)=intMat a*intMat b := by
  ext i j
  change (∑ k ∈ range 66, a i k*b k j)=∑ k : Fin 66, a i k*b k j
  exact (Fin.sum_univ_eq_sum_range _ _).symm
theorem int_trn (t : Tbl) : intMat (trn t)=(intMat t).transpose := rfl

theorem raw_mode_facts (m : Mode) (d : ℕ) (F : MatrixFacts m d) (a b c : Tbl)
    (ha : intMat a=mat m.a) (hb : intMat b=mat m.b) (hc : intMat c=mat m.c) :
    ModeFacts d a b c (fromMode m) := by
  have bc {t : Tbl} {v : ℤ} (B : Whole.bounded (intMat t) v) : SchurCert.bounded t v :=
    fun i hi j hj => B ⟨i,hi⟩ ⟨j,hj⟩
  have identity : intMat eyeAt=(2^232:ℤ) • (1 : A (n:=n)) := by
    ext i j; by_cases h : i=j
    · subst j; simp [intMat,eyeAt,denRaw,denInv,Matrix.one_apply]
    · have h' : i.val≠j.val := fun z => h (Fin.ext z)
      simp [intMat,eyeAt,h,h',Matrix.one_apply]
  have calcSolve (t xl rl : Tbl)
      (f : intMat t*intMat xl = (2^232:ℤ) • (1:A (n:=n))+intMat rl) :
      ∀ i<66,∀ j<66,mm t xl i j=eyeAt i j+rl i j := by
    rw [←int_mm,←identity] at f
    intro i hi j hj; exact congrFun (congrFun f ⟨i,hi⟩) ⟨j,hj⟩
  refine ⟨bc F.xp,bc F.xq,bc (hc ▸ F.c),bc F.rp,bc F.rq,?_,?_,?_,?_⟩
  · apply calcSolve; rw [ha]; exact F.solveP
  · apply calcSolve; rw [hb]; exact F.solveQ
  · have eq : intMat (asTbl m.quad) =
        intMat (mm c (mm (asTbl m.xq) (trn c)))+intMat (mm (trn c) (mm (asTbl m.xp) c)) := by
      simp only [int_mm,int_trn,asTbl_mat,hc]; exact F.quad
    exact fun i hi j hj => congrFun (congrFun eq ⟨i,hi⟩) ⟨j,hj⟩
  · intro i hi j hj
    have hj' := F.rounding ⟨i,hi⟩ ⟨j,hj⟩
    have ae := congrFun (congrFun ha (⟨i,hi⟩ : Fin n)) (⟨j,hj⟩ : Fin n)
    have be := congrFun (congrFun hb (⟨i,hi⟩ : Fin n)) (⟨j,hj⟩ : Fin n)
    change a i j=mat m.a ⟨i,hi⟩ ⟨j,hj⟩ at ae
    change b i j=mat m.b ⟨i,hi⟩ ⟨j,hj⟩ at be
    rw [←ae,←be] at hj'
    simpa only [fromMode,asTbl,mat,numApprox,denApprox,denRaw,denInv,denMid,roundDen,roundCoeff,roundCoefU,
      show ((2:ℤ)^48)^2=2^96 by decide] using hj'

theorem original_mode (k : Fin 63) (m : Mode) (F : MatrixFacts m (degree (k.val+3)))
    (p : ∀ i j : Fin 66, mat m.a i j=rawP true k i j)
    (q : ∀ i j : Fin 66, mat m.b i j=rawQ true k i j)
    (u : ∀ i j : Fin 66, mat m.c i j=rawDiff true (z k) i j)
    (mid : ∀ i j : Fin 66,mat m.mid i j=mids k i j) :
    ∃ w : RowPacket,ModeFacts (degree (k.val+3)) (rawP true k) (rawQ true k) (rawDiff true (z k)) w ∧
      ∀ i j : Fin 66,w.mid i j=mids k i j := by
  refine ⟨fromMode m,raw_mode_facts m _ F _ _ _ ?_ ?_ ?_,mid⟩
  · ext i j; exact (p i j).symm
  · ext i j; exact (q i j).symm
  · ext i j; exact (u i j).symm

#print axioms original_mode
end BidiscBohr.SchurCert.Whole
