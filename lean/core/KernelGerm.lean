import GermCalc
import CompactKernels
import Mathlib.Analysis.InnerProductSpace.GramMatrix
noncomputable section
open Optim.BohrRadius
open scoped InnerProductSpace ComplexOrder
namespace Bidisc.CoeffGram
abbrev Pt := ℂ × ℂ
abbrev Kernel := Pt → Pt → ℂ
abbrev CM := Matrix Multi Multi ℂ
abbrev Cur (a : Multi → ℂ) := fun j k : ℕ => a (j,k)

def Bi (K : Kernel) (A : CM) : Prop :=
  ∃ t : Pt → Multi → ℂ,
    (∀ x ∈ unitBidisc, HasBidiscCoefficients (K x) (Cur (t x))) ∧
    ∀ r, HasBidiscCoefficients (fun x => star (t x r)) (fun j k => star (A r (j,k)))

theorem bi_unique {K L : Kernel} {A B : CM} (hA : Bi K A) (hB : Bi L B)
    (he : ∀ x ∈ unitBidisc, ∀ y ∈ unitBidisc, K x y = L x y) : A=B := by
  obtain ⟨a,ha,ha'⟩ := hA; obtain ⟨b,hb,hb'⟩ := hB
  ext r c
  have eq (x : Pt) (hx : x ∈ unitBidisc) : a x r = b x r :=
    congrFun (congrFun (coefficients_unique (germ_congr (ha x hx) (he x hx)) (hb x hx)) r.1) r.2
  have h := coefficients_unique (germ_congr (ha' r) (fun x hx => congrArg star (eq x hx))) (hb' r)
  exact star_injective (congrFun (congrFun h c.1) c.2)

theorem bi_add {K L : Kernel} {A B : CM} (hA : Bi K A) (hB : Bi L B) :
    Bi (fun x y => K x y+L x y) (fun r c => A r c+B r c) := by
  obtain ⟨a,ha,ha'⟩ := hA; obtain ⟨b,hb,hb'⟩ := hB
  exact ⟨fun x r => a x r+b x r, fun x hx => germ_add (ha x hx) (hb x hx),
    fun r => by simpa only [star_add] using germ_add (ha' r) (hb' r)⟩

theorem bi_scale {K : Kernel} {A : CM} (h : Bi K A) (t : ℂ) :
    Bi (fun x y => t*K x y) (fun r c => t*A r c) := by
  obtain ⟨a,ha,ha'⟩ := h
  exact ⟨fun x r => t*a x r,fun x hx => germ_scale (ha x hx) t,
    fun r => by simpa only [star_mul,mul_comm] using germ_scale (ha' r) (star t)⟩

private theorem constEta (t : ℂ) : constCoeff t = fun j k => if (j,k)=(0,0) then t else 0 := rfl
private theorem shiftEta (b : Bool) (a : Coeff) : shiftCoeff b a = fun j k =>
    if b then (if 0 < j then a (j-1) k else 0) else (if 0 < k then a j (k-1) else 0) := rfl

private def coord (first : Bool) (x : Pt) := if first then x.1 else x.2

theorem bi_shift {K : Kernel} {A : CM} (h : Bi K A) (first : Bool) :
    Bi (fun x y => star (coord first x) * (coord first y*K x y)) (lowerShift first A) := by
  obtain ⟨a,ha,ha'⟩ := h
  refine ⟨fun x r => star (coord first x) * shiftCoeff first (Cur (a x)) r.1 r.2,
    fun x hx => germ_scale (germ_shift (ha x hx) first) _,?_⟩
  rintro ⟨j,k⟩
  cases first
  · cases k with
    | zero => simpa [coord,shiftEta,lowerShift,constEta] using germ_const 0
    | succ k =>
      simpa [coord,shiftEta,lowerShift,Cur,star_mul,mul_comm,apply_ite] using germ_shift (ha' (j,k)) false
  · cases j with
    | zero => simpa [coord,shiftEta,lowerShift,constEta] using germ_const 0
    | succ j =>
      simpa [coord,shiftEta,lowerShift,Cur,star_mul,mul_comm,apply_ite] using germ_shift (ha' (j,k)) true

def coGram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : ℕ → ℕ → E) : CM :=
  (Matrix.gram ℂ (fun r : Multi => b r.1 r.2)).transpose

theorem coGram_psd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (b : ℕ → ℕ → E) :
    (coGram b).PosSemidef := by
  apply Bidisc.KernelCompactness.psd_of_finite_restrictions
  intro s
  exact (Matrix.posSemidef_gram ℂ (fun i : s => b i.val.1 i.val.2)).transpose

theorem bi_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Pt → E} {b : ℕ → ℕ → E} (hb : Bidisc.FeatureGerm.HasCoefficients F b) :
    Bi (fun x y => ⟪F x,F y⟫_ℂ) (coGram b) := by
  refine ⟨fun x r => ⟪F x,b r.1 r.2⟫_ℂ,fun x _ => germ_inner hb (F x),?_⟩
  intro r
  have hc (x y : E) : star ⟪x,y⟫_ℂ = ⟪y,x⟫_ℂ := inner_conj_symm _ _
  simpa only [coGram, Matrix.transpose_apply,Matrix.gram_apply,hc] using germ_inner hb (b r.1 r.2)

theorem bi_boundary {H : Pt → ℂ} {a : Coeff} (ha : HasBidiscCoefficients H a) :
    Bi (fun x y => star (H x)+H y) (boundary a) := by
  have hr : Bi (fun _ y => H y) (fun r c => if c=(0,0) then a r.1 r.2 else 0) := by
    refine ⟨fun _ r => a r.1 r.2,fun _ _ => ha,fun r => ?_⟩
    simpa only [constEta,apply_ite,star_zero] using germ_const (star (a r.1 r.2))
  have hl : Bi (fun x _ => star (H x)) (fun r c => if r=(0,0) then star (a c.1 c.2) else 0) := by
    refine ⟨fun x r => if r=(0,0) then star (H x) else 0, fun x _ => germ_const _,?_⟩
    intro r; by_cases he : r=(0,0)
    · simpa only [he,if_true,star_star] using ha
    · simpa [he,constEta] using germ_const 0
  change Bi _ (fun r c => (if c=(0,0) then a r.1 r.2 else 0) + (if r=(0,0) then star (a c.1 c.2) else 0))
  simpa only [add_comm] using bi_add hl hr

/-- Subtract the shifted kernel polarization, implementing the Agler factor. -/
theorem bi_defect {K : Kernel} {A : CM} (h : Bi K A) (first : Bool) :
    Bi (fun x y => (1-star (if first then x.1 else x.2)*(if first then y.1 else y.2))* K x y)
      (fun r c => A r c - lowerShift first A r c) := by
  have e := bi_add h (bi_scale (bi_shift h first) (-1))
  have e1 : (fun (x y : Pt) => (1-star (if first then x.1 else x.2)*(if first then y.1 else y.2))* K x y) =
      (fun x y => K x y + (-1)*(star (coord first x)*(coord first y*K x y))) := by
    funext x y; simp only [coord]; ring
  have e2 : (fun (r c : Multi) => A r c - lowerShift first A r c) =
      (fun r c => A r c + (-1)*lowerShift first A r c) := by funext r c; ring
  rw [e1,e2]; exact e

#print axioms bi_shift
#print axioms bi_gram
#print axioms bi_boundary
end Bidisc.CoeffGram
