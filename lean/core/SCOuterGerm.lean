import SCReferenceProduct
import BidiscConvolution
open Optim.BohrRadius Bidisc.CoeffGram
namespace BidiscBohr.SC
open SupportLayers
noncomputable section

def refDen (p : ℂ × ℂ) : ℂ :=
 ratDen (-(Real.cos referenceAngle:ℂ)) (-(Real.cos referenceAngle:ℂ)) 1 p.1 p.2

private theorem coeff_one_inverse (c : ℝ) (j k : ℕ) :
    ratCoeff 1 0 0 0 (-(c:ℂ)) (-(c:ℂ)) 1 j k = (reciprocalCoeff c j k:ℂ) := by
  induction j,k using ratCoeff.induct with
  | case1 => simp [ratCoeff,reciprocalCoeff]
  | case2 j ih =>
    rw [ratCoeff.eq_2,ih]
    cases j <;> simp [reciprocalCoeff,pow_succ] <;> ring
  | case3 k ih =>
    rw [ratCoeff.eq_3,ih]
    cases k <;> simp [reciprocalCoeff,pow_succ] <;> ring
  | case4 j k a b e =>
    rw [ratCoeff.eq_4,a,b,e,reciprocalCoeff]
    simp <;> ring

theorem reciprocal_germ :
    HasBidiscCoefficients (fun p => (refDen p)⁻¹)
      (fun j k => (reciprocalCoeff (Real.cos referenceAngle) j k:ℂ)) := by
  rw [← show ratCoeff 1 0 0 0 (-(Real.cos referenceAngle:ℂ)) (-(Real.cos referenceAngle:ℂ)) 1 =
    (fun j k => (reciprocalCoeff (Real.cos referenceAngle) j k:ℂ)) from funext fun j => funext fun k => coeff_one_inverse _ j k]
  simpa only [ratNum,zero_mul,add_zero,one_div,refDen]
    using hasBidiscCoefficients_rat 1 0 0 0 (-(Real.cos referenceAngle:ℂ)) (-(Real.cos referenceAngle:ℂ)) 1

private theorem sum_range_complex (n : ℕ) (f : ℕ→ℝ) :
    ((((List.range n).map f).sum:ℝ):ℂ) = ∑ i ∈ Finset.range n, (f i:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

private theorem range_form {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ,Finset.sum_range_succ,ih]

theorem square_germ :
    HasBidiscCoefficients (fun p => (refDen p)⁻¹*(refDen p)⁻¹)
      (fun j k => (referenceSquare j k:ℂ)) := by
  convert germ_mul reciprocal_germ reciprocal_germ using 1
  funext j k
  simp only [referenceSquare,rectIndices,List.map_flatMap,List.map_map,Function.comp_def,
    flatMap_sum,sum_range_complex,range_form,Complex.ofReal_sum,Complex.ofReal_mul,scalarConv]

private def lagC (f : Coeff) (a b j k : ℕ) : ℂ :=
 if a≤j ∧ b≤k then f (j-a) (k-b) else 0

private theorem monomial_shift {f : ℂ × ℂ→ℂ} {c : Coeff} (h : HasBidiscCoefficients f c) (a b : ℕ) :
    HasBidiscCoefficients (fun p => p.1^a*p.2^b*f p) (lagC c a b) := by
  induction a with
  | zero =>
    induction b with
    | zero =>
      rw [show lagC c 0 0 = c by funext _ _; simp [lagC]]
      simpa using h
    | succ b ih =>
      convert germ_shift ih false using 1
      · funext p; simp; ring
      · funext j k
        cases k with
        | zero => simp [shiftCoeff,lagC]
        | succ k => simp [shiftCoeff,lagC]
  | succ a ih =>
    convert germ_shift ih true using 1
    · funext p; simp; ring
    · funext j k
      cases j with
      | zero => simp [shiftCoeff,lagC]
      | succ j => simp [shiftCoeff,lagC]

private theorem list_germ {α : Type*} (l : List α) (f : α → ℂ × ℂ→ℂ) (c : α → Coeff)
    (h : ∀ t, HasBidiscCoefficients (f t) (c t)) :
    HasBidiscCoefficients (fun p => (l.map (fun t => f t p)).sum)
      (fun j k => (l.map (fun t => c t j k)).sum) := by
  induction l with
  | nil =>
    have he : constCoeff 0=(fun _ _ => (0:ℂ)) := by funext _ _; simp [constCoeff]
    simpa only [he,List.map_nil,List.sum_nil] using germ_const (0:ℂ)
  | cons a l ih => exact germ_add (h a) ih

def referenceFunction (i j : ℕ) (p : ℂ × ℂ) : ℂ :=
 (1/2)*(((xPositions i).flatMap fun x => (yPositions j).map fun y =>
   (xSparse i x*ySparse j y) * (p.1^(x.1+y.1)*p.2^(x.2+y.2)*((refDen p)⁻¹*(refDen p)⁻¹)))).sum

theorem sparse_product_germ (i j : ℕ) :
    HasBidiscCoefficients (referenceFunction i j) (fun a b => referenceProduct a b i j) := by
  let cf (x y : ℕ × ℕ) (a b : ℕ) := (xSparse i x*ySparse j y)*squareLag a b (x.1+y.1) (x.2+y.2)
  let fn (x y : ℕ × ℕ) (p : ℂ × ℂ) := (xSparse i x*ySparse j y) *
      (p.1^(x.1+y.1)*p.2^(x.2+y.2)*((refDen p)⁻¹*(refDen p)⁻¹))
  have hs (x y : ℕ × ℕ) : HasBidiscCoefficients (fn x y) (cf x y) :=
    germ_scale (monomial_shift square_germ _ _) _
  have h := list_germ (xPositions i) (fun x p => ((yPositions j).map fun y => fn x y p).sum)
    (fun x a b => ((yPositions j).map fun y => cf x y a b).sum)
    (fun x => list_germ (yPositions j) (fn x) (cf x) (hs x))
  change HasBidiscCoefficients (fun p => referenceFunction i j p) _
  simpa only [referenceFunction,referenceProduct,flatMap_sum,cf,fn] using germ_scale h (1/2:ℂ)

#print axioms sparse_product_germ
end
end BidiscBohr.SC
