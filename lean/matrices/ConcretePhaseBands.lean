import ArcDistance
import DiskCoercivity
open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
namespace BidiscBohr.Certificate.Bands
noncomputable section
def oriented (s : Bool) (z : ℂ) := if s then conj z else z
theorem oriented_dist (s : Bool) (r : ℝ) (z w : ℂ) :
    ‖oriented s z - r • oriented s w‖ = ‖z - r • w‖ := by
  cases s with
  | false => rfl
  | true =>
    change ‖conj z - r • conj w‖ = _
    rw [← Complex.norm_conj (z-r • w)]
    simp [Complex.real_smul]

theorem distance3 {t : ℝ} (hl : (3/10:ℝ) ≤ t) (hh : t ≤ (21/50:ℝ)) :
    ‖oriented false (phasePoint t) - (13/20:ℝ) • oriented false (phasePoint (9/25:ℝ))‖ ≤ (360696471/1000000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(3/10:ℝ)) (b:=(21/50:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center3 : (13/20:ℝ) • oriented false (phasePoint (9/25:ℝ)) =
    (⟨(884/1765:ℝ),(585/1412:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower3 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (3/10:ℝ) ≤ t) (hh : t ≤ (21/50:ℝ)) :
    ((B + F (oriented false (phasePoint t))) -
      ((639303529/1000000000:ℝ) • B + F (⟨(884/1765:ℝ),(585/1412:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance3 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (10696471/1000000000:ℝ)
    (oriented false (phasePoint t)) (oriented false (phasePoint (9/25:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center3,map_smul]
  convert hr using 1
  have hcoef : (639303529/1000000000:ℝ) • B = (13/20:ℝ) • B - (10696471/1000000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance4 {t : ℝ} (hl : (11/25:ℝ) ≤ t) (hh : t ≤ (64/125:ℝ)) :
    ‖oriented true (phasePoint t) - (13/20:ℝ) • oriented true (phasePoint (119/250:ℝ))‖ ≤ (44159083/125000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(11/25:ℝ)) (b:=(64/125:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center4 : (13/20:ℝ) • oriented true (phasePoint (119/250:ℝ)) =
    (⟨(48339/117940:ℝ),(-2975/5897:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower4 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (11/25:ℝ) ≤ t) (hh : t ≤ (64/125:ℝ)) :
    ((B + F (oriented true (phasePoint t))) -
      ((80840917/125000000:ℝ) • B + F (⟨(48339/117940:ℝ),(-2975/5897:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance4 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (409083/125000000:ℝ)
    (oriented true (phasePoint t)) (oriented true (phasePoint (119/250:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center4,map_smul]
  convert hr using 1
  have hcoef : (80840917/125000000:ℝ) • B = (13/20:ℝ) • B - (409083/125000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance5 {t : ℝ} (hl : (3/10:ℝ) ≤ t) (hh : t ≤ (21/50:ℝ)) :
    ‖oriented false (phasePoint t) - (13/20:ℝ) • oriented false (phasePoint (9/25:ℝ))‖ ≤ (360696471/1000000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(3/10:ℝ)) (b:=(21/50:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center5 : (13/20:ℝ) • oriented false (phasePoint (9/25:ℝ)) =
    (⟨(884/1765:ℝ),(585/1412:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower5 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (3/10:ℝ) ≤ t) (hh : t ≤ (21/50:ℝ)) :
    ((B + F (oriented false (phasePoint t))) -
      ((639303529/1000000000:ℝ) • B + F (⟨(884/1765:ℝ),(585/1412:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance5 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (10696471/1000000000:ℝ)
    (oriented false (phasePoint t)) (oriented false (phasePoint (9/25:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center5,map_smul]
  convert hr using 1
  have hcoef : (639303529/1000000000:ℝ) • B = (13/20:ℝ) • B - (10696471/1000000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance6 {t : ℝ} (hl : (139/200:ℝ) ≤ t) (hh : t ≤ (191/200:ℝ)) :
    ‖oriented false (phasePoint t) - (13/20:ℝ) • oriented false (phasePoint (33/40:ℝ))‖ ≤ (46792349/125000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(139/200:ℝ)) (b:=(191/200:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center6 : (13/20:ℝ) • oriented false (phasePoint (33/40:ℝ)) =
    (⟨(6643/53780:ℝ),(1716/2689:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower6 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (139/200:ℝ) ≤ t) (hh : t ≤ (191/200:ℝ)) :
    ((B + F (oriented false (phasePoint t))) -
      ((78207651/125000000:ℝ) • B + F (⟨(6643/53780:ℝ),(1716/2689:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance6 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (3042349/125000000:ℝ)
    (oriented false (phasePoint t)) (oriented false (phasePoint (33/40:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center6,map_smul]
  convert hr using 1
  have hcoef : (78207651/125000000:ℝ) • B = (13/20:ℝ) • B - (3042349/125000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance7 {t : ℝ} (hl : (6/25:ℝ) ≤ t) (hh : t ≤ (73/200:ℝ)) :
    ‖oriented true (phasePoint t) - (13/20:ℝ) • oriented true (phasePoint (121/400:ℝ))‖ ≤ (90587677/250000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(6/25:ℝ)) (b:=(73/200:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center7 : (13/20:ℝ) • oriented true (phasePoint (121/400:ℝ)) =
    (⟨(1889667/3492820:ℝ),(-62920/174641:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower7 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (6/25:ℝ) ≤ t) (hh : t ≤ (73/200:ℝ)) :
    ((B + F (oriented true (phasePoint t))) -
      ((159412323/250000000:ℝ) • B + F (⟨(1889667/3492820:ℝ),(-62920/174641:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance7 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (3087677/250000000:ℝ)
    (oriented true (phasePoint t)) (oriented true (phasePoint (121/400:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center7,map_smul]
  convert hr using 1
  have hcoef : (159412323/250000000:ℝ) • B = (13/20:ℝ) • B - (3087677/250000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance8 {t : ℝ} (hl : (6/25:ℝ) ≤ t) (hh : t ≤ (73/200:ℝ)) :
    ‖oriented true (phasePoint t) - (13/20:ℝ) • oriented true (phasePoint (121/400:ℝ))‖ ≤ (90587677/250000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(6/25:ℝ)) (b:=(73/200:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center8 : (13/20:ℝ) • oriented true (phasePoint (121/400:ℝ)) =
    (⟨(1889667/3492820:ℝ),(-62920/174641:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower8 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (6/25:ℝ) ≤ t) (hh : t ≤ (73/200:ℝ)) :
    ((B + F (oriented true (phasePoint t))) -
      ((159412323/250000000:ℝ) • B + F (⟨(1889667/3492820:ℝ),(-62920/174641:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance8 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (3087677/250000000:ℝ)
    (oriented true (phasePoint t)) (oriented true (phasePoint (121/400:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center8,map_smul]
  convert hr using 1
  have hcoef : (159412323/250000000:ℝ) • B = (13/20:ℝ) • B - (3087677/250000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel

theorem distance9 {t : ℝ} (hl : (139/200:ℝ) ≤ t) (hh : t ≤ (191/200:ℝ)) :
    ‖oriented false (phasePoint t) - (13/20:ℝ) • oriented false (phasePoint (33/40:ℝ))‖ ≤ (46792349/125000000:ℝ) := by
  rw [oriented_dist]
  apply phaseDistance_endpoints (a:=(139/200:ℝ)) (b:=(191/200:ℝ))
  all_goals first | exact hl | exact hh | (rw [phaseDistance_formula]; norm_num) | norm_num

theorem center9 : (13/20:ℝ) • oriented false (phasePoint (33/40:ℝ)) =
    (⟨(6643/53780:ℝ),(1716/2689:ℝ)⟩ : ℂ) := by
  apply Complex.ext <;> norm_num [oriented,phasePoint,Complex.smul_re,Complex.smul_im]

theorem lower9 {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ)
    (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) (hcircle : ∀ w : ℂ, ‖w‖=1 → (B+F w).PosSemidef)
    {t : ℝ} (hl : (139/200:ℝ) ≤ t) (hh : t ≤ (191/200:ℝ)) :
    ((B + F (oriented false (phasePoint t))) -
      ((78207651/125000000:ℝ) • B + F (⟨(6643/53780:ℝ),(1716/2689:ℝ)⟩ : ℂ))).PosSemidef := by
  have hd := distance9 hl hh
  have hr := phase_coercivity B F hcircle (13/20:ℝ) (3042349/125000000:ℝ)
    (oriented false (phasePoint t)) (oriented false (phasePoint (33/40:ℝ))) (by convert hd using 1 <;> norm_num)
  rw [← center9,map_smul]
  convert hr using 1
  have hcoef : (78207651/125000000:ℝ) • B = (13/20:ℝ) • B - (3042349/125000000:ℝ) • B := by
    rw [← sub_smul]
    norm_num
  rw [hcoef,smul_add]
  abel
end
end BidiscBohr.Certificate.Bands
