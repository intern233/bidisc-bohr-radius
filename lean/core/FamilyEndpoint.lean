import FamilyCertificate
open Optim.BohrRadius
namespace BidiscBohr.Original
noncomputable section
set_option maxRecDepth 100000 in
theorem upper_endpoint_family : 1 < familyMaximum hi := by
  have h := family_gt_of_check
    (rows := Upper62Pure.witnessRows) (L := 8933838533737676) (T := 10961456006002847)
    (p := 30282527949098759482183419406317385572566727691172275322575079)
    (q := 100000000000000000000000000000000000000000000000000000000000000) (scale := 1000000000000000000000000000000000000000000000000000000000000000000000) (by decide) (by decide) (by decide) (by decide)
    (by constructor <;> norm_num) Upper62Pure.pureCheck
  have he : hi = (30282527949098759482183419406317385572566727691172275322575079 : ℝ)/100000000000000000000000000000000000000000000000000000000000000 := by norm_num [hi,lowerNumerator]
  rw [he]
  exact h

theorem modelRadius_lt_hi : modelRadius < hi := by
  by_contra! h
  have hunit : hi ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨endpoints_ordered.1.trans endpoints_ordered.2.1,endpoints_ordered.2.2⟩
  have hle := family_strictly_increasing.monotoneOn hunit modelRadius_spec.1 h
  rw [modelRadius_spec.2] at hle
  exact upper_endpoint_family.not_ge hle

theorem main_of_lower_endpoint_angle_and_comparison (lower : familyMaximum lo < 1)
    (angle : AngleTests) (schur : SchurComparison) : MainStatement :=
  main_of_comparison_and_numerics ⟨lower,upper_endpoint_family⟩ angle schur

#print axioms upper_endpoint_family
#print axioms modelRadius_lt_hi
end
end BidiscBohr.Original
