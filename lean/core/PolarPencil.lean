import PolarCross

namespace Bohr135.Bootstrap
variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]

/-- Multiplication by a contractive coordinate pencil that preserves the active
projection transports both cross bounds and the in-plane polar error. -/
theorem polar_pencil_bounds (P Q W V Z : A) (hp : P*P=P) (hq : Q*Q=Q)
    (hsp : star P=P) (hsq : star Q=Q) (hs : P+Q=1)
    (hW : star W*W=1) (hW' : W*star W=1) (hV : star V*V=P) (hV' : V*star V=P)
    (hA : ‖P*W*P‖≤1) (hnW : ‖W‖≤1) (hnV : ‖V‖≤1) {t : ℝ} (ht : 0≤t)
    (hprox : ‖P*W*P-V‖≤t) (hZ : ‖Z‖≤1) (hz : Z*P=P*Z) :
    ‖W*Z‖≤1 ∧ ‖V*Z‖≤1 ∧ ‖Q*(W*Z)*P‖≤Real.sqrt (2*t) ∧
      ‖P*(W*Z)*Q‖≤Real.sqrt (2*t) ∧ ‖P*(W*Z)*P-V*Z‖≤t := by
  obtain ⟨h₀,h₁⟩ := polar_cross_bounds P Q W V hp hq hsp hsq hs hW hW' hV hV' hA hnV ht hprox
  have mc (B : A) : ‖B*Z‖≤‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hZ)
  have eQ : Q=1-P := by rw [← hs]; abel
  have hzq : Z*Q=Q*Z := by rw [eQ,mul_sub,sub_mul,mul_one,one_mul,hz]
  refine ⟨(mc _).trans hnW,(mc _).trans hnV,?_,?_,?_⟩
  · simpa only [mul_assoc,hz] using (mc (Q*W*P)).trans h₀
  · simpa only [mul_assoc,hzq] using (mc (P*W*Q)).trans h₁
  · simpa only [sub_mul,mul_assoc,hz] using (mc (P*W*P-V)).trans hprox

#print axioms polar_pencil_bounds
end Bohr135.Bootstrap
