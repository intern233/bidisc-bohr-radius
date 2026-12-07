import PhaseProjection
import SwapPhaseTarget
open scoped ComplexOrder MatrixOrder BigOperators
namespace BidiscBohr.Certificate.Frozen
open Bohr135.Sector Bidisc.CoeffGram Bands
noncomputable section

def swap7 (k : Fin 7) : Fin 7 := ![2,1,0,6,5,4,3] k
theorem swap7_spec (k : Fin 7) :
    swap7 (swap7 k)=k ∧ swap66 (bandMode k)=bandMode (swap7 k) ∧
    lowerBand (swap7 k)=lowerBand k ∧ upperBand (swap7 k)=upperBand k ∧
    negativeBand (swap7 k)=negativeBand k := by fin_cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩
theorem swap7_ne {k : Fin 7} (h : k≠1) : swap7 k≠1 := by
  intro hx
  have := congrArg swap7 hx
  apply h
  simpa only [(swap7_spec k).1,show swap7 1=1 from rfl] using this

/-- Every unit phase, including phases chosen as 1 at zero coefficients, is
covered by the two original shift inequalities or by one common observed sector. -/
theorem complete_phase_alternative (hs : ZInvariant) (hc : ∀ k,(originalCube true k).PosDef)
    (vr : AcceptedRows) (pr : AcceptedProjection) (u : Fin 66 → ℂ) (hu : ∀ i,‖u i‖=1) :
    FrozenPhaseAlternative u := by
  let v := fun k => u (bandMode k)
  apply phase_window_alternative v (fun k => hu _) (∀ b,Excl u b)
    (fun f => (∀ b,Pred u f b) ∧ (∀ b,Proj u b))
  · intro k h b
    cases b with
    | true => exact one_abs_bad hc vr u hu k h
    | false =>
      apply swap_excl hs
      apply one_abs_bad hc vr (fun i => u (swap66 i)) (fun i => hu _) (swap7 k)
      simpa only [(swap7_spec k).2.2.1,(swap7_spec k).2.2.2.1,(swap7_spec (swap7 k)).2.1,
        (swap7_spec k).1,v] using h
  · intro f k hk h1 hk' b
    apply reflect_excl f
    cases b with
    | true =>
      exact one_rel_bad hc vr (fun i => oriented f (u i)) (fun i => oriented_unit f (hu _)) k hk h1 hk'
    | false =>
      apply swap_excl hs
      apply one_rel_bad hc vr (fun i => oriented f (u (swap66 i))) (fun i => oriented_unit f (hu _)) (swap7 k) (swap7_ne hk)
      · exact h1
      · simpa only [(swap7_spec k).2.2.1,(swap7_spec k).2.2.2.1,(swap7_spec (swap7 k)).2.1,
          (swap7_spec k).1,(swap7_spec k).2.2.2.2,v] using hk'
  · intro f h
    have h1 := h 1
    rw [anchor_negative] at h1
    constructor
    · intro b
      apply reflect_pred f
      cases b with
      | true => exact one_observe hc vr _ (fun i => oriented_unit f (hu _)) h1
      | false =>
        apply swap_pred hs
        exact one_observe hc vr _ (fun i => oriented_unit f (hu _)) h1
    · intro b
      apply reflect_proj f
      cases b with
      | true => exact one_project hc pr _ (fun i => oriented_unit f (hu _)) h
      | false =>
        apply swap_proj hs
        apply one_project hc pr _ (fun i => oriented_unit f (hu _))
        intro k
        simpa only [v,(swap7_spec k).2.1,(swap7_spec k).2.2.1,(swap7_spec k).2.2.2.1,
          (swap7_spec k).2.2.2.2] using h (swap7 k)
#print axioms complete_phase_alternative
end
end BidiscBohr.Certificate.Frozen
