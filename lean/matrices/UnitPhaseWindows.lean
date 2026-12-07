import ConcretePhaseBands
open scoped ComplexConjugate
namespace BidiscBohr.Certificate.Bands
noncomputable section

theorem oriented_involutive (s : Bool) (z : ℂ) : oriented s (oriented s z)=z := by
  cases s <;> simp [oriented]

theorem oriented_xor (s t : Bool) (z : ℂ) : oriented s (oriented t z)=oriented (s.xor t) z := by
  cases s <;> cases t <;> simp [oriented]

/-- The upper-right quadrant has the nonnegative half-angle parameter
b/(1+a), including the points at 0 and pi/2. -/
theorem quadrant_parameter {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a^2+b^2=1) :
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ phasePoint t=⟨a,b⟩ := by
  have ha1 : 0<1+a := by linarith
  have hb1 : b≤1 := by nlinarith [sq_nonneg a,sq_nonneg (b-1)]
  let t := b/(1+a)
  refine ⟨t,div_nonneg hb ha1.le,(div_le_one ha1).mpr (by linarith),?_⟩
  have he : 1+t*t=2/(1+a) := by
    dsimp [t]; field_simp; nlinarith only [hs]
  apply Complex.ext
  · change (1-t*t)/(1+t*t)=a
    rw [he]
    dsimp [t]
    field_simp
    nlinarith only [hs,congrArg (fun v : ℝ => a*v) hs]
  · change (2*t)/(1+t*t)=b
    rw [he]
    dsimp [t]
    field_simp

theorem circle_quadrants (z : ℂ) (hz : ‖z‖=1) :
    ∃ (sign turn : Bool) (t : ℝ), 0≤t ∧ t≤1 ∧
      z=oriented sign (if turn then Complex.I*phasePoint t else phasePoint t) := by
  have hs : z.re^2+z.im^2=1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz,one_pow] at h
    simpa [Complex.normSq_apply,pow_two] using h
  by_cases hy : 0≤z.im <;> by_cases hx : 0≤z.re
  · obtain ⟨t,hl,hh,he⟩ := quadrant_parameter hx hy hs
    exact ⟨false,false,t,hl,hh,by simpa [oriented,he]⟩
  · obtain ⟨t,hl,hh,he⟩ := quadrant_parameter (a:=z.im) (b:=-z.re) hy (by linarith) (by nlinarith only [hs])
    refine ⟨false,true,t,hl,hh,?_⟩
    rw [he]
    apply Complex.ext <;> simp [oriented,Complex.mul_re,Complex.mul_im]
  · obtain ⟨t,hl,hh,he⟩ := quadrant_parameter (a:=z.re) (b:=-z.im) hx (by linarith) (by nlinarith only [hs])
    refine ⟨true,false,t,hl,hh,?_⟩
    rw [he]
    apply Complex.ext <;> simp [oriented]
  · obtain ⟨t,hl,hh,he⟩ := quadrant_parameter (a:=-z.im) (b:=-z.re) (by linarith) (by linarith) (by nlinarith only [hs])
    refine ⟨true,true,t,hl,hh,?_⟩
    rw [he]
    apply Complex.ext <;> simp [oriented,Complex.mul_re,Complex.mul_im]

/-- The three source arcs rejected by the single-phase tests. -/
inductive Outside (lo hi : ℝ) (z : ℂ) : Prop where
  | low (sgn : Bool) (t : ℝ) (h0 : 0≤t) (hl : t≤lo) (hz : z=oriented sgn (phasePoint t))
  | high (sgn : Bool) (t : ℝ) (hh : hi≤t) (h1 : t≤1) (hz : z=oriented sgn (phasePoint t))
  | left (sgn : Bool) (t : ℝ) (h0 : 0≤t) (h1 : t≤1) (hz : z=oriented sgn (Complex.I*phasePoint t))

def Fits (lo hi : ℝ) (z : ℂ) (sgn : Bool) : Prop :=
    ∃ t : ℝ, lo≤t ∧ t≤hi ∧ z=oriented sgn (phasePoint t)

theorem outside_or_fits (z : ℂ) (hz : ‖z‖=1) (lo hi : ℝ) :
    Outside lo hi z ∨ ∃ sgn, Fits lo hi z sgn := by
  obtain ⟨sgn,turn,t,h0,h1,h⟩ := circle_quadrants z hz
  cases turn with
  | true => exact Or.inl (.left sgn t h0 h1 (by simpa using h))
  | false =>
    have he : z=oriented sgn (phasePoint t) := by simpa using h
    by_cases hl : lo≤t
    · by_cases hh : t≤hi
      · exact Or.inr ⟨sgn,t,hl,hh,he⟩
      · exact Or.inl (.high sgn t (le_of_not_ge hh) h1 he)
    · exact Or.inl (.low sgn t h0 (le_of_not_ge hl) he)

def lowerBand (i : Fin 7) : ℝ := ![(3/10:ℝ),11/25,3/10,139/200,6/25,6/25,139/200] i
def upperBand (i : Fin 7) : ℝ := ![(21/50:ℝ),64/125,21/50,191/200,73/200,73/200,191/200] i
def negativeBand (i : Fin 7) : Bool := i=1 ∨ i=4 ∨ i=5
theorem anchor_negative : negativeBand 1=true := by decide

/-- A single global reflection makes the anchor negative. Under this
reflection, either an excluded absolute/relative window occurs or all
seven low phases satisfy their individually signed windows. -/
theorem phase_window_alternative (u : Fin 7 → ℂ) (hu : ∀ i, ‖u i‖=1)
    (excluded : Prop) (observed : Bool → Prop)
    (absolute : ∀ i, Outside (lowerBand i) (upperBand i) (u i) → excluded)
    (relative : ∀ flip i, i≠1 →
      Fits (lowerBand 1) (upperBand 1) (oriented flip (u 1)) true →
      Fits (lowerBand i) (upperBand i) (oriented flip (u i)) (!(negativeBand i)) → excluded)
    (good : ∀ flip, (∀ i, Fits (lowerBand i) (upperBand i) (oriented flip (u i)) (negativeBand i)) →
      observed flip) : excluded ∨ ∃ flip, observed flip := by
  classical
  by_cases ex : excluded
  · exact Or.inl ex
  right
  have all (i : Fin 7) := (outside_or_fits (u i) (hu i) (lowerBand i) (upperBand i)).resolve_left
    (fun h => ex (absolute i h))
  choose signs pars lo hi eqn using all
  let flip := !(signs 1)
  have hs (i : Fin 7) :
      Fits (lowerBand i) (upperBand i) (oriented flip (u i)) (flip.xor (signs i)) :=
    ⟨pars i,lo i,hi i,by rw [eqn i,oriented_xor]⟩
  have anchor : flip.xor (signs 1)=true := by dsimp [flip]; cases signs 1 <;> rfl
  refine ⟨flip,good flip (fun i => ?_)⟩
  by_cases h : flip.xor (signs i)=negativeBand i
  · simpa only [h] using hs i
  · have wrong : flip.xor (signs i)= !(negativeBand i) := by
      cases hx : flip.xor (signs i) <;> cases hn : negativeBand i <;> simp_all
    have hn : i≠1 := by rintro rfl; exact h (anchor.trans anchor_negative.symm)
    exact (ex (relative flip i hn (by simpa only [anchor] using hs 1)
      (by simpa only [wrong] using hs i))).elim

end
end BidiscBohr.Certificate.Bands
