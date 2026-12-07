import ArcPacketSemantics
import PhaseArcCertificate
open scoped BigOperators MatrixOrder ComplexOrder
namespace BidiscBohr.Certificate.ArcPacket
open BidiscBohr.Certificate
noncomputable section
def sane (a : Arc) : Prop := 0≤(a.lo:ℝ) ∧ (a.lo:ℝ)<a.hi
def curve (a : Arc) (t : ℝ) : ℂ := rotatePhase a (phasePoint t)

theorem half_bounds (a : Arc) (h : sane a) : sane (firstHalf a) ∧ sane (secondHalf a) := by
  rcases h with ⟨h,hh⟩
  simp only [sane,firstHalf,secondHalf,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  exact ⟨⟨h,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem curve_first (a : Arc) (t : ℝ) : curve (firstHalf a) t=curve a t := rfl
theorem curve_second (a : Arc) (t : ℝ) : curve (secondHalf a) t=curve a t := rfl

theorem root_continuous {V : Row → Prop} {row : Nat → Option Row} (obs : Bool) (m n : Nat)
    (P : ℂ → ℂ → Prop) (hrecord : ∀ i v,row i=some v → V v)
    (cell : ∀ a b : Arc,sane a → sane b → (∀ v∈expected obs m n a b,V v) →
      ∀ x y : ℝ,(a.lo:ℝ)≤x → x≤a.hi → (b.lo:ℝ)≤y → y≤b.hi → P (curve a x) (curve b y))
    (t : Tree) (a b : Arc) (ha : sane a) (hb : sane b)
    (ok : checkTree row obs m n t a b=true)
    (x y : ℝ) (hl : (a.lo:ℝ)≤x) (hh : x≤a.hi) (hl' : (b.lo:ℝ)≤y) (hh' : y≤b.hi) :
    P (curve a x) (curve b y) := by
  induction t generalizing a b with
  | leaf ids =>
    exact cell a b ha hb (checkedTree_valid hrecord _ _ _ (.leaf ids) _ _ ok) x y hl hh hl' hh'
  | first l r il ir =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total x (((a.lo+a.hi)/2:Rat):ℝ) with h|h
    · exact il (firstHalf a) b (half_bounds a ha).1 hb h1 hl h hl' hh'
    · exact ir (secondHalf a) b (half_bounds a ha).2 hb h2 h hh hl' hh'
  | second l r il ir =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total y (((b.lo+b.hi)/2:Rat):ℝ) with h|h
    · exact il a (firstHalf b) ha (half_bounds b hb).1 h1 hl hh hl' h
    · exact ir a (secondHalf b) ha (half_bounds b hb).2 h2 hl hh h hh'

theorem root_single_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (F : ℂ →ₗ[ℝ] Matrix ι ι ℂ) {row : Nat → Option Row} (obs : Bool) (m : Nat)
    (hv : ∀ i v,row i=some v → v.observer=obs → v.firstMode=m → v.secondMode=0 →
      (D+F (pointC v.firstPhase)).PosSemidef)
    (t : Tree) (a b : Arc) (ha : sane a) (hb : sane b)
    (ok : checkTree row obs m 0 t a b=true) (x : ℝ) (hl : (a.lo:ℝ)≤x) (hh : x≤a.hi) :
    (D+F (curve a x)).PosSemidef := by
  let V (v : Row) := v.observer=obs → v.firstMode=m → v.secondMode=0 → (D+F (pointC v.firstPhase)).PosSemidef
  apply root_continuous (V:=V) obs m 0 (fun z _ => (D+F z).PosSemidef) hv _ t a b ha hb ok x b.lo hl hh (le_refl _) hb.2.le
  intro a b ha hb hs x y hl hh hl' hh'
  have hver (v : Point) (hv : v∈vertices a) : (D+F (pointC v)).PosSemidef := by
    have hmem : (⟨obs,m,0,v,(0,0)⟩ : Row) ∈ expected obs m 0 a b := by
      simp only [expected,if_pos rfl,List.mem_flatMap]
      exact ⟨v,hv,by simp⟩
    exact hs _ hmem rfl rfl rfl
  exact phase_triangle D F (arc_triangle a ha.1 ha.2 hl hh)
    (hver _ (by simp [vertices])) (hver _ (by simp [vertices])) (hver _ (by simp [vertices]))

set_option maxHeartbeats 1500000 in
theorem root_pair_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Matrix ι ι ℂ) (F G : ℂ →ₗ[ℝ] Matrix ι ι ℂ) {row : Nat → Option Row} (obs : Bool) (m n : Nat)
    (hn : n≠0) (hv : ∀ i v,row i=some v → v.observer=obs → v.firstMode=m → v.secondMode=n →
      (D+F (pointC v.firstPhase)+G (pointC v.secondPhase)).PosSemidef)
    (t : Tree) (a b : Arc) (ha : sane a) (hb : sane b)
    (ok : checkTree row obs m n t a b=true) (x y : ℝ) (hl : (a.lo:ℝ)≤x) (hh : x≤a.hi)
    (hl' : (b.lo:ℝ)≤y) (hh' : y≤b.hi) :
    (D+F (curve a x)+G (curve b y)).PosSemidef := by
  let V (v : Row) := v.observer=obs → v.firstMode=m → v.secondMode=n →
    (D+F (pointC v.firstPhase)+G (pointC v.secondPhase)).PosSemidef
  apply root_continuous (V:=V) obs m n (fun z w => (D+F z+G w).PosSemidef) hv _ t a b ha hb ok x y hl hh hl' hh'
  intro a b ha hb hs x y hl hh hl' hh'
  have hver (v : Point) (hv : v∈vertices a) (w : Point) (hw : w∈vertices b) :
      (D+F (pointC v)+G (pointC w)).PosSemidef := by
    have hmem : (⟨obs,m,n,v,w⟩ : Row) ∈ expected obs m n a b := by
      simp only [expected,if_neg hn,List.mem_flatMap,List.mem_map]
      exact ⟨v,hv,w,hw,rfl⟩
    exact hs _ hmem rfl rfl rfl
  apply phase_triangle_pair D F G (arc_triangle a ha.1 ha.2 hl hh) (arc_triangle b hb.1 hb.2 hl' hh')
  intro a' ha' b' hb'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha' hb'
  rcases ha' with rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl <;> apply hver <;> simp [vertices]
end
end BidiscBohr.Certificate.ArcPacket
