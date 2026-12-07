import PolarHomogeneous
import GaugeMoments

noncomputable section
namespace Bohr135.Polar
open Bidisc.Agler ComplexConjugate
open scoped InnerProductSpace

def rotStep (c s : ℝ) (z w : ℂ) : Plane →L[ℂ] Plane :=
  realRotation c s*pencil (E:=ℂ) (F:=ℂ) z w

private theorem fst_step (c s : ℝ) (z w : ℂ) (x : Plane) :
    (rotStep c s z w x).fst=c*z*x.fst-s*w*x.snd := by
  change (c:ℂ)*(z*x.fst)+(-(s:ℂ))*(w*x.snd)=_
  ring
private theorem snd_step (c s : ℝ) (z w : ℂ) (x : Plane) :
    (rotStep c s z w x).snd=s*z*x.fst+c*w*x.snd := by
  change (s:ℂ)*(z*x.fst)+(c:ℂ)*(w*x.snd)=_
  ring

theorem rot_cayley (c s : ℝ) (hcs : c^2+s^2=1) (z w : ℂ) (x : Plane) :
    let T := rotStep c s z w
    T (T x) = ((c:ℂ)*(z+w)) • (T x) - (z*w) • x := by
  have hc : (c:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast hcs
  apply (WithLp.equiv 2 _).injective
  apply Prod.ext
  · change (rotStep c s z w (rotStep c s z w x)).fst = _*(rotStep c s z w x).fst - _*x.fst
    simp only [fst_step,snd_step]
    linear_combination -z*w*x.fst*hc
  · change (rotStep c s z w (rotStep c s z w x)).snd = _*(rotStep c s z w x).snd - _*x.snd
    simp only [fst_step,snd_step]
    linear_combination -z*w*x.snd*hc

theorem rotation_moments (c s : ℝ) (hcs : c^2+s^2=1) (z w : ℂ) (v : Plane)
    (hv : ‖v‖=1) (n : ℕ) (hn : 0<n) :
    ⟪v,((rotStep c s z w)^n) v⟫_ℂ=layer (observedCoeff c s v.fst v.snd) z w n := by
  let f (m : ℕ) := ⟪v,((rotStep c s z w)^m) v⟫_ℂ
  let d := layer (inv c) z w
  let tr := (c:ℂ)*(z+w)
  let det := z*w
  have hm (m : ℕ) : f (m+2)=tr*f (m+1)-det*f m := by
    dsimp only [f,tr,det]
    rw [pow_succ',pow_succ']
    change ⟪v, (rotStep c s z w) ((rotStep c s z w) (((rotStep c s z w)^m) v))⟫_ℂ=_
    rw [rot_cayley c s hcs,inner_sub_right,inner_smul_right,inner_smul_right]
    rfl
  have f0 : f 0=1 := by
    change ⟪v,v⟫_ℂ=1
    rw [inner_self_eq_norm_sq_to_K,hv]
    norm_num
  have f1 : f 1=numZ c s v.fst v.snd*z+numW c s v.fst v.snd*w := by
    dsimp only [f]
    rw [pow_one,WithLp.prod_inner_apply]
    change (rotStep c s z w v).fst*conj v.fst+(rotStep c s z w v).snd*conj v.snd=_
    rw [fst_step,snd_step]
    simp only [numZ,numW,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    ring
  have dl := inv_initial c z w
  have d0 : d 0=1 := dl.1
  have d1 : d 1=tr := dl.2
  have dr (m : ℕ) : d (m+2)=tr*d (m+1)-det*d m := inv_recurrence c z w m
  let e := f 1-tr
  have F (m : ℕ) : f (m+1)=d (m+1)+e*d m ∧ f (m+2)=d (m+2)+e*d (m+1) := by
    induction m with
    | zero =>
      constructor
      · change f 1=d 1+e*d 0
        rw [d0,d1]; dsimp only [e]; ring
      · change f 2=d 2+e*d 1
        rw [hm 0,dr 0,f0,d0,d1]; dsimp only [e]; ring
    | succ m ih =>
      refine ⟨ih.2,?_⟩
      change f (m+2+1)=d (m+2+1)+e*d (m+2)
      rw [hm (m+1),dr (m+1),ih.1,ih.2,dr m]
      ring
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => exact f1.trans (observed_one _ _ _ _ _ _).symm
    | succ n =>
      rw [observed_recurrence]
      change f (n+2)=_
      rw [(F n).2,dr n]
      dsimp only [e]
      rw [f1]
      ring

#print axioms rot_cayley
#print axioms rotation_moments
end Bohr135.Polar
