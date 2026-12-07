import AnchorModel

namespace BidiscBohr.Anchor

def xdata (s : Array (Array Cell)) (j k : ℕ) := (cell s j k).x
def ydata (s : Array (Array Cell)) (j k : ℕ) := (cell s j k).y
def forceX (p : Params) (j k : ℕ) : ℤ :=
  (if j+k=1 then p.scale*p.a else 0) - (if j=1 ∧ k=1 then 2*p.e*p.scale else 0)
def forceY (p : Params) (j k : ℕ) : ℤ := if j+k=1 then p.scale*p.b else 0

private theorem checked_integer (p : Params) (s : Array (Array Cell)) (j k : ℕ)
    (h : testCell p s j k = true) :
    |p.d*xdata s j k-(p.a*(left (xdata s) j k+down (xdata s) j k)
       -p.e*diag (xdata s) j k+forceX p j k)|≤p.d ∧
    |p.d*ydata s j k-(p.a*(left (ydata s) j k+down (ydata s) j k)
       -p.e*diag (ydata s) j k+forceY p j k)|≤p.d ∧
    ((cell s j k).m:ℤ)^2 ≤ (xdata s j k)^2+(ydata s j k)^2 ∧
    (xdata s j k)^2+(ydata s j k)^2 < (((cell s j k).m:ℤ)+1)^2 := by
  have hdx : (default : Cell).x=0 := rfl
  have hdy : (default : Cell).y=0 := rfl
  cases j <;> cases k <;>
    simpa [hdx,hdy,testCell, xdata,ydata,left,down,diag,forceX,forceY,sub_eq_add_neg,add_assoc] using h

private theorem cast_left (f : ℕ → ℕ → ℤ) (j k : ℕ) :
    ((left f j k:ℤ):ℝ)=left (fun i l => (f i l:ℝ)) j k := by
  by_cases j=0 <;> simp [left, *]
private theorem cast_down (f : ℕ → ℕ → ℤ) (j k : ℕ) :
    ((down f j k:ℤ):ℝ)=down (fun i l => (f i l:ℝ)) j k := by
  by_cases k=0 <;> simp [down, *]
private theorem cast_diag (f : ℕ → ℕ → ℤ) (j k : ℕ) :
    ((diag f j k:ℤ):ℝ)=diag (fun i l => (f i l:ℝ)) j k := by
  by_cases j=0 ∨ k=0 <;> simp [diag, *]

def Solves (p : Params) (F : ℕ → ℕ → ℝ) (src : ℕ → ℕ → ℤ) : Prop :=
  ∀ j k, (p.d:ℝ)*F j k =
    p.a*(left F j k+down F j k)-p.e*diag F j k+(src j k:ℝ)

private theorem stable_coord (p : Params) (N : ℕ) (f : ℕ → ℕ → ℤ) (F : ℕ → ℕ → ℝ)
    (src : ℕ → ℕ → ℤ) (H : Solves p F src) (ha : 0≤p.a) (he : 0≤p.e)
    (hd : 0<p.d) (hc : 3*(2*p.a+p.e) ≤ 2*p.d)
    (h : ∀ j k, j+k ≤ N →
      |p.d*f j k-(p.a*(left f j k+down f j k)-p.e*diag f j k+src j k)|≤p.d)
    (j k : ℕ) (hn : j+k≤N) : |F j k-(f j k:ℝ)|≤3 := by
  apply abs_error_le_three _ N p.a p.e p.d (by exact_mod_cast ha) (by exact_mod_cast he)
    (by exact_mod_cast hd) (by exact_mod_cast hc) _ j k hn
  intro i l hil
  have hreal := (Int.cast_le (R:=ℝ)).mpr (h i l hil)
  push_cast at hreal
  rw [cast_left,cast_down,cast_diag] at hreal
  have hF := H i l
  have hL : left (fun j k => F j k-(f j k:ℝ)) i l =
      left F i l-left (fun j k => (f j k:ℝ)) i l := by by_cases i=0 <;> simp [left, *]
  have hD : down (fun j k => F j k-(f j k:ℝ)) i l =
      down F i l-down (fun j k => (f j k:ℝ)) i l := by by_cases l=0 <;> simp [down, *]
  have hG : diag (fun j k => F j k-(f j k:ℝ)) i l =
      diag F i l-diag (fun j k => (f j k:ℝ)) i l := by by_cases i=0 ∨ l=0 <;> simp [diag, *]
  change |(p.d:ℝ)*(F i l-(f i l:ℝ)) - _ + _| ≤ _
  rw [hL,hD,hG,mul_sub,hF]
  rw [← abs_neg] at hreal
  convert! hreal using 2 <;> ring

theorem cells_enclose_norm (p : Params) (s : Array (Array Cell)) (N : ℕ) (F : ℕ → ℕ → ℂ)
    (hx : Solves p (fun j k => (F j k).re) (forceX p))
    (hy : Solves p (fun j k => (F j k).im) (forceY p))
    (ha : 0≤p.a) (he : 0≤p.e) (hd : 0<p.d) (hc : 3*(2*p.a+p.e) ≤ 2*p.d)
    (h : ∀ n ≤ N, rowOK p s n = true) (j k : ℕ) (hn : j+k≤N) :
    |‖F j k‖-((cell s j k).m:ℝ)|≤7 := by
  have hI (i l : ℕ) (hn : i+l≤N) :=
    checked_integer p s i l (testCell_of_rowOK p s i l (h (i+l) hn))
  obtain ⟨_,_,hu,hv⟩ := hI j k hn
  apply norm_error_le_seven _ (xdata s j k) (ydata s j k) _ (by positivity)
    (stable_coord p N (xdata s) _ _ hx ha he hd hc (fun i l h => (hI i l h).1) j k hn)
    (stable_coord p N (ydata s) _ _ hy ha he hd hc (fun i l h => (hI i l h).2.1) j k hn)
  · exact_mod_cast hu
  · exact_mod_cast hv
end BidiscBohr.Anchor
