import SectorControl
import SeriesTail

namespace Bohr135.Sector
open Bohr135.Bootstrap

def Chart (x : ℝ) (a b : ℕ) (u v : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u+v=1 ∧ (a:ℝ)*u+(b:ℝ)*v=(q:ℝ)*x

private theorem chart {x : ℝ} {a b : ℕ} (hab : a<b)
    (ha : (a:ℝ) ≤ (q:ℝ)*x) (hb : (q:ℝ)*x ≤ (b:ℝ)) :
    ∃ u v, Chart x a b u v := by
  have h : (a:ℝ)<b := by exact_mod_cast hab
  refine ⟨((b:ℝ)-q*x)/((b:ℝ)-a), (q*x-(a:ℝ))/((b:ℝ)-a), ?_⟩
  unfold Chart
  refine ⟨div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith), ?_,?_⟩
  · field_simp [ne_of_gt (sub_pos.mpr h)]
    ring
  · field_simp [ne_of_gt (sub_pos.mpr h)]
    ring

def Covered (x : ℝ) : Prop := ∃ (a b : ℕ) (P : Packet) (u v : ℝ),
  Verified a b P ∧ Chart x a b u v

private theorem cover_cell {x : ℝ} {a b : ℕ} {P : Packet} (hP : Verified a b P) (hab : a<b)
    (ha : (a:ℝ) ≤ (q:ℝ)*x) (hb : (q:ℝ)*x ≤ (b:ℝ)) : Covered x := by
  obtain ⟨u,v,h⟩ := chart hab ha hb
  exact ⟨a,b,P,u,v,hP,h⟩

theorem cover_from_packets {p0 p1 p2 p3 p4 p5 : Packet}
    (h0 : Verified 0 8 p0) (h1 : Verified 8 9 p1) (h2 : Verified 9 10 p2)
    (h3 : Verified 10 12 p3) (h4 : Verified 12 16 p4) (h5 : Verified 16 32 p5)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : Covered x := by
  have lo : 0 ≤ (q:ℝ)*x := mul_nonneg (Nat.cast_nonneg _) hx0
  have hi : (q:ℝ)*x ≤ 32 := by change 32*x ≤ 32; linarith only [hx1]
  by_cases h8 : (q:ℝ)*x ≤ 8
  · exact cover_cell h0 (by decide) (by simpa using lo) (by simpa using h8)
  by_cases h9 : (q:ℝ)*x ≤ 9
  · exact cover_cell h1 (by decide) (by simpa using (lt_of_not_ge h8).le) (by simpa using h9)
  by_cases h10 : (q:ℝ)*x ≤ 10
  · exact cover_cell h2 (by decide) (by simpa using (lt_of_not_ge h9).le) (by simpa using h10)
  by_cases h12 : (q:ℝ)*x ≤ 12
  · exact cover_cell h3 (by decide) (by simpa using (lt_of_not_ge h10).le) (by simpa using h12)
  by_cases h16 : (q:ℝ)*x ≤ 16
  · exact cover_cell h4 (by decide) (by simpa using (lt_of_not_ge h12).le) (by simpa using h16)
  exact cover_cell h5 (by decide) (by simpa using (lt_of_not_ge h16).le) (by simpa using hi)

theorem centered_series_from_packet {x : ℝ} {a b : ℕ} {P : Packet} {u v : ℝ}
    (hp : Verified a b P) (hc : Chart x a b u v)
    (g : ℕ → ℝ) (hg : ∀ n, 0≤g n)
    (htail : ∀ n ≥ 21, g n ≤ 2*(n:ℝ)*(radiusQ:ℝ)^n)
    (hfirst : (∑ n ∈ Finset.range 21, g n) =
      (∑ i : Term, W i*‖numEval P u v i‖)/(baseEval P u v)) :
    Summable g ∧ (certificateQ:ℝ)-1+(∑' n, g n) ≤ 1468731/10000000000000 := by
  have h := normalized_control hp hc.1 hc.2.1 hc.2.2.1
  have ht := linear_tail hg htail
  refine ⟨ht.1, ?_⟩
  rw [←hfirst] at h
  have hm : (maximumQ:ℝ) = 1468731/10000000000000+1-
      (certificateQ:ℝ)-84*(radiusQ:ℝ)^21 := by norm_num [maximumQ]
  rw [hm] at h
  linarith only [ht.2,h]

#print axioms centered_series_from_packet
end Bohr135.Sector
