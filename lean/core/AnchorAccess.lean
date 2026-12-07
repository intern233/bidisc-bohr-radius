import AnchorCoreBridge
namespace BidiscBohr.Anchor
theorem getRow_of_fn (f : ℕ → Array Cell) (i N : ℕ) (hi : i<N) :
    getRow (Array.ofFn (fun k : Fin N => f k)) i = f i := by
  simp [getRow,Array.getElem?_ofFn,hi]
theorem checked_from_rows (p : Params) (s : Array (Array Cell)) (n : ℕ)
    (u v w : Array Cell) (hu : getRow s n=u) (hv : getRow s (n-1)=v) (hw : getRow s (n-2)=w)
    (h : directOK p n u v w=true) : rowOK p s n=true := by
  apply rowOK_of_direct
  simpa only [hu,hv,hw] using h

theorem sum_from_row (s : Array (Array Cell)) (n : ℕ) (u : Array Cell) (M : ℕ)
    (hu : getRow s n=u) (hlen : u.size=n+1) (hM : kernelSum u=M) : rowSum s n=M := by
  have hs : (getRow s n).size=n+1 := by simpa only [hu] using hlen
  rw [rowSum_eq_direct s n hs,hu,directSum_eq_stream]
  exact hM

def CheckedPrefix (f : ℕ → Bool) (g : ℕ → ℕ) (n v : ℕ) : Prop :=
  (∀ i<n, f i=true) ∧ (List.range n).foldl (fun z i => z+g i) 0=v

theorem prefix_zero (f : ℕ → Bool) (g : ℕ → ℕ) : CheckedPrefix f g 0 0 :=
  ⟨fun i h => (Nat.not_lt_zero i h).elim,rfl⟩

theorem prefix_succ (f : ℕ → Bool) (g : ℕ → ℕ) (n a b : ℕ) (h : CheckedPrefix f g n a)
    (hv : f n=true) (hs : g n=b) : CheckedPrefix f g (n+1) (a+b) := by
  refine ⟨fun i hi => ?_, ?_⟩
  · rcases Nat.lt_or_eq_of_le (by omega : i≤n) with hh | rfl
    · exact h.1 i hh
    · exact hv
  · simpa only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,h.2,hs]

end BidiscBohr.Anchor
