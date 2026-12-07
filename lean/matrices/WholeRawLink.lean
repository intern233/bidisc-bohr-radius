import WholeExactSound
namespace BidiscBohr.Certificate.KernelMatrix

/-- The row read from the global integer with stride w(n+1) is shared by
every requested column. Each row is compared to the submitted expression. -/
def fastWordRow (n w z i : ℕ) : ℕ :=
    (z >>> ((w*(n+1))*i)) % (2^(w*(n+1)))
def fastWordEntry (w : ℕ) (o : ℤ) (row j : ℕ) : ℤ :=
    ((row >>> (w*j)) % (2^w) : ℕ)-o

theorem fastWordRow_eq (n w z i : ℕ) : fastWordRow n w z i=ndigit (2^(w*(n+1))) z i := by
  simp only [fastWordRow,ndigit,Nat.shiftRight_eq_div_pow,pow_mul]
theorem fastWordEntry_eq (w : ℕ) (o : ℤ) (row j : ℕ) :
    fastWordEntry w o row j=(ndigit (2^w) row j:ℤ)-o := by
  simp only [fastWordEntry,ndigit,Nat.shiftRight_eq_div_pow,pow_mul]

theorem raw_table_eq {w n z : ℕ} {o : ℤ} {f : ℕ → ℕ → ℤ}
    (h : ∀ i<n, ∀ j<n, fastWordEntry w o (fastWordRow n w z i) j=f i j) :
    wholeTable (2^(w*(n+1))) (2^w) z o n = restrict n f := by
  ext i j
  simpa only [restrict,wholeTable,fastWordRow_eq,fastWordEntry_eq] using h i i.isLt j j.isLt

end BidiscBohr.Certificate.KernelMatrix
