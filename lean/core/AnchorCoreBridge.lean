import AnchorCoreStream
import AnchorStream
namespace BidiscBohr.Anchor

private theorem stepPass_kernel (p : Params) (n j : ℕ) (u v w z : Cell) :
    stepPass p n j u v w z = kernelPass p n j u v w z := by
  simp only [stepPass,kernelPass,abs_le]

private theorem runPass_kernel (p : Params) (n j : ℕ) (u v w z : List Cell) :
    runPass p n j u v w z = kernelRun p n j u v w z := by
  induction u generalizing j v w z with
  | nil => rfl
  | cons a l h => rw [runPass,kernelRun,stepPass_kernel,h]

theorem streamOK_kernel (p : Params) (n : ℕ) (u v w : Array Cell) :
    streamOK p n u v w = kernelStream p n u v w := runPass_kernel .. 

end BidiscBohr.Anchor
