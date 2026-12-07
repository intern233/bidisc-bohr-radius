import CenterAnchorJoin6
namespace BidiscBohr.Anchor.Center
theorem checked (n : ℕ) (hn : n≤160) : rowOK par rows n = true := prefix161.1 n (Nat.lt_succ_of_le hn)
theorem amount : (List.range 161).foldl (fun z n => z+rowSum rows n) 0 = total := prefix161.2
end BidiscBohr.Anchor.Center
