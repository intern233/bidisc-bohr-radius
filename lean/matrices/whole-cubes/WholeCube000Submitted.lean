import WholeCube000R00
import WholeCube000R03
import WholeCube000R06
import WholeCube000R09
import WholeCube000R12
import WholeCube000R15
import WholeCube000R18
import WholeCube000R21
import WholeCube000R24
import WholeCube000R27
import WholeCube000R30
import WholeCube000R33
import WholeCube000R36
import WholeCube000R39
import WholeCube000R42
import WholeCube000R45
import WholeCube000R48
import WholeCube000R51
import WholeCube000R54
import WholeCube000R57
import WholeCube000R60
import WholeCube000R63
import WholeCube000Final
import LinkResidualPositivity
open scoped ComplexOrder MatrixOrder
namespace BidiscBohr.Certificate.WholeCube000
open Frozen KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private theorem rows_match : allUpTo (fun i => decide (allRows i = wordRow 66 w wholeA i)) 66 = true := by decide +kernel
private theorem step (k : Nat) (h : allUpTo residRow k = true) (e : residRow k = true) : allUpTo residRow (k + 1) = true := Bool.and_eq_true_iff.2 ⟨h, e⟩
private theorem h0 : allUpTo residRow 0 = true := rfl
private theorem h1 : allUpTo residRow 1 = true := step 0 h0 rrow00
private theorem h2 : allUpTo residRow 2 = true := step 1 h1 rrow01
private theorem h3 : allUpTo residRow 3 = true := step 2 h2 rrow02
private theorem h4 : allUpTo residRow 4 = true := step 3 h3 rrow03
private theorem h5 : allUpTo residRow 5 = true := step 4 h4 rrow04
private theorem h6 : allUpTo residRow 6 = true := step 5 h5 rrow05
private theorem h7 : allUpTo residRow 7 = true := step 6 h6 rrow06
private theorem h8 : allUpTo residRow 8 = true := step 7 h7 rrow07
private theorem h9 : allUpTo residRow 9 = true := step 8 h8 rrow08
private theorem h10 : allUpTo residRow 10 = true := step 9 h9 rrow09
private theorem h11 : allUpTo residRow 11 = true := step 10 h10 rrow10
private theorem h12 : allUpTo residRow 12 = true := step 11 h11 rrow11
private theorem h13 : allUpTo residRow 13 = true := step 12 h12 rrow12
private theorem h14 : allUpTo residRow 14 = true := step 13 h13 rrow13
private theorem h15 : allUpTo residRow 15 = true := step 14 h14 rrow14
private theorem h16 : allUpTo residRow 16 = true := step 15 h15 rrow15
private theorem h17 : allUpTo residRow 17 = true := step 16 h16 rrow16
private theorem h18 : allUpTo residRow 18 = true := step 17 h17 rrow17
private theorem h19 : allUpTo residRow 19 = true := step 18 h18 rrow18
private theorem h20 : allUpTo residRow 20 = true := step 19 h19 rrow19
private theorem h21 : allUpTo residRow 21 = true := step 20 h20 rrow20
private theorem h22 : allUpTo residRow 22 = true := step 21 h21 rrow21
private theorem h23 : allUpTo residRow 23 = true := step 22 h22 rrow22
private theorem h24 : allUpTo residRow 24 = true := step 23 h23 rrow23
private theorem h25 : allUpTo residRow 25 = true := step 24 h24 rrow24
private theorem h26 : allUpTo residRow 26 = true := step 25 h25 rrow25
private theorem h27 : allUpTo residRow 27 = true := step 26 h26 rrow26
private theorem h28 : allUpTo residRow 28 = true := step 27 h27 rrow27
private theorem h29 : allUpTo residRow 29 = true := step 28 h28 rrow28
private theorem h30 : allUpTo residRow 30 = true := step 29 h29 rrow29
private theorem h31 : allUpTo residRow 31 = true := step 30 h30 rrow30
private theorem h32 : allUpTo residRow 32 = true := step 31 h31 rrow31
private theorem h33 : allUpTo residRow 33 = true := step 32 h32 rrow32
private theorem h34 : allUpTo residRow 34 = true := step 33 h33 rrow33
private theorem h35 : allUpTo residRow 35 = true := step 34 h34 rrow34
private theorem h36 : allUpTo residRow 36 = true := step 35 h35 rrow35
private theorem h37 : allUpTo residRow 37 = true := step 36 h36 rrow36
private theorem h38 : allUpTo residRow 38 = true := step 37 h37 rrow37
private theorem h39 : allUpTo residRow 39 = true := step 38 h38 rrow38
private theorem h40 : allUpTo residRow 40 = true := step 39 h39 rrow39
private theorem h41 : allUpTo residRow 41 = true := step 40 h40 rrow40
private theorem h42 : allUpTo residRow 42 = true := step 41 h41 rrow41
private theorem h43 : allUpTo residRow 43 = true := step 42 h42 rrow42
private theorem h44 : allUpTo residRow 44 = true := step 43 h43 rrow43
private theorem h45 : allUpTo residRow 45 = true := step 44 h44 rrow44
private theorem h46 : allUpTo residRow 46 = true := step 45 h45 rrow45
private theorem h47 : allUpTo residRow 47 = true := step 46 h46 rrow46
private theorem h48 : allUpTo residRow 48 = true := step 47 h47 rrow47
private theorem h49 : allUpTo residRow 49 = true := step 48 h48 rrow48
private theorem h50 : allUpTo residRow 50 = true := step 49 h49 rrow49
private theorem h51 : allUpTo residRow 51 = true := step 50 h50 rrow50
private theorem h52 : allUpTo residRow 52 = true := step 51 h51 rrow51
private theorem h53 : allUpTo residRow 53 = true := step 52 h52 rrow52
private theorem h54 : allUpTo residRow 54 = true := step 53 h53 rrow53
private theorem h55 : allUpTo residRow 55 = true := step 54 h54 rrow54
private theorem h56 : allUpTo residRow 56 = true := step 55 h55 rrow55
private theorem h57 : allUpTo residRow 57 = true := step 56 h56 rrow56
private theorem h58 : allUpTo residRow 58 = true := step 57 h57 rrow57
private theorem h59 : allUpTo residRow 59 = true := step 58 h58 rrow58
private theorem h60 : allUpTo residRow 60 = true := step 59 h59 rrow59
private theorem h61 : allUpTo residRow 61 = true := step 60 h60 rrow60
private theorem h62 : allUpTo residRow 62 = true := step 61 h61 rrow61
private theorem h63 : allUpTo residRow 63 = true := step 62 h62 rrow62
private theorem h64 : allUpTo residRow 64 = true := step 63 h63 rrow63
private theorem h65 : allUpTo residRow 65 = true := step 64 h64 rrow64
private theorem h66 : allUpTo residRow 66 = true := step 65 h65 rrow65
theorem original_submitted_residual : (originalResidual true).PosDef := by
  let f : Nat → Nat → Int := fun i j => (ndigit (2 ^ w) (ndigit (2 ^ (w * (n + 1))) wholeA i) j : Int) - ao
  have hpd : ((denominator : ℝ)⁻¹ • complexify (restrict 66 f)).PosDef :=
    encoded_posDef.smul (by norm_num [denominator])
  apply transfer_to_original_residual true f denominator _ rfl hpd
  intro i j hi hj
  have hr := of_decide_eq_true ((allUpTo_spec _ _).mp rows_match i hi)
  have he := of_decide_eq_true ((allUpTo_spec _ _).mp ((allUpTo_spec _ _).mp h66 i hi) j hj)
  rw [hr, wordRow] at he
  have hmask : (1 <<< w) - 1 = 2 ^ w - 1 := by decide
  rw [hmask, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul] at he
  simpa only [f, ndigit, Nat.shiftRight_eq_div_pow, pow_mul, n] using he
end BidiscBohr.Certificate.WholeCube000
