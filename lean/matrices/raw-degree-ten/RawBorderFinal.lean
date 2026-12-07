import RawBorderRows0
import RawBorderRows3
import RawBorderRows6
import RawBorderRows9
import RawBorderRows12
import RawBorderRows15
import RawBorderRows18
import RawBorderRows21
import RawBorderRows24
import RawBorderRows27
import RawBorderRows30
import RawBorderRows33
import RawBorderRows36
import RawBorderRows39
import RawBorderRows42
import RawBorderRows45
import RawBorderRows48
import RawBorderRows51
import RawBorderRows54
import RawBorderRows57
import RawBorderRows60
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.Certificate.Frozen
private theorem step (p : Nat → Bool) (k : Nat) (h : allUpTo p k = true) (hi : p k = true) :
    allUpTo p (k+1) = true := by simp only [allUpTo,h,hi,Bool.and_self]
private theorem bk0 : allUpTo boundaryCheck 0 = true := rfl
private theorem bk1 : allUpTo boundaryCheck 1 = true := step boundaryCheck 0 bk0 border0
private theorem bk2 : allUpTo boundaryCheck 2 = true := step boundaryCheck 1 bk1 border1
private theorem bk3 : allUpTo boundaryCheck 3 = true := step boundaryCheck 2 bk2 border2
private theorem bk4 : allUpTo boundaryCheck 4 = true := step boundaryCheck 3 bk3 border3
private theorem bk5 : allUpTo boundaryCheck 5 = true := step boundaryCheck 4 bk4 border4
private theorem bk6 : allUpTo boundaryCheck 6 = true := step boundaryCheck 5 bk5 border5
private theorem bk7 : allUpTo boundaryCheck 7 = true := step boundaryCheck 6 bk6 border6
private theorem bk8 : allUpTo boundaryCheck 8 = true := step boundaryCheck 7 bk7 border7
private theorem bk9 : allUpTo boundaryCheck 9 = true := step boundaryCheck 8 bk8 border8
private theorem bk10 : allUpTo boundaryCheck 10 = true := step boundaryCheck 9 bk9 border9
private theorem bk11 : allUpTo boundaryCheck 11 = true := step boundaryCheck 10 bk10 border10
private theorem bk12 : allUpTo boundaryCheck 12 = true := step boundaryCheck 11 bk11 border11
private theorem bk13 : allUpTo boundaryCheck 13 = true := step boundaryCheck 12 bk12 border12
private theorem bk14 : allUpTo boundaryCheck 14 = true := step boundaryCheck 13 bk13 border13
private theorem bk15 : allUpTo boundaryCheck 15 = true := step boundaryCheck 14 bk14 border14
private theorem bk16 : allUpTo boundaryCheck 16 = true := step boundaryCheck 15 bk15 border15
private theorem bk17 : allUpTo boundaryCheck 17 = true := step boundaryCheck 16 bk16 border16
private theorem bk18 : allUpTo boundaryCheck 18 = true := step boundaryCheck 17 bk17 border17
private theorem bk19 : allUpTo boundaryCheck 19 = true := step boundaryCheck 18 bk18 border18
private theorem bk20 : allUpTo boundaryCheck 20 = true := step boundaryCheck 19 bk19 border19
private theorem bk21 : allUpTo boundaryCheck 21 = true := step boundaryCheck 20 bk20 border20
private theorem bk22 : allUpTo boundaryCheck 22 = true := step boundaryCheck 21 bk21 border21
private theorem bk23 : allUpTo boundaryCheck 23 = true := step boundaryCheck 22 bk22 border22
private theorem bk24 : allUpTo boundaryCheck 24 = true := step boundaryCheck 23 bk23 border23
private theorem bk25 : allUpTo boundaryCheck 25 = true := step boundaryCheck 24 bk24 border24
private theorem bk26 : allUpTo boundaryCheck 26 = true := step boundaryCheck 25 bk25 border25
private theorem bk27 : allUpTo boundaryCheck 27 = true := step boundaryCheck 26 bk26 border26
private theorem bk28 : allUpTo boundaryCheck 28 = true := step boundaryCheck 27 bk27 border27
private theorem bk29 : allUpTo boundaryCheck 29 = true := step boundaryCheck 28 bk28 border28
private theorem bk30 : allUpTo boundaryCheck 30 = true := step boundaryCheck 29 bk29 border29
private theorem bk31 : allUpTo boundaryCheck 31 = true := step boundaryCheck 30 bk30 border30
private theorem bk32 : allUpTo boundaryCheck 32 = true := step boundaryCheck 31 bk31 border31
private theorem bk33 : allUpTo boundaryCheck 33 = true := step boundaryCheck 32 bk32 border32
private theorem bk34 : allUpTo boundaryCheck 34 = true := step boundaryCheck 33 bk33 border33
private theorem bk35 : allUpTo boundaryCheck 35 = true := step boundaryCheck 34 bk34 border34
private theorem bk36 : allUpTo boundaryCheck 36 = true := step boundaryCheck 35 bk35 border35
private theorem bk37 : allUpTo boundaryCheck 37 = true := step boundaryCheck 36 bk36 border36
private theorem bk38 : allUpTo boundaryCheck 38 = true := step boundaryCheck 37 bk37 border37
private theorem bk39 : allUpTo boundaryCheck 39 = true := step boundaryCheck 38 bk38 border38
private theorem bk40 : allUpTo boundaryCheck 40 = true := step boundaryCheck 39 bk39 border39
private theorem bk41 : allUpTo boundaryCheck 41 = true := step boundaryCheck 40 bk40 border40
private theorem bk42 : allUpTo boundaryCheck 42 = true := step boundaryCheck 41 bk41 border41
private theorem bk43 : allUpTo boundaryCheck 43 = true := step boundaryCheck 42 bk42 border42
private theorem bk44 : allUpTo boundaryCheck 44 = true := step boundaryCheck 43 bk43 border43
private theorem bk45 : allUpTo boundaryCheck 45 = true := step boundaryCheck 44 bk44 border44
private theorem bk46 : allUpTo boundaryCheck 46 = true := step boundaryCheck 45 bk45 border45
private theorem bk47 : allUpTo boundaryCheck 47 = true := step boundaryCheck 46 bk46 border46
private theorem bk48 : allUpTo boundaryCheck 48 = true := step boundaryCheck 47 bk47 border47
private theorem bk49 : allUpTo boundaryCheck 49 = true := step boundaryCheck 48 bk48 border48
private theorem bk50 : allUpTo boundaryCheck 50 = true := step boundaryCheck 49 bk49 border49
private theorem bk51 : allUpTo boundaryCheck 51 = true := step boundaryCheck 50 bk50 border50
private theorem bk52 : allUpTo boundaryCheck 52 = true := step boundaryCheck 51 bk51 border51
private theorem bk53 : allUpTo boundaryCheck 53 = true := step boundaryCheck 52 bk52 border52
private theorem bk54 : allUpTo boundaryCheck 54 = true := step boundaryCheck 53 bk53 border53
private theorem bk55 : allUpTo boundaryCheck 55 = true := step boundaryCheck 54 bk54 border54
private theorem bk56 : allUpTo boundaryCheck 56 = true := step boundaryCheck 55 bk55 border55
private theorem bk57 : allUpTo boundaryCheck 57 = true := step boundaryCheck 56 bk56 border56
private theorem bk58 : allUpTo boundaryCheck 58 = true := step boundaryCheck 57 bk57 border57
private theorem bk59 : allUpTo boundaryCheck 59 = true := step boundaryCheck 58 bk58 border58
private theorem bk60 : allUpTo boundaryCheck 60 = true := step boundaryCheck 59 bk59 border59
private theorem bk61 : allUpTo boundaryCheck 61 = true := step boundaryCheck 60 bk60 border60
private theorem bk62 : allUpTo boundaryCheck 62 = true := step boundaryCheck 61 bk61 border61
private theorem bk63 : allUpTo boundaryCheck 63 = true := step boundaryCheck 62 bk62 border62
theorem original_border {k j : Nat} (hk : k < 63) (hj : j < 66) :
    z k 0 j=0 ∧ z k j 0=(if j=k+3 then 140737488355328 else 0) :=
  of_decide_eq_true ((allUpTo_spec _ _).mp ((allUpTo_spec _ _).mp bk63 k hk) j hj)
#print axioms original_border
end BidiscBohr.Certificate.Frozen
