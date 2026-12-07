import Memo112N132ObservationrealRows00
import Memo112N132ObservationrealRows11
import Memo112N132ObservationrealRows22
import Memo112N132ObservationrealRows33
import Memo112N132ObservationrealRows44
import Memo112N132ObservationrealRows55
namespace BidiscBohr.Certificate.FrozenPhase.Memo112N132Observationreal
open KernelMatrix
set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option exponentiation.threshold 4000000
private theorem step (j : Nat) (h : allUpTo check j=true) (t : check j=true) : allUpTo check (j+1)=true := by simp [allUpTo,h,t]
private theorem h0 : allUpTo check 0=true := rfl
private theorem h1 : allUpTo check 1=true := step 0 h0 row0
private theorem h2 : allUpTo check 2=true := step 1 h1 row1
private theorem h3 : allUpTo check 3=true := step 2 h2 row2
private theorem h4 : allUpTo check 4=true := step 3 h3 row3
private theorem h5 : allUpTo check 5=true := step 4 h4 row4
private theorem h6 : allUpTo check 6=true := step 5 h5 row5
private theorem h7 : allUpTo check 7=true := step 6 h6 row6
private theorem h8 : allUpTo check 8=true := step 7 h7 row7
private theorem h9 : allUpTo check 9=true := step 8 h8 row8
private theorem h10 : allUpTo check 10=true := step 9 h9 row9
private theorem h11 : allUpTo check 11=true := step 10 h10 row10
private theorem h12 : allUpTo check 12=true := step 11 h11 row11
private theorem h13 : allUpTo check 13=true := step 12 h12 row12
private theorem h14 : allUpTo check 14=true := step 13 h13 row13
private theorem h15 : allUpTo check 15=true := step 14 h14 row14
private theorem h16 : allUpTo check 16=true := step 15 h15 row15
private theorem h17 : allUpTo check 17=true := step 16 h16 row16
private theorem h18 : allUpTo check 18=true := step 17 h17 row17
private theorem h19 : allUpTo check 19=true := step 18 h18 row18
private theorem h20 : allUpTo check 20=true := step 19 h19 row19
private theorem h21 : allUpTo check 21=true := step 20 h20 row20
private theorem h22 : allUpTo check 22=true := step 21 h21 row21
private theorem h23 : allUpTo check 23=true := step 22 h22 row22
private theorem h24 : allUpTo check 24=true := step 23 h23 row23
private theorem h25 : allUpTo check 25=true := step 24 h24 row24
private theorem h26 : allUpTo check 26=true := step 25 h25 row25
private theorem h27 : allUpTo check 27=true := step 26 h26 row26
private theorem h28 : allUpTo check 28=true := step 27 h27 row27
private theorem h29 : allUpTo check 29=true := step 28 h28 row28
private theorem h30 : allUpTo check 30=true := step 29 h29 row29
private theorem h31 : allUpTo check 31=true := step 30 h30 row30
private theorem h32 : allUpTo check 32=true := step 31 h31 row31
private theorem h33 : allUpTo check 33=true := step 32 h32 row32
private theorem h34 : allUpTo check 34=true := step 33 h33 row33
private theorem h35 : allUpTo check 35=true := step 34 h34 row34
private theorem h36 : allUpTo check 36=true := step 35 h35 row35
private theorem h37 : allUpTo check 37=true := step 36 h36 row36
private theorem h38 : allUpTo check 38=true := step 37 h37 row37
private theorem h39 : allUpTo check 39=true := step 38 h38 row38
private theorem h40 : allUpTo check 40=true := step 39 h39 row39
private theorem h41 : allUpTo check 41=true := step 40 h40 row40
private theorem h42 : allUpTo check 42=true := step 41 h41 row41
private theorem h43 : allUpTo check 43=true := step 42 h42 row42
private theorem h44 : allUpTo check 44=true := step 43 h43 row43
private theorem h45 : allUpTo check 45=true := step 44 h44 row44
private theorem h46 : allUpTo check 46=true := step 45 h45 row45
private theorem h47 : allUpTo check 47=true := step 46 h46 row46
private theorem h48 : allUpTo check 48=true := step 47 h47 row47
private theorem h49 : allUpTo check 49=true := step 48 h48 row48
private theorem h50 : allUpTo check 50=true := step 49 h49 row49
private theorem h51 : allUpTo check 51=true := step 50 h50 row50
private theorem h52 : allUpTo check 52=true := step 51 h51 row51
private theorem h53 : allUpTo check 53=true := step 52 h52 row52
private theorem h54 : allUpTo check 54=true := step 53 h53 row53
private theorem h55 : allUpTo check 55=true := step 54 h54 row54
private theorem h56 : allUpTo check 56=true := step 55 h55 row55
private theorem h57 : allUpTo check 57=true := step 56 h56 row56
private theorem h58 : allUpTo check 58=true := step 57 h57 row57
private theorem h59 : allUpTo check 59=true := step 58 h58 row58
private theorem h60 : allUpTo check 60=true := step 59 h59 row59
private theorem h61 : allUpTo check 61=true := step 60 h60 row60
private theorem h62 : allUpTo check 62=true := step 61 h61 row61
private theorem h63 : allUpTo check 63=true := step 62 h62 row62
private theorem h64 : allUpTo check 64=true := step 63 h63 row63
private theorem h65 : allUpTo check 65=true := step 64 h64 row64
private theorem h66 : allUpTo check 66=true := step 65 h65 row65
theorem rows_checked : memoRowsValid 66 0 ((2:Int)^112) (.observationReal) rows=true := h66
theorem folded : native=pack ((2:Int)^14896) rows 66 0 := by decide +kernel
theorem block_value : full=(1+(((2:Int)^14896)*((2:Int)^112))^66)*native := by decide +kernel
end BidiscBohr.Certificate.FrozenPhase.Memo112N132Observationreal
