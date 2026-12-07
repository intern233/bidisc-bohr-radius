import SchurWide02BindC00
import SchurWide02BindC06
import SchurWide02BindC12
import SchurWide02BindC18
import SchurWide02BindC24
import SchurWide02BindC30
import SchurWide02BindC36
import SchurWide02BindC42
import SchurWide02BindC48
import SchurWide02BindC54
import SchurWide02BindC60
import SchurWide02BindRows
import SchurSourceSound
import SchurMidArithmetic
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen
namespace BidiscBohr.SchurCert.Whole.Mode02
set_option maxHeartbeats 0
set_option maxRecDepth 200000
private theorem gather {f : Nat → Bool} {n : Nat} (h : allUpTo f n=true) (e : f n=true) : allUpTo f (n+1)=true := Bool.and_eq_true_iff.2 ⟨h,e⟩
private theorem h0 : allUpTo (rawCoupled c (rawDiff true z02)) 0=true := rfl
private theorem h1 : allUpTo (rawCoupled c (rawDiff true z02)) 1=true := gather h0 rawC00
private theorem h2 : allUpTo (rawCoupled c (rawDiff true z02)) 2=true := gather h1 rawC01
private theorem h3 : allUpTo (rawCoupled c (rawDiff true z02)) 3=true := gather h2 rawC02
private theorem h4 : allUpTo (rawCoupled c (rawDiff true z02)) 4=true := gather h3 rawC03
private theorem h5 : allUpTo (rawCoupled c (rawDiff true z02)) 5=true := gather h4 rawC04
private theorem h6 : allUpTo (rawCoupled c (rawDiff true z02)) 6=true := gather h5 rawC05
private theorem h7 : allUpTo (rawCoupled c (rawDiff true z02)) 7=true := gather h6 rawC06
private theorem h8 : allUpTo (rawCoupled c (rawDiff true z02)) 8=true := gather h7 rawC07
private theorem h9 : allUpTo (rawCoupled c (rawDiff true z02)) 9=true := gather h8 rawC08
private theorem h10 : allUpTo (rawCoupled c (rawDiff true z02)) 10=true := gather h9 rawC09
private theorem h11 : allUpTo (rawCoupled c (rawDiff true z02)) 11=true := gather h10 rawC10
private theorem h12 : allUpTo (rawCoupled c (rawDiff true z02)) 12=true := gather h11 rawC11
private theorem h13 : allUpTo (rawCoupled c (rawDiff true z02)) 13=true := gather h12 rawC12
private theorem h14 : allUpTo (rawCoupled c (rawDiff true z02)) 14=true := gather h13 rawC13
private theorem h15 : allUpTo (rawCoupled c (rawDiff true z02)) 15=true := gather h14 rawC14
private theorem h16 : allUpTo (rawCoupled c (rawDiff true z02)) 16=true := gather h15 rawC15
private theorem h17 : allUpTo (rawCoupled c (rawDiff true z02)) 17=true := gather h16 rawC16
private theorem h18 : allUpTo (rawCoupled c (rawDiff true z02)) 18=true := gather h17 rawC17
private theorem h19 : allUpTo (rawCoupled c (rawDiff true z02)) 19=true := gather h18 rawC18
private theorem h20 : allUpTo (rawCoupled c (rawDiff true z02)) 20=true := gather h19 rawC19
private theorem h21 : allUpTo (rawCoupled c (rawDiff true z02)) 21=true := gather h20 rawC20
private theorem h22 : allUpTo (rawCoupled c (rawDiff true z02)) 22=true := gather h21 rawC21
private theorem h23 : allUpTo (rawCoupled c (rawDiff true z02)) 23=true := gather h22 rawC22
private theorem h24 : allUpTo (rawCoupled c (rawDiff true z02)) 24=true := gather h23 rawC23
private theorem h25 : allUpTo (rawCoupled c (rawDiff true z02)) 25=true := gather h24 rawC24
private theorem h26 : allUpTo (rawCoupled c (rawDiff true z02)) 26=true := gather h25 rawC25
private theorem h27 : allUpTo (rawCoupled c (rawDiff true z02)) 27=true := gather h26 rawC26
private theorem h28 : allUpTo (rawCoupled c (rawDiff true z02)) 28=true := gather h27 rawC27
private theorem h29 : allUpTo (rawCoupled c (rawDiff true z02)) 29=true := gather h28 rawC28
private theorem h30 : allUpTo (rawCoupled c (rawDiff true z02)) 30=true := gather h29 rawC29
private theorem h31 : allUpTo (rawCoupled c (rawDiff true z02)) 31=true := gather h30 rawC30
private theorem h32 : allUpTo (rawCoupled c (rawDiff true z02)) 32=true := gather h31 rawC31
private theorem h33 : allUpTo (rawCoupled c (rawDiff true z02)) 33=true := gather h32 rawC32
private theorem h34 : allUpTo (rawCoupled c (rawDiff true z02)) 34=true := gather h33 rawC33
private theorem h35 : allUpTo (rawCoupled c (rawDiff true z02)) 35=true := gather h34 rawC34
private theorem h36 : allUpTo (rawCoupled c (rawDiff true z02)) 36=true := gather h35 rawC35
private theorem h37 : allUpTo (rawCoupled c (rawDiff true z02)) 37=true := gather h36 rawC36
private theorem h38 : allUpTo (rawCoupled c (rawDiff true z02)) 38=true := gather h37 rawC37
private theorem h39 : allUpTo (rawCoupled c (rawDiff true z02)) 39=true := gather h38 rawC38
private theorem h40 : allUpTo (rawCoupled c (rawDiff true z02)) 40=true := gather h39 rawC39
private theorem h41 : allUpTo (rawCoupled c (rawDiff true z02)) 41=true := gather h40 rawC40
private theorem h42 : allUpTo (rawCoupled c (rawDiff true z02)) 42=true := gather h41 rawC41
private theorem h43 : allUpTo (rawCoupled c (rawDiff true z02)) 43=true := gather h42 rawC42
private theorem h44 : allUpTo (rawCoupled c (rawDiff true z02)) 44=true := gather h43 rawC43
private theorem h45 : allUpTo (rawCoupled c (rawDiff true z02)) 45=true := gather h44 rawC44
private theorem h46 : allUpTo (rawCoupled c (rawDiff true z02)) 46=true := gather h45 rawC45
private theorem h47 : allUpTo (rawCoupled c (rawDiff true z02)) 47=true := gather h46 rawC46
private theorem h48 : allUpTo (rawCoupled c (rawDiff true z02)) 48=true := gather h47 rawC47
private theorem h49 : allUpTo (rawCoupled c (rawDiff true z02)) 49=true := gather h48 rawC48
private theorem h50 : allUpTo (rawCoupled c (rawDiff true z02)) 50=true := gather h49 rawC49
private theorem h51 : allUpTo (rawCoupled c (rawDiff true z02)) 51=true := gather h50 rawC50
private theorem h52 : allUpTo (rawCoupled c (rawDiff true z02)) 52=true := gather h51 rawC51
private theorem h53 : allUpTo (rawCoupled c (rawDiff true z02)) 53=true := gather h52 rawC52
private theorem h54 : allUpTo (rawCoupled c (rawDiff true z02)) 54=true := gather h53 rawC53
private theorem h55 : allUpTo (rawCoupled c (rawDiff true z02)) 55=true := gather h54 rawC54
private theorem h56 : allUpTo (rawCoupled c (rawDiff true z02)) 56=true := gather h55 rawC55
private theorem h57 : allUpTo (rawCoupled c (rawDiff true z02)) 57=true := gather h56 rawC56
private theorem h58 : allUpTo (rawCoupled c (rawDiff true z02)) 58=true := gather h57 rawC57
private theorem h59 : allUpTo (rawCoupled c (rawDiff true z02)) 59=true := gather h58 rawC58
private theorem h60 : allUpTo (rawCoupled c (rawDiff true z02)) 60=true := gather h59 rawC59
private theorem h61 : allUpTo (rawCoupled c (rawDiff true z02)) 61=true := gather h60 rawC60
private theorem h62 : allUpTo (rawCoupled c (rawDiff true z02)) 62=true := gather h61 rawC61
private theorem h63 : allUpTo (rawCoupled c (rawDiff true z02)) 63=true := gather h62 rawC62
private theorem h64 : allUpTo (rawCoupled c (rawDiff true z02)) 64=true := gather h63 rawC63
private theorem h65 : allUpTo (rawCoupled c (rawDiff true z02)) 65=true := gather h64 rawC64
private theorem h66 : allUpTo (rawCoupled c (rawDiff true z02)) 66=true := gather h65 rawC65
theorem aBoundToOriginal (i j : Fin 66) : mat a i j=pFirst02 i j := by
  have H := aligned_source _ _ _ aSource i j
  simpa only [pFirst02,decode,ndigit,Nat.shiftRight_eq_div_pow,pow_mul] using H
theorem bBoundToOriginal (i j : Fin 66) : mat b i j=qFirst02 i j := by
  have H := aligned_source _ _ _ bSource i j
  simpa only [qFirst02,decode,ndigit,Nat.shiftRight_eq_div_pow,pow_mul] using H
theorem midBoundToOriginal (i j : Fin 66) : mat mid i j=BidiscBohr.SchurCert.Frozen.mid02 i j := by
  have hz : (9444732965739290427391:Nat)=2^73-1 := by decide
  change mat mid i j=((BidiscBohr.SchurCert.Frozen.mid02Rows i >>> (73*j.val)) &&& 9444732965739290427391:Nat) - (2^(73-1):Int)
  rw [hz,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul]
  exact aligned_source _ _ _ midSource i j
theorem cBoundToOriginal (i j : Fin 66) : mat c i j=rawDiff true z02 i j := of_coupled _ _ (fun i => (allUpTo_spec _ _).mp h66 i i.isLt) i j
end BidiscBohr.SchurCert.Whole.Mode02
