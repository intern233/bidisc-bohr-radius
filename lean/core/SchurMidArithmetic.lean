import SchurMidGroup0
import SchurMidGroup1
import SchurMidGroup2
import SchurMidGroup3
import SchurMidGroup4
import SchurMidGroup5
import SchurMidGroup6
import FrozenPhaseDyadic
import RawCubeIntegers
open BidiscBohr.Certificate.KernelMatrix BidiscBohr.Certificate.Frozen BidiscBohr.Certificate.FrozenPhase
namespace BidiscBohr.SchurCert
def mids (k : Nat) : Nat → Nat → Int := (if k < 31 then (if k < 15 then (if k < 7 then (if k < 3 then (if k < 1 then Frozen.mid00 else (if k < 2 then Frozen.mid01 else Frozen.mid02)) else (if k < 5 then (if k < 4 then Frozen.mid03 else Frozen.mid04) else (if k < 6 then Frozen.mid05 else Frozen.mid06))) else (if k < 11 then (if k < 9 then (if k < 8 then Frozen.mid07 else Frozen.mid08) else (if k < 10 then Frozen.mid09 else Frozen.mid10)) else (if k < 13 then (if k < 12 then Frozen.mid11 else Frozen.mid12) else (if k < 14 then Frozen.mid13 else Frozen.mid14)))) else (if k < 23 then (if k < 19 then (if k < 17 then (if k < 16 then Frozen.mid15 else Frozen.mid16) else (if k < 18 then Frozen.mid17 else Frozen.mid18)) else (if k < 21 then (if k < 20 then Frozen.mid19 else Frozen.mid20) else (if k < 22 then Frozen.mid21 else Frozen.mid22))) else (if k < 27 then (if k < 25 then (if k < 24 then Frozen.mid23 else Frozen.mid24) else (if k < 26 then Frozen.mid25 else Frozen.mid26)) else (if k < 29 then (if k < 28 then Frozen.mid27 else Frozen.mid28) else (if k < 30 then Frozen.mid29 else Frozen.mid30))))) else (if k < 47 then (if k < 39 then (if k < 35 then (if k < 33 then (if k < 32 then Frozen.mid31 else Frozen.mid32) else (if k < 34 then Frozen.mid33 else Frozen.mid34)) else (if k < 37 then (if k < 36 then Frozen.mid35 else Frozen.mid36) else (if k < 38 then Frozen.mid37 else Frozen.mid38))) else (if k < 43 then (if k < 41 then (if k < 40 then Frozen.mid39 else Frozen.mid40) else (if k < 42 then Frozen.mid41 else Frozen.mid42)) else (if k < 45 then (if k < 44 then Frozen.mid43 else Frozen.mid44) else (if k < 46 then Frozen.mid45 else Frozen.mid46)))) else (if k < 55 then (if k < 51 then (if k < 49 then (if k < 48 then Frozen.mid47 else Frozen.mid48) else (if k < 50 then Frozen.mid49 else Frozen.mid50)) else (if k < 53 then (if k < 52 then Frozen.mid51 else Frozen.mid52) else (if k < 54 then Frozen.mid53 else Frozen.mid54))) else (if k < 59 then (if k < 57 then (if k < 56 then Frozen.mid55 else Frozen.mid56) else (if k < 58 then Frozen.mid57 else Frozen.mid58)) else (if k < 61 then (if k < 60 then Frozen.mid59 else Frozen.mid60) else (if k < 62 then Frozen.mid61 else Frozen.mid62))))))
def midTotal (i j : Nat) := isum (fun k => mids k i j) 63
def baseDen : Int := 13843 * 2^48
def freeNumer (i j : Nat) := BidiscBohr.Certificate.Frozen.rawDiff true BidiscBohr.Certificate.Frozen.zBaseNumer i j * (2:Int)^76 - midTotal i j*baseDen
def midBaseRow (i : Nat) : Bool :=
  allUpTo (fun j => decide (4*(freeNumer i j*(2:Int)^50-dyadicBase i j*baseDen*2^76).natAbs ≤
    3*(baseDen*2^76).natAbs)) 66
def midModeRow (k : Fin 7) (i : Nat) : Bool :=
  allUpTo (fun j => decide (4*(mids k i j-(2:Int)^26*dyadicB k i j).natAbs≤3*2^26)) 66
end BidiscBohr.SchurCert
