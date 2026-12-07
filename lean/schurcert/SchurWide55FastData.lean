import SchurWide55Data
noncomputable section
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole.Mode55
set_option maxHeartbeats 0
set_option maxRecDepth 200000
set_option exponentiation.threshold 2000
def aFastHigh (i : Nat) : Nat := (aCols i*rep (width*n) n) &&& (0xffffffff*geoHigh)
def aFastHC (i : Nat) : Int := (aFastHigh i:Int)-(0x80000000:Int)*geoHigh
def aFastLR (i : Nat) : Int := (aRows i:Int)-(0x80000000:Int)*geoLow
def aFastEval : Int := (aValue:Int)-(0x80000000:Int)*geoLow*geoHigh
def bFastHigh (i : Nat) : Nat := (bCols i*rep (width*n) n) &&& (0x3ffffffff*geoHigh)
def bFastHC (i : Nat) : Int := (bFastHigh i:Int)-(0x200000000:Int)*geoHigh
def bFastLR (i : Nat) : Int := (bRows i:Int)-(0x200000000:Int)*geoLow
def bFastEval : Int := (bValue:Int)-(0x200000000:Int)*geoLow*geoHigh
def cFastHigh (i : Nat) : Nat := (cCols i*rep (width*n) n) &&& (0x1ffffffffffff*geoHigh)
def cFastHC (i : Nat) : Int := (cFastHigh i:Int)-(0x1000000000000:Int)*geoHigh
def cFastLR (i : Nat) : Int := (cRows i:Int)-(0x1000000000000:Int)*geoLow
def cFastEval : Int := (cValue:Int)-(0x1000000000000:Int)*geoLow*geoHigh
def ctFastHigh (i : Nat) : Nat := (ctCols i*rep (width*n) n) &&& (0x1ffffffffffff*geoHigh)
def ctFastHC (i : Nat) : Int := (ctFastHigh i:Int)-(0x1000000000000:Int)*geoHigh
def ctFastLR (i : Nat) : Int := (ctRows i:Int)-(0x1000000000000:Int)*geoLow
def ctFastEval : Int := (ctValue:Int)-(0x1000000000000:Int)*geoLow*geoHigh
def xpFastHigh (i : Nat) : Nat := (xpCols i*rep (width*n) n) &&& (0xffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def xpFastHC (i : Nat) : Int := (xpFastHigh i:Int)-(0x800000000000000000000000000000000000000000000000000000:Int)*geoHigh
def xpFastLR (i : Nat) : Int := (xpRows i:Int)-(0x800000000000000000000000000000000000000000000000000000:Int)*geoLow
def xpFastEval : Int := (xpValue:Int)-(0x800000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def xqFastHigh (i : Nat) : Nat := (xqCols i*rep (width*n) n) &&& (0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def xqFastHC (i : Nat) : Int := (xqFastHigh i:Int)-(0x1000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def xqFastLR (i : Nat) : Int := (xqRows i:Int)-(0x1000000000000000000000000000000000000000000000000000000:Int)*geoLow
def xqFastEval : Int := (xqValue:Int)-(0x1000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def rpFastHigh (i : Nat) : Nat := (rpCols i*rep (width*n) n) &&& (0x1ffffffff*geoHigh)
def rpFastHC (i : Nat) : Int := (rpFastHigh i:Int)-(0x100000000:Int)*geoHigh
def rpFastLR (i : Nat) : Int := (rpRows i:Int)-(0x100000000:Int)*geoLow
def rpFastEval : Int := (rpValue:Int)-(0x100000000:Int)*geoLow*geoHigh
def rqFastHigh (i : Nat) : Nat := (rqCols i*rep (width*n) n) &&& (0x3ffffffff*geoHigh)
def rqFastHC (i : Nat) : Int := (rqFastHigh i:Int)-(0x200000000:Int)*geoHigh
def rqFastLR (i : Nat) : Int := (rqRows i:Int)-(0x200000000:Int)*geoLow
def rqFastEval : Int := (rqValue:Int)-(0x200000000:Int)*geoLow*geoHigh
def ypFastHigh (i : Nat) : Nat := (ypCols i*rep (width*n) n) &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def ypFastHC (i : Nat) : Int := (ypFastHigh i:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def ypFastLR (i : Nat) : Int := (ypRows i:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow
def ypFastEval : Int := (ypValue:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def yqFastHigh (i : Nat) : Nat := (yqCols i*rep (width*n) n) &&& (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def yqFastHC (i : Nat) : Int := (yqFastHigh i:Int)-(0x800000000000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def yqFastLR (i : Nat) : Int := (yqRows i:Int)-(0x800000000000000000000000000000000000000000000000000000000000000:Int)*geoLow
def yqFastEval : Int := (yqValue:Int)-(0x800000000000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def quadFastHigh (i : Nat) : Nat := (quadCols i*rep (width*n) n) &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def quadFastHC (i : Nat) : Int := (quadFastHigh i:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def quadFastLR (i : Nat) : Int := (quadRows i:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow
def quadFastEval : Int := (quadValue:Int)-(0x1000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def midFastHigh (i : Nat) : Nat := (midCols i*rep (width*n) n) &&& (0x3fffffffffffffff*geoHigh)
def midFastHC (i : Nat) : Int := (midFastHigh i:Int)-(0x2000000000000000:Int)*geoHigh
def midFastLR (i : Nat) : Int := (midRows i:Int)-(0x2000000000000000:Int)*geoLow
def midFastEval : Int := (midValue:Int)-(0x2000000000000000:Int)*geoLow*geoHigh
def lossFastHigh (i : Nat) : Nat := (lossCols i*rep (width*n) n) &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def lossFastHC (i : Nat) : Int := (lossFastHigh i:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def lossFastLR (i : Nat) : Int := (lossRows i:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow
def lossFastEval : Int := (lossValue:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def complementFastHigh (i : Nat) : Nat := (complementCols i*rep (width*n) n) &&& (0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff*geoHigh)
def complementFastHC (i : Nat) : Int := (complementFastHigh i:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoHigh
def complementFastLR (i : Nat) : Int := (complementRows i:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow
def complementFastEval : Int := (complementValue:Int)-(0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:Int)*geoLow*geoHigh
def cFastLC (i : Nat) : Int := (cFastHigh i%modulus:Nat)-(0x1000000000000:Int)*geoLow
end BidiscBohr.SchurCert.Whole.Mode55
