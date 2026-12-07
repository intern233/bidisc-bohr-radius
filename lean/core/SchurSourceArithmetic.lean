import SchurWholeArithmetic
import RawCubeIntegers
open BidiscBohr.Certificate.KernelMatrix
namespace BidiscBohr.SchurCert.Whole

def sourceRowOK (a : Word) (bit : Nat) (rn : Nat → Nat) : Bool :=
  let m1 := bits width - 1
  let m2 := bits bit - 1
  let off2 : Int := (bits (bit - 1) : Nat)
  allUpTo (fun i =>
    let r := lowRow a i
    let s := rn i
    allUpTo (fun j =>
      decide ((((r >>> (width * j)) &&& m1 : Nat) : Int) - (a.offset : Int) =
              (((s >>> (bit * j)) &&& m2 : Nat) : Int) - off2)) n) n

def rawCoupled (a : Word) (src : Nat → Nat → Int) (i : Nat) : Bool :=
  let r := lowRow a i
  let m1 := bits width - 1
  allUpTo (fun j =>
    decide ((((r >>> (width * j)) &&& m1 : Nat) : Int) - (a.offset : Int) = src i j)) n

end BidiscBohr.SchurCert.Whole
