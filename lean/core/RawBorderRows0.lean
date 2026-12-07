import RawCubeIntegers
namespace BidiscBohr.Certificate.Frozen
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem border0 : boundaryCheck 0 = true := rfl
theorem border1 : boundaryCheck 1 = true := rfl
theorem border2 : boundaryCheck 2 = true := rfl
end BidiscBohr.Certificate.Frozen
