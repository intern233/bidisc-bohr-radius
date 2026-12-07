import RawCubeIntegers
namespace BidiscBohr.Certificate.Frozen
set_option maxHeartbeats 0
set_option maxRecDepth 200000
theorem border3 : boundaryCheck 3 = true := rfl
theorem border4 : boundaryCheck 4 = true := rfl
theorem border5 : boundaryCheck 5 = true := rfl
end BidiscBohr.Certificate.Frozen
