import HaslerFermatSuccessorData

namespace HaslerFermatSuccessorData

set_option maxRecDepth 200000 in
set_option maxHeartbeats 300000000 in
set_option exponentiation.threshold 65536 in
theorem level13 : check 13=true := by decide +kernel

end HaslerFermatSuccessorData
#print axioms HaslerFermatSuccessorData.level13
