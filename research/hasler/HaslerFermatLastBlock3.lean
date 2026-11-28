import HaslerFermatLastPlan

namespace HaslerFermatLastPlan
set_option exponentiation.threshold 65536 in
set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000000 in
theorem block3 : check 3=true := by decide +kernel
end HaslerFermatLastPlan
#print axioms HaslerFermatLastPlan.block3
