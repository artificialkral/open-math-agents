import HaslerFermatGuardPlan

namespace HaslerFermatGuardPlan

set_option maxRecDepth 200000
set_option maxHeartbeats 400000000
set_option exponentiation.threshold 65536

private theorem block0 : check 14 0=true := by decide +kernel

theorem level14 : ∀ i<slices 14, check 14 i=true := by
  intro i hi
  change i<1 at hi
  interval_cases i
  · exact block0

end HaslerFermatGuardPlan
#print axioms HaslerFermatGuardPlan.level14
