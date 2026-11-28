import HaslerFermatLastBlock0
import HaslerFermatLastBlock1
import HaslerFermatLastBlock2
import HaslerFermatLastBlock3
import HaslerFermatLastBlock4
import HaslerFermatLastBlock5
import HaslerFermatLastBlock6
import HaslerFermatLastBlock7

namespace HaslerFermatLastPlan
theorem level16 : ∀ i<8, check i=true := by
  intro i hi
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
end HaslerFermatLastPlan
#print axioms HaslerFermatLastPlan.level16
