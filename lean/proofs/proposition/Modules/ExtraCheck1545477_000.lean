import ExtraData1545477
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra1545477_0 : computeBlock 1545477 0 = claimed1545477 0 :=
  (computeBlockFast_correct 1545477 0).symm.trans (by decide +kernel)
theorem extra1545477_1 : computeBlock 1545477 1 = claimed1545477 1 :=
  (computeBlockFast_correct 1545477 1).symm.trans (by decide +kernel)

end GraysonFinite.Extra
