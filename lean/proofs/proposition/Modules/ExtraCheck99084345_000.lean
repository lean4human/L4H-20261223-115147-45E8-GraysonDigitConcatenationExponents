import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_0 : computeBlock 99084345 0 = claimed99084345 0 :=
  (computeBlockFast_correct 99084345 0).symm.trans (by decide +kernel)
theorem extra99084345_1 : computeBlock 99084345 1 = claimed99084345 1 :=
  (computeBlockFast_correct 99084345 1).symm.trans (by decide +kernel)
theorem extra99084345_2 : computeBlock 99084345 2 = claimed99084345 2 :=
  (computeBlockFast_correct 99084345 2).symm.trans (by decide +kernel)
theorem extra99084345_3 : computeBlock 99084345 3 = claimed99084345 3 :=
  (computeBlockFast_correct 99084345 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
