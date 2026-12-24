import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_20 : computeBlock 99084345 20 = claimed99084345 20 :=
  (computeBlockFast_correct 99084345 20).symm.trans (by decide +kernel)
theorem extra99084345_21 : computeBlock 99084345 21 = claimed99084345 21 :=
  (computeBlockFast_correct 99084345 21).symm.trans (by decide +kernel)
theorem extra99084345_22 : computeBlock 99084345 22 = claimed99084345 22 :=
  (computeBlockFast_correct 99084345 22).symm.trans (by decide +kernel)
theorem extra99084345_23 : computeBlock 99084345 23 = claimed99084345 23 :=
  (computeBlockFast_correct 99084345 23).symm.trans (by decide +kernel)

end GraysonFinite.Extra
