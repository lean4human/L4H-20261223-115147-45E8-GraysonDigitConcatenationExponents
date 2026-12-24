import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_12 : computeBlock 99084345 12 = claimed99084345 12 :=
  (computeBlockFast_correct 99084345 12).symm.trans (by decide +kernel)
theorem extra99084345_13 : computeBlock 99084345 13 = claimed99084345 13 :=
  (computeBlockFast_correct 99084345 13).symm.trans (by decide +kernel)
theorem extra99084345_14 : computeBlock 99084345 14 = claimed99084345 14 :=
  (computeBlockFast_correct 99084345 14).symm.trans (by decide +kernel)
theorem extra99084345_15 : computeBlock 99084345 15 = claimed99084345 15 :=
  (computeBlockFast_correct 99084345 15).symm.trans (by decide +kernel)

end GraysonFinite.Extra
