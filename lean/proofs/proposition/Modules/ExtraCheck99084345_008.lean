import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_8 : computeBlock 99084345 8 = claimed99084345 8 :=
  (computeBlockFast_correct 99084345 8).symm.trans (by decide +kernel)
theorem extra99084345_9 : computeBlock 99084345 9 = claimed99084345 9 :=
  (computeBlockFast_correct 99084345 9).symm.trans (by decide +kernel)
theorem extra99084345_10 : computeBlock 99084345 10 = claimed99084345 10 :=
  (computeBlockFast_correct 99084345 10).symm.trans (by decide +kernel)
theorem extra99084345_11 : computeBlock 99084345 11 = claimed99084345 11 :=
  (computeBlockFast_correct 99084345 11).symm.trans (by decide +kernel)

end GraysonFinite.Extra
