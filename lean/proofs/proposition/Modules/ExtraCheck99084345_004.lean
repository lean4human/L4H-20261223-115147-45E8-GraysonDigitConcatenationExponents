import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_4 : computeBlock 99084345 4 = claimed99084345 4 :=
  (computeBlockFast_correct 99084345 4).symm.trans (by decide +kernel)
theorem extra99084345_5 : computeBlock 99084345 5 = claimed99084345 5 :=
  (computeBlockFast_correct 99084345 5).symm.trans (by decide +kernel)
theorem extra99084345_6 : computeBlock 99084345 6 = claimed99084345 6 :=
  (computeBlockFast_correct 99084345 6).symm.trans (by decide +kernel)
theorem extra99084345_7 : computeBlock 99084345 7 = claimed99084345 7 :=
  (computeBlockFast_correct 99084345 7).symm.trans (by decide +kernel)

end GraysonFinite.Extra
