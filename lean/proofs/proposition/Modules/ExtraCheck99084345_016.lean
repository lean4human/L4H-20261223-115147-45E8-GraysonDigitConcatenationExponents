import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_16 : computeBlock 99084345 16 = claimed99084345 16 :=
  (computeBlockFast_correct 99084345 16).symm.trans (by decide +kernel)
theorem extra99084345_17 : computeBlock 99084345 17 = claimed99084345 17 :=
  (computeBlockFast_correct 99084345 17).symm.trans (by decide +kernel)
theorem extra99084345_18 : computeBlock 99084345 18 = claimed99084345 18 :=
  (computeBlockFast_correct 99084345 18).symm.trans (by decide +kernel)
theorem extra99084345_19 : computeBlock 99084345 19 = claimed99084345 19 :=
  (computeBlockFast_correct 99084345 19).symm.trans (by decide +kernel)

end GraysonFinite.Extra
