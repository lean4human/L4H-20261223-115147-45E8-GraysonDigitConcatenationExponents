import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_32 : computeBlock 99084345 32 = claimed99084345 32 :=
  (computeBlockFast_correct 99084345 32).symm.trans (by decide +kernel)
theorem extra99084345_33 : computeBlock 99084345 33 = claimed99084345 33 :=
  (computeBlockFast_correct 99084345 33).symm.trans (by decide +kernel)
theorem extra99084345_34 : computeBlock 99084345 34 = claimed99084345 34 :=
  (computeBlockFast_correct 99084345 34).symm.trans (by decide +kernel)
theorem extra99084345_35 : computeBlock 99084345 35 = claimed99084345 35 :=
  (computeBlockFast_correct 99084345 35).symm.trans (by decide +kernel)

end GraysonFinite.Extra
