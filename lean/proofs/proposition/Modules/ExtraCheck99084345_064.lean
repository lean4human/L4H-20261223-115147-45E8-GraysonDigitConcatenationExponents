import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_64 : computeBlock 99084345 64 = claimed99084345 64 :=
  (computeBlockFast_correct 99084345 64).symm.trans (by decide +kernel)
theorem extra99084345_65 : computeBlock 99084345 65 = claimed99084345 65 :=
  (computeBlockFast_correct 99084345 65).symm.trans (by decide +kernel)
theorem extra99084345_66 : computeBlock 99084345 66 = claimed99084345 66 :=
  (computeBlockFast_correct 99084345 66).symm.trans (by decide +kernel)
theorem extra99084345_67 : computeBlock 99084345 67 = claimed99084345 67 :=
  (computeBlockFast_correct 99084345 67).symm.trans (by decide +kernel)

end GraysonFinite.Extra
