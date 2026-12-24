import ExtraData99084345
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra99084345_112 : computeBlock 99084345 112 = claimed99084345 112 :=
  (computeBlockFast_correct 99084345 112).symm.trans (by decide +kernel)
theorem extra99084345_113 : computeBlock 99084345 113 = claimed99084345 113 :=
  (computeBlockFast_correct 99084345 113).symm.trans (by decide +kernel)

end GraysonFinite.Extra
