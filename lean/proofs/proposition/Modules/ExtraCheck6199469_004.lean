import ExtraData6199469
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6199469_4 : computeBlock 6199469 4 = claimed6199469 4 :=
  (computeBlockFast_correct 6199469 4).symm.trans (by decide +kernel)
theorem extra6199469_5 : computeBlock 6199469 5 = claimed6199469 5 :=
  (computeBlockFast_correct 6199469 5).symm.trans (by decide +kernel)
theorem extra6199469_6 : computeBlock 6199469 6 = claimed6199469 6 :=
  (computeBlockFast_correct 6199469 6).symm.trans (by decide +kernel)
theorem extra6199469_7 : computeBlock 6199469 7 = claimed6199469 7 :=
  (computeBlockFast_correct 6199469 7).symm.trans (by decide +kernel)

end GraysonFinite.Extra
