import ExtraData6199469
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6199469_0 : computeBlock 6199469 0 = claimed6199469 0 :=
  (computeBlockFast_correct 6199469 0).symm.trans (by decide +kernel)
theorem extra6199469_1 : computeBlock 6199469 1 = claimed6199469 1 :=
  (computeBlockFast_correct 6199469 1).symm.trans (by decide +kernel)
theorem extra6199469_2 : computeBlock 6199469 2 = claimed6199469 2 :=
  (computeBlockFast_correct 6199469 2).symm.trans (by decide +kernel)
theorem extra6199469_3 : computeBlock 6199469 3 = claimed6199469 3 :=
  (computeBlockFast_correct 6199469 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
