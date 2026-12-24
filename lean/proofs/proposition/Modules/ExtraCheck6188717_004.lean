import ExtraData6188717
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6188717_4 : computeBlock 6188717 4 = claimed6188717 4 :=
  (computeBlockFast_correct 6188717 4).symm.trans (by decide +kernel)
theorem extra6188717_5 : computeBlock 6188717 5 = claimed6188717 5 :=
  (computeBlockFast_correct 6188717 5).symm.trans (by decide +kernel)
theorem extra6188717_6 : computeBlock 6188717 6 = claimed6188717 6 :=
  (computeBlockFast_correct 6188717 6).symm.trans (by decide +kernel)
theorem extra6188717_7 : computeBlock 6188717 7 = claimed6188717 7 :=
  (computeBlockFast_correct 6188717 7).symm.trans (by decide +kernel)

end GraysonFinite.Extra
