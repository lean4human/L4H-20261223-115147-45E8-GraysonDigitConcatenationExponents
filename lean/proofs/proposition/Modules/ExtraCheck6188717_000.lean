import ExtraData6188717
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6188717_0 : computeBlock 6188717 0 = claimed6188717 0 :=
  (computeBlockFast_correct 6188717 0).symm.trans (by decide +kernel)
theorem extra6188717_1 : computeBlock 6188717 1 = claimed6188717 1 :=
  (computeBlockFast_correct 6188717 1).symm.trans (by decide +kernel)
theorem extra6188717_2 : computeBlock 6188717 2 = claimed6188717 2 :=
  (computeBlockFast_correct 6188717 2).symm.trans (by decide +kernel)
theorem extra6188717_3 : computeBlock 6188717 3 = claimed6188717 3 :=
  (computeBlockFast_correct 6188717 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
