import ExtraData6191693
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6191693_0 : computeBlock 6191693 0 = claimed6191693 0 :=
  (computeBlockFast_correct 6191693 0).symm.trans (by decide +kernel)
theorem extra6191693_1 : computeBlock 6191693 1 = claimed6191693 1 :=
  (computeBlockFast_correct 6191693 1).symm.trans (by decide +kernel)
theorem extra6191693_2 : computeBlock 6191693 2 = claimed6191693 2 :=
  (computeBlockFast_correct 6191693 2).symm.trans (by decide +kernel)
theorem extra6191693_3 : computeBlock 6191693 3 = claimed6191693 3 :=
  (computeBlockFast_correct 6191693 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
