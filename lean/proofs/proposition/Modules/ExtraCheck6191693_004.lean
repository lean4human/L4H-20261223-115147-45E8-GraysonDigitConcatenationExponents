import ExtraData6191693
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra6191693_4 : computeBlock 6191693 4 = claimed6191693 4 :=
  (computeBlockFast_correct 6191693 4).symm.trans (by decide +kernel)
theorem extra6191693_5 : computeBlock 6191693 5 = claimed6191693 5 :=
  (computeBlockFast_correct 6191693 5).symm.trans (by decide +kernel)
theorem extra6191693_6 : computeBlock 6191693 6 = claimed6191693 6 :=
  (computeBlockFast_correct 6191693 6).symm.trans (by decide +kernel)
theorem extra6191693_7 : computeBlock 6191693 7 = claimed6191693 7 :=
  (computeBlockFast_correct 6191693 7).symm.trans (by decide +kernel)

end GraysonFinite.Extra
