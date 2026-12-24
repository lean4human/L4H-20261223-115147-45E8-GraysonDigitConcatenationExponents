import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_4 : computeBlock 24753865 4 = claimed24753865 4 :=
  (computeBlockFast_correct 24753865 4).symm.trans (by decide +kernel)
theorem extra24753865_5 : computeBlock 24753865 5 = claimed24753865 5 :=
  (computeBlockFast_correct 24753865 5).symm.trans (by decide +kernel)
theorem extra24753865_6 : computeBlock 24753865 6 = claimed24753865 6 :=
  (computeBlockFast_correct 24753865 6).symm.trans (by decide +kernel)
theorem extra24753865_7 : computeBlock 24753865 7 = claimed24753865 7 :=
  (computeBlockFast_correct 24753865 7).symm.trans (by decide +kernel)

end GraysonFinite.Extra
