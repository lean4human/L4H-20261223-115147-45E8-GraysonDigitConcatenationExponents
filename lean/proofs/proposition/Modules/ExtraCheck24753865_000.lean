import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_0 : computeBlock 24753865 0 = claimed24753865 0 :=
  (computeBlockFast_correct 24753865 0).symm.trans (by decide +kernel)
theorem extra24753865_1 : computeBlock 24753865 1 = claimed24753865 1 :=
  (computeBlockFast_correct 24753865 1).symm.trans (by decide +kernel)
theorem extra24753865_2 : computeBlock 24753865 2 = claimed24753865 2 :=
  (computeBlockFast_correct 24753865 2).symm.trans (by decide +kernel)
theorem extra24753865_3 : computeBlock 24753865 3 = claimed24753865 3 :=
  (computeBlockFast_correct 24753865 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
