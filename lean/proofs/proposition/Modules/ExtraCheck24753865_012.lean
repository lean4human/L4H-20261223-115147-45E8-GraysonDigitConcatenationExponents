import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_12 : computeBlock 24753865 12 = claimed24753865 12 :=
  (computeBlockFast_correct 24753865 12).symm.trans (by decide +kernel)
theorem extra24753865_13 : computeBlock 24753865 13 = claimed24753865 13 :=
  (computeBlockFast_correct 24753865 13).symm.trans (by decide +kernel)
theorem extra24753865_14 : computeBlock 24753865 14 = claimed24753865 14 :=
  (computeBlockFast_correct 24753865 14).symm.trans (by decide +kernel)
theorem extra24753865_15 : computeBlock 24753865 15 = claimed24753865 15 :=
  (computeBlockFast_correct 24753865 15).symm.trans (by decide +kernel)

end GraysonFinite.Extra
