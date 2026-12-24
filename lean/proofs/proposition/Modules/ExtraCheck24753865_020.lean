import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_20 : computeBlock 24753865 20 = claimed24753865 20 :=
  (computeBlockFast_correct 24753865 20).symm.trans (by decide +kernel)
theorem extra24753865_21 : computeBlock 24753865 21 = claimed24753865 21 :=
  (computeBlockFast_correct 24753865 21).symm.trans (by decide +kernel)
theorem extra24753865_22 : computeBlock 24753865 22 = claimed24753865 22 :=
  (computeBlockFast_correct 24753865 22).symm.trans (by decide +kernel)
theorem extra24753865_23 : computeBlock 24753865 23 = claimed24753865 23 :=
  (computeBlockFast_correct 24753865 23).symm.trans (by decide +kernel)

end GraysonFinite.Extra
