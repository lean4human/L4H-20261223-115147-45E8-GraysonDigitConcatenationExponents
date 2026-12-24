import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_16 : computeBlock 24753865 16 = claimed24753865 16 :=
  (computeBlockFast_correct 24753865 16).symm.trans (by decide +kernel)
theorem extra24753865_17 : computeBlock 24753865 17 = claimed24753865 17 :=
  (computeBlockFast_correct 24753865 17).symm.trans (by decide +kernel)
theorem extra24753865_18 : computeBlock 24753865 18 = claimed24753865 18 :=
  (computeBlockFast_correct 24753865 18).symm.trans (by decide +kernel)
theorem extra24753865_19 : computeBlock 24753865 19 = claimed24753865 19 :=
  (computeBlockFast_correct 24753865 19).symm.trans (by decide +kernel)

end GraysonFinite.Extra
