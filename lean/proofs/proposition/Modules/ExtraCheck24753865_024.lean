import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_24 : computeBlock 24753865 24 = claimed24753865 24 :=
  (computeBlockFast_correct 24753865 24).symm.trans (by decide +kernel)
theorem extra24753865_25 : computeBlock 24753865 25 = claimed24753865 25 :=
  (computeBlockFast_correct 24753865 25).symm.trans (by decide +kernel)
theorem extra24753865_26 : computeBlock 24753865 26 = claimed24753865 26 :=
  (computeBlockFast_correct 24753865 26).symm.trans (by decide +kernel)
theorem extra24753865_27 : computeBlock 24753865 27 = claimed24753865 27 :=
  (computeBlockFast_correct 24753865 27).symm.trans (by decide +kernel)

end GraysonFinite.Extra
