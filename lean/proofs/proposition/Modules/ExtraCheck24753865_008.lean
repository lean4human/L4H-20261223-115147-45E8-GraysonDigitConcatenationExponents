import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_8 : computeBlock 24753865 8 = claimed24753865 8 :=
  (computeBlockFast_correct 24753865 8).symm.trans (by decide +kernel)
theorem extra24753865_9 : computeBlock 24753865 9 = claimed24753865 9 :=
  (computeBlockFast_correct 24753865 9).symm.trans (by decide +kernel)
theorem extra24753865_10 : computeBlock 24753865 10 = claimed24753865 10 :=
  (computeBlockFast_correct 24753865 10).symm.trans (by decide +kernel)
theorem extra24753865_11 : computeBlock 24753865 11 = claimed24753865 11 :=
  (computeBlockFast_correct 24753865 11).symm.trans (by decide +kernel)

end GraysonFinite.Extra
