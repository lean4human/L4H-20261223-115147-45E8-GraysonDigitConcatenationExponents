import ExtraData24753865
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra24753865_28 : computeBlock 24753865 28 = claimed24753865 28 :=
  (computeBlockFast_correct 24753865 28).symm.trans (by decide +kernel)

end GraysonFinite.Extra
