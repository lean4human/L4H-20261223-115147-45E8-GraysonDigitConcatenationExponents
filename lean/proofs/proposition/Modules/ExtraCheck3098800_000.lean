import ExtraData3098800
import FastExtraEval

namespace GraysonFinite.Extra

theorem extra3098800_0 : computeBlock 3098800 0 = claimed3098800 0 :=
  (computeBlockFast_correct 3098800 0).symm.trans (by decide +kernel)
theorem extra3098800_1 : computeBlock 3098800 1 = claimed3098800 1 :=
  (computeBlockFast_correct 3098800 1).symm.trans (by decide +kernel)
theorem extra3098800_2 : computeBlock 3098800 2 = claimed3098800 2 :=
  (computeBlockFast_correct 3098800 2).symm.trans (by decide +kernel)
theorem extra3098800_3 : computeBlock 3098800 3 = claimed3098800 3 :=
  (computeBlockFast_correct 3098800 3).symm.trans (by decide +kernel)

end GraysonFinite.Extra
