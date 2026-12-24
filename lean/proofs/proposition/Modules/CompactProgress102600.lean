import PackedProgress69832
import CompactMiddle034
import CompactMiddle038
import CompactMiddle042
import CompactMiddle046

namespace GraysonFinite.Compact

private theorem middle_start (i : ℕ) (hlo : 34 ≤ i) (hhi : i < 50) : middleBand i = true := by
  interval_cases i <;>
    simp only [middle34, middle35, middle36, middle37, middle38, middle39, middle40, middle41,
      middle42, middle43, middle44, middle45, middle46, middle47, middle48, middle49]

theorem verified_prefix_102600 {k : ℕ} (hlast : k ≤ 102600) :
    graysonHit k ↔ k ∈ graysonInitial := by
  by_cases hfirst : k ≤ 69832
  · exact Packed.verified_prefix_69832 hfirst
  exact (hit_iff_digitSum_of_zero (all_later_prefix_zero (by omega) (by omega))).trans
    (middle_classifies middle_start (by change 69833 ≤ k; omega)
      (by change k < 102601; omega) (by omega))

end GraysonFinite.Compact
