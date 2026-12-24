import CompactProgress102600
import CompactMiddle050
import CompactMiddle054
import CompactMiddle058
import CompactMiddle062

namespace GraysonFinite.Compact

private theorem middle_next (i : ℕ) (hlo : 50 ≤ i) (hhi : i < 66) : middleBand i = true := by
  interval_cases i <;>
    simp only [middle50, middle51, middle52, middle53, middle54, middle55, middle56, middle57,
      middle58, middle59, middle60, middle61, middle62, middle63, middle64, middle65]

theorem verified_prefix_135368 {k : ℕ} (hlast : k ≤ 135368) :
    graysonHit k ↔ k ∈ graysonInitial := by
  by_cases hfirst : k ≤ 102600
  · exact verified_prefix_102600 hfirst
  exact (hit_iff_digitSum_of_zero (all_later_prefix_zero (by omega) (by omega))).trans
    (middle_classifies middle_next (by change 102601 ≤ k; omega)
      (by change k < 135369; omega) (by omega))

end GraysonFinite.Compact
