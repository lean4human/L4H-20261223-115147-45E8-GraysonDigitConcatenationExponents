import ExtraCheck3098800_000
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 4) :
    computeBlock 3098800 i = claimed3098800 i := by
  interval_cases i <;> simp only [extra3098800_0, extra3098800_1, extra3098800_2, extra3098800_3]

theorem sum3098800 : graysonSum 3098800 = 2 ^ 22 := by
  refine extra_sum_certificate (count := 4) (by decide) (by decide) claimed3098800 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 1 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)

theorem hit3098800 : graysonHit 3098800 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 3098800) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨22, sum3098800⟩

end GraysonFinite.Extra
