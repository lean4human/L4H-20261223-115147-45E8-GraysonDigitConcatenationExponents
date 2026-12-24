import ExtraCheck1545477_000
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 2) :
    computeBlock 1545477 i = claimed1545477 i := by
  interval_cases i <;> simp only [extra1545477_0, extra1545477_1]

theorem sum1545477 : graysonSum 1545477 = 2 ^ 21 := by
  refine extra_sum_certificate (count := 2) (by decide) (by decide) claimed1545477 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 1 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)

theorem hit1545477 : graysonHit 1545477 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 1545477) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨21, sum1545477⟩

end GraysonFinite.Extra
