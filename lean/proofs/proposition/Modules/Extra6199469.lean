import ExtraCheck6199469_000
import ExtraCheck6199469_004
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 4) :
    computeBlock 6199469 i = claimed6199469 i := by
  interval_cases i <;> simp only [extra6199469_0, extra6199469_1, extra6199469_2, extra6199469_3]

private theorem case_4 (i : ℕ) (h0 : 4 ≤ i) (h1 : i < 8) :
    computeBlock 6199469 i = claimed6199469 i := by
  interval_cases i <;> simp only [extra6199469_4, extra6199469_5, extra6199469_6, extra6199469_7]

theorem sum6199469 : graysonSum 6199469 = 2 ^ 23 := by
  refine extra_sum_certificate (count := 8) (by decide) (by decide) claimed6199469 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 2 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)
  · exact case_4 i (by omega) (by omega)

theorem hit6199469 : graysonHit 6199469 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 6199469) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨23, sum6199469⟩

end GraysonFinite.Extra
