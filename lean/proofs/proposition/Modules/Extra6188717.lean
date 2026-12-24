import ExtraCheck6188717_000
import ExtraCheck6188717_004
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 4) :
    computeBlock 6188717 i = claimed6188717 i := by
  interval_cases i <;> simp only [extra6188717_0, extra6188717_1, extra6188717_2, extra6188717_3]

private theorem case_4 (i : ℕ) (h0 : 4 ≤ i) (h1 : i < 8) :
    computeBlock 6188717 i = claimed6188717 i := by
  interval_cases i <;> simp only [extra6188717_4, extra6188717_5, extra6188717_6, extra6188717_7]

theorem sum6188717 : graysonSum 6188717 = 2 ^ 23 := by
  refine extra_sum_certificate (count := 8) (by decide) (by decide) claimed6188717 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 2 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)
  · exact case_4 i (by omega) (by omega)

theorem hit6188717 : graysonHit 6188717 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 6188717) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨23, sum6188717⟩

end GraysonFinite.Extra
