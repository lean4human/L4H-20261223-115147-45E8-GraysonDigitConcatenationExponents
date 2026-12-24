import ExtraCheck6191693_000
import ExtraCheck6191693_004
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 4) :
    computeBlock 6191693 i = claimed6191693 i := by
  interval_cases i <;> simp only [extra6191693_0, extra6191693_1, extra6191693_2, extra6191693_3]

private theorem case_4 (i : ℕ) (h0 : 4 ≤ i) (h1 : i < 8) :
    computeBlock 6191693 i = claimed6191693 i := by
  interval_cases i <;> simp only [extra6191693_4, extra6191693_5, extra6191693_6, extra6191693_7]

theorem sum6191693 : graysonSum 6191693 = 2 ^ 23 := by
  refine extra_sum_certificate (count := 8) (by decide) (by decide) claimed6191693 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 2 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)
  · exact case_4 i (by omega) (by omega)

theorem hit6191693 : graysonHit 6191693 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 6191693) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨23, sum6191693⟩

end GraysonFinite.Extra
