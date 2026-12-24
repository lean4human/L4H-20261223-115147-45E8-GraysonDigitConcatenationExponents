import ExtraCheck24753865_000
import ExtraCheck24753865_004
import ExtraCheck24753865_008
import ExtraCheck24753865_012
import ExtraCheck24753865_016
import ExtraCheck24753865_020
import ExtraCheck24753865_024
import ExtraCheck24753865_028
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private theorem case_0 (i : ℕ) (h0 : 0 ≤ i) (h1 : i < 4) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_0, extra24753865_1, extra24753865_2, extra24753865_3]

private theorem case_4 (i : ℕ) (h0 : 4 ≤ i) (h1 : i < 8) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_4, extra24753865_5, extra24753865_6, extra24753865_7]

private theorem case_8 (i : ℕ) (h0 : 8 ≤ i) (h1 : i < 12) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_8, extra24753865_9, extra24753865_10, extra24753865_11]

private theorem case_12 (i : ℕ) (h0 : 12 ≤ i) (h1 : i < 16) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_12, extra24753865_13, extra24753865_14, extra24753865_15]

private theorem case_16 (i : ℕ) (h0 : 16 ≤ i) (h1 : i < 20) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_16, extra24753865_17, extra24753865_18, extra24753865_19]

private theorem case_20 (i : ℕ) (h0 : 20 ≤ i) (h1 : i < 24) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_20, extra24753865_21, extra24753865_22, extra24753865_23]

private theorem case_24 (i : ℕ) (h0 : 24 ≤ i) (h1 : i < 28) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i <;> simp only [extra24753865_24, extra24753865_25, extra24753865_26, extra24753865_27]

private theorem case_28 (i : ℕ) (h0 : 28 ≤ i) (h1 : i < 29) :
    computeBlock 24753865 i = claimed24753865 i := by
  interval_cases i
  exact extra24753865_28

theorem sum24753865 : graysonSum 24753865 = 2 ^ 25 := by
  refine extra_sum_certificate (count := 29) (by decide) (by decide) claimed24753865 ?_ (by decide +kernel)
  intro i hi
  let j := i / 4
  have hj : j < 8 := by omega
  have hj0 : 4 * j ≤ i := by omega
  have hj1 : i < 4 * (j + 1) := by omega
  interval_cases j
  · exact case_0 i (by omega) (by omega)
  · exact case_4 i (by omega) (by omega)
  · exact case_8 i (by omega) (by omega)
  · exact case_12 i (by omega) (by omega)
  · exact case_16 i (by omega) (by omega)
  · exact case_20 i (by omega) (by omega)
  · exact case_24 i (by omega) (by omega)
  · exact case_28 i (by omega) (by omega)

theorem hit24753865 : graysonHit 24753865 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 24753865) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨25, sum24753865⟩

end GraysonFinite.Extra
