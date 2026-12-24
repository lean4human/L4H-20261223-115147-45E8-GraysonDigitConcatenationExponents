import FastExtraEval
import ListedZeros
import Reduction

open scoped BigOperators

namespace GraysonFinite.Extra

private def claimed3092224 : ℕ → ℕ
  | 0 => 1183583
  | 1 => 1179450
  | 2 => 1181080
  | 3 => 650191
  | _ => 0

private theorem block0 : computeBlock 3092224 0 = 1183583 :=
  (computeBlockFast_correct 3092224 0).symm.trans (by decide +kernel)
private theorem block1 : computeBlock 3092224 1 = 1179450 :=
  (computeBlockFast_correct 3092224 1).symm.trans (by decide +kernel)
private theorem block2 : computeBlock 3092224 2 = 1181080 :=
  (computeBlockFast_correct 3092224 2).symm.trans (by decide +kernel)
private theorem block3 : computeBlock 3092224 3 = 650191 :=
  (computeBlockFast_correct 3092224 3).symm.trans (by decide +kernel)

theorem sum3092224 : graysonSum 3092224 = 2 ^ 22 := by
  refine extra_sum_certificate (count := 4) (by decide) (by decide) claimed3092224 ?_ (by decide +kernel)
  intro i hi
  interval_cases i <;> simp only [claimed3092224, block0, block1, block2, block3]

theorem hit3092224 : graysonHit 3092224 := by
  have hz : 0 ∈ Nat.digits 10 (2 ^ 3092224) :=
    (listed_zero_product_clause _ (by decide) (by decide)).1
  exact (hit_iff_digitSum_of_zero hz).mpr ⟨22, sum3092224⟩

end GraysonFinite.Extra
