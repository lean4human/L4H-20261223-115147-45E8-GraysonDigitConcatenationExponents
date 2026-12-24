import PackedProgress37064
import PackedBatch018
import PackedBatch022
import PackedBatch026
import PackedBatch030

namespace GraysonFinite.Packed

private theorem next_bands (i : ℕ) (hlo : 18 ≤ i) (hhi : i < 34) : band i = true := by
  interval_cases i <;>
    simp only [band18, band19, band20, band21, band22, band23, band24, band25, band26,
      band27, band28, band29, band30, band31, band32, band33]

theorem verified_prefix_69832 {k : ℕ} (hlast : k ≤ 69832) :
    graysonHit k ↔ k ∈ graysonInitial := by
  by_cases hfirst : k ≤ 37064
  · exact verified_prefix_37064 hfirst
  let i := (k - 201) / 2048
  let j := (k - 201) % 2048
  have hdiv : j + 2048 * i = k - 201 := Nat.mod_add_div (k - 201) 2048
  have hmod : j < 2048 := Nat.mod_lt _ (by decide)
  have hilower : 18 ≤ i := by omega
  have hi : i < 34 := by omega
  have hstart : bandStart i ≤ k := by unfold bandStart; omega
  have hend : k < bandStart i + bandCount i := by
    unfold bandCount bandStart
    omega
  exact (hit_iff_digitSum_of_zero (all_later_prefix_zero (by omega) (by omega))).trans
    (band_classifies (next_bands i hilower hi) hstart hend)

end GraysonFinite.Packed
