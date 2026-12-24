import PackedBandsFirst
import PackedBatch002
import PackedBatch006
import PackedBatch010
import PackedBatch014
import ZeroBands

namespace GraysonFinite.Packed

private theorem first_bands (i : ℕ) (hi : i < 18) : band i = true := by
  interval_cases i <;>
    simp only [band0, band1, band2, band3, band4, band5, band6, band7, band8,
      band9, band10, band11, band12, band13, band14, band15, band16, band17]

theorem verified_prefix_37064 {k : ℕ} (hlast : k ≤ 37064) :
    graysonHit k ↔ k ∈ graysonInitial := by
  by_cases hfirst : k ≤ 200
  · exact verified_prefix_200 k hfirst
  let i := (k - 201) / 2048
  let j := (k - 201) % 2048
  have hdiv : j + 2048 * i = k - 201 := Nat.mod_add_div (k - 201) 2048
  have hmod : j < 2048 := Nat.mod_lt _ (by decide)
  have hi : i < 18 := by omega
  have hstart : bandStart i ≤ k := by unfold bandStart; omega
  have hend : k < bandStart i + bandCount i := by
    unfold bandCount bandStart
    omega
  exact (hit_iff_digitSum_of_zero (all_later_prefix_zero (by omega) (by omega))).trans
    (band_classifies (first_bands i hi) hstart hend)

end GraysonFinite.Packed
