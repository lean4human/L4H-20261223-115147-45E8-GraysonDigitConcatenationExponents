import CompactScreen
import PackedBands

namespace GraysonFinite.Compact

def middleBand (i : ℕ) : Bool :=
  screenedVerify (Packed.bandStart i) (Packed.bandCount i)

theorem middle_band_classifies {i k : ℕ} (hcheck : middleBand i = true)
    (hfirst : Packed.bandStart i ≤ k) (hlast : k < Packed.bandStart i + Packed.bandCount i) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  have hbound : Packed.bandStart i + Packed.bandCount i ≤ 400000 := by
    unfold Packed.bandCount at hlast ⊢
    omega
  let offset := k - Packed.bandStart i
  have hadd : Packed.bandStart i + offset = k := Nat.add_sub_of_le hfirst
  have hoffset : offset < Packed.bandCount i := by omega
  rw [← hadd]
  exact screenedVerify_sound hbound hcheck offset hoffset

theorem middle_classifies {lower upper k : ℕ}
    (hcheck : ∀ i, lower ≤ i → i < upper → middleBand i = true)
    (hfirst : Packed.bandStart lower ≤ k) (hlast : k < Packed.bandStart upper)
    (hmax : k < 387590) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  have hminimum : 201 ≤ k := by unfold Packed.bandStart at hfirst; omega
  let i := (k - 201) / 2048
  let offset := (k - 201) % 2048
  have hdiv : offset + 2048 * i = k - 201 := Nat.mod_add_div (k - 201) 2048
  have hmod : offset < 2048 := Nat.mod_lt _ (by decide)
  have hlo : lower ≤ i := by unfold Packed.bandStart at hfirst; omega
  have hhi : i < upper := by unfold Packed.bandStart at hlast; omega
  have hstart : Packed.bandStart i ≤ k := by unfold Packed.bandStart; omega
  have hend : k < Packed.bandStart i + Packed.bandCount i := by
    unfold Packed.bandCount Packed.bandStart
    omega
  exact middle_band_classifies (hcheck i hlo hhi) hstart hend

end GraysonFinite.Compact
