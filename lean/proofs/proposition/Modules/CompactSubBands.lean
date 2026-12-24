import CompactScreen

namespace GraysonFinite.Compact

def subStart (i : ℕ) : ℕ := 201 + 1024 * i

def subCount (i : ℕ) : ℕ := min 1024 (387590 - subStart i)

def subBand (i : ℕ) : Bool :=
  screenedVerify (subStart i) (subCount i)

theorem sub_band_classifies {i k : ℕ} (hcheck : subBand i = true)
    (hfirst : subStart i ≤ k) (hlast : k < subStart i + subCount i) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  have hbound : subStart i + subCount i ≤ 400000 := by
    unfold subCount at hlast ⊢
    omega
  let offset := k - subStart i
  have hadd : subStart i + offset = k := Nat.add_sub_of_le hfirst
  have hoffset : offset < subCount i := by omega
  rw [← hadd]
  exact screenedVerify_sound hbound hcheck offset hoffset

theorem sub_bands_classify {lower upper k : ℕ}
    (hcheck : ∀ i, lower ≤ i → i < upper → subBand i = true)
    (hfirst : subStart lower ≤ k) (hlast : k < subStart upper)
    (hmax : k < 387590) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  have hminimum : 201 ≤ k := by unfold subStart at hfirst; omega
  let i := (k - 201) / 1024
  let offset := (k - 201) % 1024
  have hdiv : offset + 1024 * i = k - 201 := Nat.mod_add_div (k - 201) 1024
  have hmod : offset < 1024 := Nat.mod_lt _ (by decide)
  have hlo : lower ≤ i := by unfold subStart at hfirst; omega
  have hhi : i < upper := by unfold subStart at hlast; omega
  have hstart : subStart i ≤ k := by unfold subStart; omega
  have hend : k < subStart i + subCount i := by
    unfold subCount subStart
    omega
  exact sub_band_classifies (hcheck i hlo hhi) hstart hend

end GraysonFinite.Compact
