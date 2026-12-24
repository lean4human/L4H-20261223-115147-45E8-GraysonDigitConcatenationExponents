import PackedScan

namespace GraysonFinite.Packed

def bandStart (i : ℕ) : ℕ := 201 + 2048 * i

def bandCount (i : ℕ) : ℕ := min 2048 (387590 - bandStart i)

def band (i : ℕ) : Bool := verify (bandStart i) (bandCount i)

theorem band_classifies {i k : ℕ} (hcheck : band i = true)
    (hfirst : bandStart i ≤ k) (hlast : k < bandStart i + bandCount i) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  have hbound : bandStart i + bandCount i ≤ 400000 := by
    unfold bandCount at hlast ⊢
    omega
  let offset := k - bandStart i
  have hadd : bandStart i + offset = k := Nat.add_sub_of_le hfirst
  have hoffset : offset < bandCount i := by omega
  rw [← hadd]
  exact verify_sound hbound hcheck offset hoffset

theorem bands_classify (hcheck : ∀ i < 190, band i = true) {k : ℕ}
    (hfirst : 201 ≤ k) (hlast : k < 387590) :
    (∃ m : ℕ, graysonSum k = 2 ^ m) ↔ k ∈ graysonInitial := by
  let i := (k - 201) / 2048
  let j := (k - 201) % 2048
  have hdiv : j + 2048 * i = k - 201 := Nat.mod_add_div (k - 201) 2048
  have hmod : j < 2048 := Nat.mod_lt _ (by decide)
  have hi : i < 190 := by omega
  have hstart : bandStart i ≤ k := by unfold bandStart; omega
  have hend : k < bandStart i + bandCount i := by
    unfold bandCount bandStart
    omega
  exact band_classifies (hcheck i hi) hstart hend

end GraysonFinite.Packed
