import Prefix

namespace GraysonFinite

/-- On a zero-containing power, only the product-first concatenation can hit. -/
theorem hit_iff_digitSum_of_zero {k : ℕ} (hzero : 0 ∈ Nat.digits 10 (2 ^ k)) :
    graysonHit k ↔ ∃ m : ℕ, graysonSum k = 2 ^ m := by
  have hprod : graysonProduct k = 0 := List.prod_eq_zero_iff.mpr hzero
  have hleft : graysonJoin (graysonSum k) (graysonProduct k) = graysonSum k * 10 := by
    simp [hprod, graysonJoin]
  have hright : graysonJoin (graysonProduct k) (graysonSum k) = graysonSum k := by
    simp [hprod, graysonJoin]
  unfold graysonHit
  rw [hleft, hright]
  constructor
  · rintro ⟨m, hm | hm⟩
    · have hdiv : 5 ∣ (2 : ℕ) ^ m :=
        hm ▸ dvd_mul_of_dvd_right (by decide : 5 ∣ (10 : ℕ)) _
      exact ((by decide : ¬ 5 ∣ (2 : ℕ)) (Nat.Prime.dvd_of_dvd_pow (by decide) hdiv)).elim
    · exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, Or.inr hm⟩

def earlyZeroCheck : Bool :=
  (List.range 339).all fun j ↦ (Nat.digits 10 (2 ^ (87 + j))).contains 0

theorem early_zero {k : ℕ} (hfirst : 87 ≤ k) (hlast : k < 426) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  have hall : earlyZeroCheck = true := by decide +kernel
  have hm : k - 87 ∈ List.range 339 := List.mem_range.mpr (by omega)
  have hz := List.all_eq_true.mp hall (k - 87) hm
  simpa [show 87 + (k - 87) = k by omega] using hz

end GraysonFinite
