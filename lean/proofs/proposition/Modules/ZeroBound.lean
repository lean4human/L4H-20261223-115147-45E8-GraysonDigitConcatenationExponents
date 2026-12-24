import Reduction

namespace GraysonFinite

private theorem pow_bound_trans {m base lower upper : ℕ} (hb : 0 < base) (h0 : m ≤ base ^ lower)
    (h1 : lower ≤ upper) : m ≤ base ^ upper :=
  h0.trans (Nat.pow_le_pow_right hb h1)

theorem low_decimal_bound (i : ℕ) : 10 ^ 128 ≤ (2 : ℕ) ^ (426 + 4096 * i) := by
  exact pow_bound_trans (m := 10 ^ 128) (base := 2) (lower := 426) (upper := 426 + 4096 * i)
    (by decide) (by decide +kernel) (Nat.le_add_right 426 (4096 * i))

end GraysonFinite
