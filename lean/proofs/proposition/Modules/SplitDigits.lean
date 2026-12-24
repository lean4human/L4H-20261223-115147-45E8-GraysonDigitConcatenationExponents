import Prefix

namespace GraysonFinite

def digitStats (n : ℕ) : ℕ × Bool :=
  let digits := Nat.digits 10 n
  (digits.sum, digits.contains 0)

/-- The low block has exactly w places, so zeros from its padding count. -/
theorem digitStats_split {w n : ℕ} (hw : 0 < w) (hh : 0 < n / 10 ^ w) :
    digitStats n =
      let lo := n % 10 ^ w
      let hi := n / 10 ^ w
      ((digitStats lo).1 + (digitStats hi).1,
        (digitStats lo).2 || decide (lo < 10 ^ (w - 1)) || (digitStats hi).2) := by
  let lo := n % 10 ^ w
  let hi := n / 10 ^ w
  let len := (Nat.digits 10 lo).length
  have hlo : lo < 10 ^ w := Nat.mod_lt _ (by positivity)
  have hlen : len ≤ w :=
    (Nat.digits_length_le_iff (show 1 < (10 : ℕ) by decide) lo).mpr hlo
  have ha := Nat.digits_append_zeroes_append_digits
    (b := 10) (k := w - len) (m := hi) (n := lo) (by decide) hh
  change Nat.digits 10 lo ++ List.replicate (w - len) 0 ++ Nat.digits 10 hi =
    Nat.digits 10 (lo + 10 ^ (len + (w - len)) * hi) at ha
  rw [Nat.add_sub_of_le hlen] at ha
  have hform : Nat.digits 10 n =
      Nat.digits 10 lo ++ List.replicate (w - len) 0 ++ Nat.digits 10 hi := by
    rw [ha]
    exact congrArg (Nat.digits 10) (Nat.mod_add_div n (10 ^ w)).symm
  have hpad : 0 < w - len ↔ lo < 10 ^ (w - 1) := by
    rw [← Nat.digits_length_le_iff (show 1 < (10 : ℕ) by decide) lo]
    change 0 < w - len ↔ len ≤ w - 1
    omega
  apply Prod.ext
  · change (Nat.digits 10 n).sum = (Nat.digits 10 lo).sum + (Nat.digits 10 hi).sum
    rw [hform]
    simp
  · change (Nat.digits 10 n).contains 0 =
      ((Nat.digits 10 lo).contains 0 || decide (lo < 10 ^ (w - 1)) ||
        (Nat.digits 10 hi).contains 0)
    apply Bool.eq_iff_iff.mpr
    have heq : w - len ≠ 0 ↔ lo < 10 ^ (w - 1) := Nat.pos_iff_ne_zero.symm.trans hpad
    simp [hform, Bool.or_eq_true, List.mem_replicate, heq, or_assoc]

def fastStats (depth n : ℕ) : ℕ × Bool :=
  match depth with
  | 0 => digitStats n
  | d + 1 =>
    let width := 16 * 2 ^ d
    let base := 10 ^ width
    let hi := n / base
    if hi = 0 then
      fastStats d n
    else
      let lo := n % base
      let left := fastStats d lo
      let right := fastStats d hi
      (left.1 + right.1, left.2 || decide (lo < 10 ^ (width - 1)) || right.2)

theorem fastStats_eq (depth n : ℕ) : fastStats depth n = digitStats n := by
  induction depth generalizing n with
  | zero => rfl
  | succ d ih =>
    simp only [fastStats]
    split
    · exact ih n
    · rename_i h
      simp only [ih]
      exact (digitStats_split (by positivity) (Nat.pos_of_ne_zero h)).symm

end GraysonFinite
