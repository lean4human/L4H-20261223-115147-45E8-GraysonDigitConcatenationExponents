import CompactScan
import SplitDigits

open scoped BigOperators

namespace GraysonFinite.Extra

def decimalBlock (width n i : ℕ) : ℕ := (n / 10 ^ (width * i)) % 10 ^ width

private theorem digit_sum_split {width : ℕ} (hw : 0 < width) (n : ℕ) :
    (Nat.digits 10 n).sum =
      (Nat.digits 10 (n % 10 ^ width)).sum + (Nat.digits 10 (n / 10 ^ width)).sum := by
  by_cases hz : n / 10 ^ width = 0
  · have hlt : n < 10 ^ width := by
      by_contra! hge
      have := Nat.div_pos hge (by positivity : 0 < (10 : ℕ) ^ width)
      omega
    simp [hz, Nat.mod_eq_of_lt hlt]
  · exact congrArg Prod.fst (digitStats_split hw (Nat.pos_of_ne_zero hz))

theorem digit_sum_eq_blocks {width count n : ℕ} (hw : 0 < width)
    (hn : n < 10 ^ (width * count)) :
    (Nat.digits 10 n).sum =
      ∑ i ∈ Finset.range count, (Nat.digits 10 (decimalBlock width n i)).sum := by
  induction count generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    simp [hz]
  | succ count ih =>
    have hquotient : n / 10 ^ width < 10 ^ (width * count) := by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rwa [← pow_add, ← Nat.mul_succ]
    rw [Finset.sum_range_succ', digit_sum_split hw n, ih hquotient]
    simp only [decimalBlock, mul_zero, pow_zero, Nat.div_one]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ, add_comm (width * i)]

def width : ℕ := 262144

def computeBlock (k i : ℕ) : ℕ :=
  Compact.sum (Compact.tripleMask 87382) (Compact.encode 14 (decimalBlock width (2 ^ k) i))

private theorem compact_sum_eq_digits {w groups depth n : ℕ} (hfit : n < 10 ^ w)
    (hwidth : w ≤ 3 * groups) (hsize : 9 * w < 16777215) :
    Compact.sum (Compact.tripleMask groups) (Compact.encode depth n) = (Nat.digits 10 n).sum := by
  have hlen : (Nat.digits 10 n).length ≤ w :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) _).mpr hfit
  have bound (digits : List ℕ) (hd : ∀ d ∈ digits, d < 10) :
      digits.sum ≤ 9 * digits.length := by
    induction digits with
    | nil => simp
    | cons d tail ih =>
      have hh := hd d (by simp)
      have ht := ih fun x hx ↦ hd x (by simp [hx])
      simp only [List.sum_cons, List.length_cons]
      omega
  have hsum := bound (Nat.digits 10 n) fun x hx ↦ Nat.digits_lt_base (by decide) hx
  have hsmall : (Nat.digits 10 n).sum < 16777215 := by omega
  have hfit' : n < 10 ^ (3 * groups) := hfit.trans_le (Nat.pow_le_pow_right (by decide) hwidth)
  rw [Compact.encode_correct, Compact.sum_correct hfit' hsmall]

theorem computeBlock_correct (k i : ℕ) :
    computeBlock k i = (Nat.digits 10 (decimalBlock width (2 ^ k) i)).sum :=
  compact_sum_eq_digits (w := width) (Nat.mod_lt _ (by positivity)) (by decide) (by decide)

private theorem power_fits {k count : ℕ} (hc : 0 < count) (hk : k ≤ 93 * (width * count / 28)) :
    2 ^ k < 10 ^ (width * count) := by
  let groups := width * count / 28
  have hgroups : 0 < groups := by dsimp [groups, width]; omega
  have hwidth : 28 * groups ≤ width * count := by dsimp [groups, width]; omega
  calc
    2 ^ k ≤ (2 : ℕ) ^ (93 * groups) := Nat.pow_le_pow_right (by decide) hk
    _ = (2 ^ 93) ^ groups := by rw [pow_mul]
    _ < (10 ^ 28) ^ groups := Nat.pow_lt_pow_left (by decide +kernel) (by omega)
    _ = 10 ^ (28 * groups) := by rw [pow_mul]
    _ ≤ 10 ^ (width * count) := Nat.pow_le_pow_right (by decide) hwidth

theorem extra_sum_certificate {k count total : ℕ} (hc : 0 < count)
    (hk : k ≤ 93 * (width * count / 28)) (claimed : ℕ → ℕ)
    (hblocks : ∀ i < count, computeBlock k i = claimed i)
    (htotal : (∑ i ∈ Finset.range count, claimed i) = total) :
    graysonSum k = total := by
  unfold graysonSum
  rw [digit_sum_eq_blocks (by decide : 0 < width) (power_fits hc hk), ← htotal]
  exact Finset.sum_congr rfl fun i hi ↦
    (computeBlock_correct k i).symm.trans (hblocks i (Finset.mem_range.mp hi))

end GraysonFinite.Extra
