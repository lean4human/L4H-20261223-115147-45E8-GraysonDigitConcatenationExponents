import ExtraBlocks

namespace GraysonFinite.Extra

private theorem decimal_split (width n : ℕ) (hw : 0 < width) :
    (Nat.digits 10 n).sum =
      (Nat.digits 10 (n % 10 ^ width)).sum + (Nat.digits 10 (n / 10 ^ width)).sum := by
  by_cases h : n < 10 ^ width
  · simp [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  · exact congrArg Prod.fst (digitStats_split hw (Nat.div_pos (Nat.le_of_not_gt h) (by positivity)))

private theorem digit_of_single {n : ℕ} (hn : n < 10) : (Nat.digits 10 n).sum = n := by
  by_cases h : n = 0
  · simp [h]
  · rw [Nat.digits_eq_cons_digits_div (by decide) h, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn]
    simp

private def sumSmall : ℕ → ℕ → ℕ
  | 0, _ => 0
  | places + 1, n => n % 10 + sumSmall places (n / 10)

private theorem sumSmall_correct {places n : ℕ} (hn : n < 10 ^ places) :
    sumSmall places n = (Nat.digits 10 n).sum := by
  induction places generalizing n with
  | zero =>
    have hz : n = 0 := by simpa using hn
    simp [sumSmall, hz]
  | succ places ih =>
    have hdiv : n / 10 < 10 ^ places :=
      (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ] using hn)
    simp only [sumSmall, ih hdiv]
    rw [decimal_split 1 n (by decide), pow_one, digit_of_single (Nat.mod_lt _ (by decide))]

private def sumFast : ℕ → ℕ → ℕ
  | 0, n => sumSmall 16 n
  | d + 1, n =>
    let divisor := 10 ^ (16 * 2 ^ d)
    if n < divisor then sumFast d n else
      let high := n / divisor
      let low := n - high * divisor
      sumFast d low + sumFast d high

private theorem sumFast_correct {depth n : ℕ} (hn : n < 10 ^ (16 * 2 ^ depth)) :
    sumFast depth n = (Nat.digits 10 n).sum := by
  induction depth generalizing n with
  | zero => exact sumSmall_correct hn
  | succ depth ih =>
    simp only [sumFast]
    split
    · rename_i h
      exact ih h
    · let places := 16 * 2 ^ depth
      have hpow : 0 < (10 : ℕ) ^ places := by positivity
      have hlo : n % 10 ^ places < 10 ^ places := Nat.mod_lt _ hpow
      have hhi : n / 10 ^ places < 10 ^ places := by
        apply (Nat.div_lt_iff_lt_mul hpow).mpr
        rw [← pow_add]
        have heq : places + places = 16 * 2 ^ depth.succ := by
          unfold places
          rw [pow_succ]
          omega
        rwa [heq]
      have hsub : n - n / 10 ^ places * 10 ^ places = n % 10 ^ places := by
        have h := Nat.mod_add_div n (10 ^ places)
        rw [Nat.mul_comm] at h
        omega
      change sumFast depth (n - n / 10 ^ places * 10 ^ places) +
          sumFast depth (n / 10 ^ places) = _
      rw [hsub, ih hlo, ih hhi, ← decimal_split places n (by dsimp [places]; positivity)]

private def blockInput (k i : ℕ) : ℕ :=
  let base := (10 : ℕ) ^ width
  ((1 <<< k) / base ^ i) % base

private theorem blockInput_correct (k i : ℕ) : blockInput k i = decimalBlock width (2 ^ k) i := by
  simp only [blockInput, decimalBlock]
  rw [Nat.shiftLeft_eq, one_mul, ← pow_mul]

def computeBlockFast (k i : ℕ) : ℕ := sumFast 14 (blockInput k i)

theorem computeBlockFast_correct (k i : ℕ) : computeBlockFast k i = computeBlock k i := by
  unfold computeBlockFast
  rw [blockInput_correct, computeBlock_correct]
  apply sumFast_correct
  have hfit : decimalBlock width (2 ^ k) i < 10 ^ width := Nat.mod_lt _ (by positivity)
  have heq : width = 16 * 2 ^ 14 := by decide
  rwa [← heq]

end GraysonFinite.Extra
