import CompactDouble

namespace GraysonFinite.Compact

private theorem and_splice {width a b u v : ℕ} (ha : a < 2 ^ width) (hb : b < 2 ^ width) :
    (2 ^ width * u + a) &&& (2 ^ width * v + b) =
      2 ^ width * (u &&& v) + (a &&& b) := by
  have hc : a &&& b < 2 ^ width := (Nat.and_le_left (n := a) (m := b)).trans_lt ha
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc]
  split <;> rfl

private theorem geometric_mask (groups : ℕ) :
    Nat.ofDigits 16777216 (List.replicate groups 1) * 16777215 + 1 =
      16777216 ^ groups := by
  induction groups with
  | zero => simp
  | succ groups ih =>
    simp only [List.replicate_succ, Nat.ofDigits, Nat.cast_id, pow_succ, ← ih]
    ring

private theorem tripleMask_eq (groups : ℕ) :
    tripleMask groups = Nat.ofDigits 16777216 (List.replicate groups 1) * 16711680 := by
  have hpow : 1 <<< (24 * groups) = 16777216 ^ groups := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul]
    rfl
  unfold tripleMask
  rw [hpow, ← geometric_mask groups, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

private theorem tripleMask_succ (groups : ℕ) :
    tripleMask (groups + 1) = 16777216 * tripleMask groups + 16711680 := by
  simp only [tripleMask_eq, List.replicate_succ, Nat.ofDigits, Nat.cast_id]
  ring

private def totals : List ℕ → List ℕ
  | a :: b :: c :: tail => (a + b + c) :: totals tail
  | _ => []

private theorem totals_sum (groups : ℕ) (digits : List ℕ) (hlen : digits.length = 3 * groups) :
    (totals digits).sum = digits.sum := by
  induction groups generalizing digits with
  | zero =>
    have h : digits = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, totals]
  | succ groups ih =>
    rcases digits with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hlen
    all_goals try omega
    have htail : tail.length = 3 * groups := by omega
    simp only [totals, List.sum_cons, ih tail htail]
    omega

/-- Multiplication by 1 + 256 + 256² gives each byte the sum of three consecutive
decimal digits. Keep the third byte of every group and isolate the small spill. -/
private theorem mask_totals (groups : ℕ) (digits : List ℕ) (p q : ℕ)
    (hlen : digits.length = 3 * groups) (hdigits : ∀ d ∈ digits, d < 10)
    (hp : p ≤ 18) (hq : q ≤ 18) :
    (Nat.ofDigits radix digits * 65793 + (p + 256 * q)) &&& tripleMask groups =
      65536 * Nat.ofDigits 16777216 (totals digits) := by
  induction groups generalizing digits p q with
  | zero =>
    have h : digits = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h, tripleMask, totals]
  | succ groups ih =>
    rcases digits with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;>
      simp only [List.length_nil, List.length_cons] at hlen
    all_goals try omega
    have ha := hdigits a (by simp)
    have hb := hdigits b (by simp)
    have hc := hdigits c (by simp)
    have htail : tail.length = 3 * groups := by omega
    have htaildigits : ∀ d ∈ tail, d < 10 := fun d hd ↦ hdigits d (by simp [hd])
    have hrec := ih tail (b + c) c htail htaildigits (by omega) (by omega)
    let lo := a + p + 256 * (a + b + q)
    let slot := a + b + c
    let lowGroup := 65536 * slot + lo
    let highGroups := Nat.ofDigits radix tail * 65793 + ((b + c) + 256 * c)
    have hlo : lo < 2 ^ 16 := by dsimp [lo]; omega
    have hslot : slot < 2 ^ 8 := by dsimp [slot]; omega
    have hgroup : lowGroup < 2 ^ 24 := by dsimp [lowGroup]; omega
    have hdecomp :
        Nat.ofDigits radix (a :: b :: c :: tail) * 65793 + (p + 256 * q) =
          16777216 * highGroups + lowGroup := by
      simp only [Nat.ofDigits, Nat.cast_id, highGroups, lowGroup, lo, slot]
      rw [show radix = 256 by decide]
      ring
    have hlow : lowGroup &&& 16711680 = 65536 * slot := by
      have hpows := and_splice (width := 16) (u := slot) (v := 255) hlo (by decide : 0 < 2 ^ 16)
      norm_num at hpows
      change (65536 * slot + lo) &&& 16711680 = 65536 * slot
      rw [hpows, show (255 : ℕ) = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hslot]
    have hmask := and_splice (width := 24) (u := highGroups) (v := tripleMask groups)
      hgroup (by decide : 16711680 < 2 ^ 24)
    norm_num at hmask
    rw [hdecomp, tripleMask_succ, hmask, hlow]
    change highGroups &&& tripleMask groups = _ at hrec
    rw [hrec]
    simp only [totals, Nat.ofDigits, Nat.cast_id, slot]
    ring

private theorem ofDigits_one (digits : List ℕ) : Nat.ofDigits 1 digits = digits.sum := by
  induction digits with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih => simp [Nat.ofDigits, ih]

theorem sum_correct {groups n : ℕ} (hfit : n < 10 ^ (3 * groups))
    (hsum : (Nat.digits 10 n).sum < 16777215) :
    sum (tripleMask groups) (packedDigits n) = (Nat.digits 10 n).sum := by
  let digits := Nat.digitsAppend 10 (3 * groups) n
  have hlen : digits.length = 3 * groups := Nat.length_digitsAppend (by decide) _ hfit
  have hd : ∀ d ∈ digits, d < 10 := fun d h ↦ Nat.lt_of_mem_digitsAppend (by decide) _ d h
  have hpack : Nat.ofDigits radix digits = packedDigits n := by
    simp [digits, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, packedDigits]
  have hdigitSum : digits.sum = (Nat.digits 10 n).sum := by
    simp [digits, Nat.digitsAppend, List.sum_append]
  have hmask := mask_totals groups digits 0 0 hlen hd (by decide) (by decide)
  simp only [hpack, Nat.mul_zero, Nat.add_zero] at hmask
  unfold sum
  rw [hmask, Nat.shiftRight_eq_div_pow, show (2 : ℕ) ^ 16 = 65536 by decide,
    Nat.mul_div_cancel_left _ (by decide : 0 < 65536), Nat.ofDigits_mod,
    show (16777216 : ℕ) % 16777215 = 1 by decide, ofDigits_one, totals_sum groups digits hlen,
    hdigitSum, Nat.mod_eq_of_lt hsum]

end GraysonFinite.Compact
