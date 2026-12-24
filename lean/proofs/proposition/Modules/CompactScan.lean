import CompactGather

namespace GraysonFinite.Compact

private theorem radix_eq_power : radix = 2 ^ 8 := by decide

theorem encode_correct (depth n : ℕ) : encode depth n = packedDigits n := by
  induction depth generalizing n with
  | zero => rfl
  | succ depth ih =>
    simp only [encode]
    split
    · exact ih n
    · rename_i hn
      let w := 16 * 2 ^ depth
      let lo := n % 10 ^ w
      let hi := n / 10 ^ w
      have hlo : lo < 10 ^ w := Nat.mod_lt _ (by positivity)
      have hhi : 0 < hi := Nat.div_pos (Nat.le_of_not_gt hn) (by positivity)
      have hlen : (Nat.digits 10 lo).length ≤ w :=
        (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) lo).mpr hlo
      have hform : Nat.digits 10 n = Nat.digits 10 lo ++
          List.replicate (w - (Nat.digits 10 lo).length) 0 ++ Nat.digits 10 hi := by
        have h := Nat.digits_append_zeroes_append_digits (b := 10)
          (k := w - (Nat.digits 10 lo).length) (m := hi) (n := lo) (by decide) hhi
        rw [Nat.add_sub_of_le hlen] at h
        rw [h]
        exact congrArg (Nat.digits 10) (Nat.mod_add_div n (10 ^ w)).symm
      change encode depth lo + (encode depth hi <<< (8 * w)) = packedDigits n
      rw [ih, ih, Nat.shiftLeft_eq, pow_mul, ← radix_eq_power]
      unfold packedDigits
      rw [hform, Nat.ofDigits_append, Nat.ofDigits_append_replicate_zero,
        List.length_append, List.length_replicate, Nat.add_sub_of_le hlen, mul_comm]

private theorem sum_le_nine_mul_length (digits : List ℕ) (h : ∀ d ∈ digits, d < 10) :
    digits.sum ≤ 9 * digits.length := by
  induction digits with
  | nil => simp
  | cons d ds ih =>
    have hd := h d (by simp)
    have hh := ih (fun x hx ↦ h x (by simp [hx]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem bound_digit_sum {w k : ℕ} (hn : 2 ^ k < 10 ^ w) :
    graysonSum k ≤ 9 * w := by
  have hlen : (Nat.digits 10 (2 ^ k)).length ≤ w :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) _).mpr hn
  exact (sum_le_nine_mul_length _ (fun x hx ↦ Nat.digits_lt_base (by decide) hx)).trans
    (Nat.mul_le_mul_left 9 hlen)

theorem check_sound {groups start count : ℕ}
    (hfit : 2 ^ (start + count) < 10 ^ (3 * groups)) (hsum : 9 * (3 * groups) < 16777215)
    (hcheck : check (ones (3 * groups)) (tripleMask groups) count start (packedDigits (2 ^ start)) = true) :
    ∀ j < count, (∃ m : ℕ, graysonSum (start+j) = 2 ^ m) ↔
      start+j ∈ graysonInitial := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [check, Bool.and_eq_true] at hcheck
    intro j hj
    cases j with
    | zero =>
      rw [Nat.add_zero, ← isPowerTwo_spec]
      have hfit0 : 2 ^ start < 10 ^ (3 * groups) :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show start ≤ start + (count+1) by omega)).trans_lt hfit
      have hsum0 : (Nat.digits 10 (2 ^ start)).sum < 16777215 :=
        (bound_digit_sum hfit0).trans_lt hsum
      have hbool := hcheck.1
      rw [sum_correct hfit0 hsum0] at hbool
      change (isPowerTwo (graysonSum start) == graysonInitial.contains start) = true at hbool
      have hbool' : isPowerTwo (graysonSum start) = graysonInitial.contains start := by
        simpa only [beq_iff_eq] using hbool
      rw [hbool', List.contains_iff_mem]
    | succ j =>
      have hfit1 : 2 ^ (start + 1) < 10 ^ (3 * groups) :=
        (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show start+1 ≤ start + (count+1) by omega)).trans_lt hfit
      have hstep : step (ones (3 * groups)) (packedDigits (2 ^ start)) = packedDigits (2 ^ (start + 1)) := by
        rw [pow_succ']
        exact step_correct (by simpa only [pow_succ'] using hfit1)
      have hcheck' := hcheck.2
      rw [hstep] at hcheck'
      rw [show start + j.succ = start + 1 + j by omega]
      exact ih (by simpa only [show start + 1 + count = start + (count + 1) by omega] using hfit)
        hcheck' j (by omega)

def blockGroups (stop : ℕ) : ℕ := stop / 9 + 1

def verify (start count : ℕ) : Bool :=
  let groups := blockGroups (start + count)
  check (ones (3 * groups)) (tripleMask groups) count start (encode 13 (2 ^ start))

private theorem fit_blockGroups (stop : ℕ) : 2 ^ stop < 10 ^ (3 * blockGroups stop) := by
  have hle : stop ≤ 3 * (3 * blockGroups stop) := by unfold blockGroups; omega
  calc
    2 ^ stop ≤ (2 : ℕ) ^ (3 * (3 * blockGroups stop)) := Nat.pow_le_pow_right (by decide) hle
    _ = (8 : ℕ) ^ (3 * blockGroups stop) := by rw [pow_mul]; rfl
    _ < _ := by
      apply Nat.pow_lt_pow_left
      · decide
      · unfold blockGroups; omega

theorem verify_sound {start count : ℕ} (hbound : start + count ≤ 400000)
    (h : verify start count = true) :
    ∀ j < count, (∃ m : ℕ, graysonSum (start+j) = 2 ^ m) ↔
      start+j ∈ graysonInitial := by
  unfold verify at h
  rw [encode_correct] at h
  apply check_sound (fit_blockGroups (start+count)) _ h
  unfold blockGroups
  omega

end GraysonFinite.Compact
