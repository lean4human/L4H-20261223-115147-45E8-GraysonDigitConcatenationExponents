import CompactScan

namespace GraysonFinite.Compact

def screenedPowerTwo (mask x : ℕ) : Bool :=
  isPowerTwo (x % 255) && isPowerTwo (sum mask x)

def screenedCheck (carryMask sumMask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, k, x =>
    (screenedPowerTwo sumMask x == graysonInitial.contains k) &&
      screenedCheck carryMask sumMask n (k + 1) (step carryMask x)

private theorem digits_mod255 (digits : List ℕ) :
    Nat.ofDigits radix digits % 255 = digits.sum % 255 := by
  rw [Nat.ofDigits_mod, show radix % 255 = 1 by decide]
  have h : Nat.ofDigits 1 digits = digits.sum := by
    induction digits with
    | nil => simp [Nat.ofDigits]
    | cons d tail ih => simp [Nat.ofDigits, ih]
  rw [h]

private theorem pow_mod255 (m : ℕ) : (2 : ℕ) ^ m % 255 = 2 ^ (m % 8) := by
  have hsplit : m = m % 8 + 8 * (m / 8) := (Nat.mod_add_div m 8).symm
  have hhi : ((2 : ℕ) ^ 8) ^ (m / 8) % 255 = 1 := by
    rw [Nat.pow_mod, show (2 : ℕ) ^ 8 % 255 = 1 by decide, one_pow]
    decide
  calc
    (2 : ℕ) ^ m % 255 = (2 ^ (m % 8) * (2 ^ 8) ^ (m / 8)) % 255 := by
      conv_lhs => rw [hsplit, pow_add, pow_mul]
    _ = 2 ^ (m % 8) := by
      rw [Nat.mul_mod, hhi, mul_one, Nat.mod_mod]
      have hdeg : m % 8 ≤ 7 := by omega
      exact Nat.mod_eq_of_lt
        ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hdeg).trans_lt (by decide))

theorem screenedPowerTwo_correct {groups n : ℕ} (hfit : n < 10 ^ (3 * groups))
    (hsum : (Nat.digits 10 n).sum < 16777215) :
    screenedPowerTwo (tripleMask groups) (packedDigits n) =
      isPowerTwo (sum (tripleMask groups) (packedDigits n)) := by
  unfold screenedPowerTwo
  rw [sum_correct hfit hsum]
  unfold packedDigits
  rw [digits_mod255]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, isPowerTwo_spec]
  refine ⟨And.right, ?_⟩
  rintro ⟨m, hm⟩
  exact ⟨⟨m % 8, (congrArg (fun v : ℕ ↦ v % 255) hm).trans (pow_mod255 m)⟩, ⟨m, hm⟩⟩

private theorem digit_sum_upper {w n : ℕ} (hfit : n < 10 ^ w) :
    (Nat.digits 10 n).sum ≤ 9 * w := by
  have hlen : (Nat.digits 10 n).length ≤ w :=
    (Nat.digits_length_le_iff (by decide : 1 < (10 : ℕ)) _).mpr hfit
  have bound (digits : List ℕ) (hd : ∀ d ∈ digits, d < 10) :
      digits.sum ≤ 9 * digits.length := by
    induction digits with
    | nil => simp
    | cons d tail ih =>
      have hhead := hd d (by simp)
      have htail := ih fun x hx ↦ hd x (by simp [hx])
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (bound _ fun x hx ↦ Nat.digits_lt_base (by decide) hx).trans
    (Nat.mul_le_mul_left 9 hlen)

theorem screenedCheck_eq {groups count start : ℕ}
    (hfit : 2 ^ (start + count) < 10 ^ (3 * groups)) (hsum : 9 * (3 * groups) < 16777215) :
    screenedCheck (ones (3 * groups)) (tripleMask groups) count start
        (packedDigits (2 ^ start)) =
      check (ones (3 * groups)) (tripleMask groups) count start (packedDigits (2 ^ start)) := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    have h0 : 2 ^ start < 10 ^ (3 * groups) :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : start ≤ start + (count + 1))).trans_lt hfit
    have hnext : 2 ^ (start + 1 + count) < 10 ^ (3 * groups) := by
      rwa [show start + 1 + count = start + (count + 1) by omega]
    have h1 : 2 ^ (start + 1) < 10 ^ (3 * groups) :=
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : start + 1 ≤ start + 1 + count)).trans_lt hnext
    have hstep : step (ones (3 * groups)) (packedDigits (2 ^ start)) =
        packedDigits (2 ^ (start + 1)) := by
      rw [pow_succ']
      exact step_correct (by simpa only [pow_succ'] using h1)
    simp only [screenedCheck, check]
    rw [screenedPowerTwo_correct h0 ((digit_sum_upper h0).trans_lt hsum), hstep, ih hnext]

def screenedVerify (start count : ℕ) : Bool :=
  let groups := blockGroups (start + count)
  screenedCheck (ones (3 * groups)) (tripleMask groups) count start (encode 13 (2 ^ start))

theorem screenedVerify_eq {start count : ℕ} (hbound : start + count ≤ 400000) :
    screenedVerify start count = verify start count := by
  unfold screenedVerify verify
  rw [encode_correct]
  apply screenedCheck_eq
  · have hle : start + count ≤ 3 * (3 * blockGroups (start + count)) := by
      unfold blockGroups
      omega
    calc
      2 ^ (start + count) ≤ (2 : ℕ) ^ (3 * (3 * blockGroups (start + count))) :=
        Nat.pow_le_pow_right (by decide) hle
      _ = (8 : ℕ) ^ (3 * blockGroups (start + count)) := by rw [pow_mul]; rfl
      _ < _ := by
        apply Nat.pow_lt_pow_left
        · decide
        · unfold blockGroups; omega
  · unfold blockGroups
    omega

theorem screenedVerify_sound {start count : ℕ} (hbound : start + count ≤ 400000)
    (h : screenedVerify start count = true) :
    ∀ j < count, (∃ m : ℕ, graysonSum (start+j) = 2 ^ m) ↔
      start+j ∈ graysonInitial :=
  verify_sound hbound ((screenedVerify_eq hbound).symm.trans h)

end GraysonFinite.Compact
