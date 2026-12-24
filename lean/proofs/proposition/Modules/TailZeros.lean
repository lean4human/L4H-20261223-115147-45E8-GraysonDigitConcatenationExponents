import SplitDigits

namespace GraysonFinite

/-- Detect zero among a specified number of low digit positions, including padding. -/
def zeroWidth : ℕ → ℕ → Bool
  | 0, _ => false
  | w + 1, n => decide (n % 10 = 0) || zeroWidth w (n / 10)

theorem zeroWidth_correct {w n : ℕ} (hw : 0 < w) (hn : n < 10 ^ w) :
    zeroWidth w n =
      ((digitStats n).2 || decide (n < 10 ^ (w - 1))) := by
  induction w generalizing n with
  | zero => omega
  | succ w ih =>
    by_cases hz : n = 0
    · subst n
      simp [zeroWidth, show (0 : ℕ) < 10 ^ w by positivity]
    rw [zeroWidth]
    have hd := Nat.digits_eq_cons_digits_div (show 1 < (10 : ℕ) by decide) hz
    cases w with
    | zero =>
      have hsmall : n < 10 := by simpa using hn
      have hdiv : n / 10 = 0 := Nat.div_eq_of_lt hsmall
      have hmod : n % 10 = n := Nat.mod_eq_of_lt hsmall
      simp [digitStats, hd, hz, Ne.symm hz, hdiv, hmod, zeroWidth]
    | succ u =>
      have hquot : n / 10 < 10 ^ (u + 1) :=
        (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.pow_succ] using hn)
      have hequiv : (n / 10 < 10 ^ u) ↔ n < 10 ^ (u + 1) := by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.pow_succ]
      rw [ih (by omega) hquot]
      have hcontains : (digitStats n).2 =
          (decide (n % 10 = 0) || (digitStats (n / 10)).2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [digitStats, hd, Bool.or_eq_true, List.contains_iff_mem,
          List.mem_cons, decide_eq_true_eq]
        exact or_congr eq_comm Iff.rfl
      have hdec : decide (n / 10 < 10 ^ u) = decide (n < 10 ^ (u + 1)) :=
        Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using hequiv)
      rw [hcontains, show u + 1 - 1 = u by omega,
        show u + 1 + 1 - 1 = u + 1 by omega, hdec]
      exact (Bool.or_assoc _ _ _).symm

theorem zeroWidth_residue_sound {w n : ℕ} (hw : 0 < w) (hn : 10 ^ w ≤ n)
    (h : zeroWidth w (n % 10 ^ w) = true) : 0 ∈ Nat.digits 10 n := by
  have hhi : 0 < n / 10 ^ w := Nat.div_pos hn (by positivity)
  have hlo : n % 10 ^ w < 10 ^ w := Nat.mod_lt _ (by positivity)
  rw [zeroWidth_correct hw hlo] at h
  have hsplit := congrArg Prod.snd (digitStats_split hw hhi)
  change (digitStats n).2 =
    (((digitStats (n % 10 ^ w)).2 || decide (n % 10 ^ w < 10 ^ (w - 1))) ||
      (digitStats (n / 10 ^ w)).2) at hsplit
  rw [h] at hsplit
  simpa [digitStats] using hsplit

def zeroRun (w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | count + 1, residue =>
    zeroWidth w residue && zeroRun w count ((2 * residue) % 10 ^ w)

theorem zeroRun_residue {w count start : ℕ}
    (h : zeroRun w count (2 ^ start % 10 ^ w) = true) :
    ∀ j < count, zeroWidth w (2 ^ (start + j) % 10 ^ w) = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    simp only [zeroRun, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have hstep : (2 * (2 ^ start % 10 ^ w)) % 10 ^ w = 2 ^ (start + 1) % 10 ^ w := by
        rw [Nat.pow_succ, mul_comm (2 ^ start) 2]
        have hmul := Nat.mul_mod 2 (2 ^ start % 10 ^ w) (10 ^ w)
        simp only [Nat.mod_mod] at hmul
        exact hmul.trans (Nat.mul_mod 2 (2 ^ start) (10 ^ w)).symm
      have htail := h.2
      rw [hstep] at htail
      rw [show start + j.succ = start + 1 + j by omega]
      exact ih htail j (by omega)

theorem zeroRun_sound {w count start : ℕ} (hw : 0 < w) (hs : 10 ^ w ≤ 2 ^ start)
    (h : zeroRun w count (2 ^ start % 10 ^ w) = true) :
    ∀ j < count, 0 ∈ Nat.digits 10 (2 ^ (start + j)) := by
  intro j hj
  apply zeroWidth_residue_sound hw (hs.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  exact zeroRun_residue h j hj

end GraysonFinite
