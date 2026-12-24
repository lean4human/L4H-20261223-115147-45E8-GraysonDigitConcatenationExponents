import TailZeros

namespace GraysonFinite

def powTwoMod (modulus : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % modulus) fun bit _ r ↦
    if bit then (r * r * 2) % modulus else (r * r) % modulus

private theorem powTwoMod_bit (m n : ℕ) (b : Bool) :
    powTwoMod m (Nat.bit b n) =
      if b then (powTwoMod m n * powTwoMod m n * 2) % m
      else (powTwoMod m n * powTwoMod m n) % m := by
  unfold powTwoMod
  rw [Nat.binaryRec_eq]
  exact Or.inl (by simp)

theorem powTwoMod_eq (m n : ℕ) : powTwoMod m n = 2 ^ n % m := by
  induction n using Nat.binaryRec with
  | zero => rfl
  | bit b n ih =>
    rw [powTwoMod_bit, ih]
    have hs : (2 ^ n % m * (2 ^ n % m)) % m = (2 ^ n * 2 ^ n) % m :=
      (Nat.mul_mod _ _ _).symm
    cases b
    · simpa only [Bool.false_eq_true, ite_false, Nat.bit_false_apply, two_mul, pow_add] using hs
    · simp only [ite_true, Nat.bit_true_apply, two_mul, pow_add, pow_one]
      calc
        _ = ((2 ^ n % m * (2 ^ n % m)) % m * 2) % m := (Nat.mod_mul_mod _ _ _).symm
        _ = ((2 ^ n * 2 ^ n) % m * 2) % m := by rw [hs]
        _ = _ := Nat.mod_mul_mod _ _ _

private def listedWidth (k : ℕ) : ℕ := if k = 85 then 25 else 40

private def listedCheck (k : ℕ) : Bool :=
  if k < 85 then true else zeroWidth (listedWidth k) (powTwoMod (10 ^ listedWidth k) k)

private theorem listedCertificate :
    (graysonInitial ++ graysonExtra).all listedCheck = true := by decide +kernel

theorem listed_zero_product_clause :
    ∀ k ∈ graysonInitial ++ graysonExtra, 85 ≤ k →
      0 ∈ Nat.digits 10 (2 ^ k) ∧ graysonProduct k = 0 ∧
        graysonJoin (graysonProduct k) (graysonSum k) = graysonSum k := by
  intro k hmem hk
  have hcheck := List.all_eq_true.mp listedCertificate k hmem
  have hw : 0 < listedWidth k := by unfold listedWidth; split <;> decide
  have hcase : k = 85 ∨ 176 ≤ k := by
    simp only [graysonInitial, graysonExtra, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    omega
  have hsize : 10 ^ listedWidth k ≤ 2 ^ k := by
    unfold listedWidth
    split
    · rename_i h
      subst k
      decide +kernel
    · rename_i h
      have hin : 176 ≤ k := hcase.resolve_left h
      exact (show 10 ^ 40 ≤ (2 : ℕ) ^ 176 by decide +kernel).trans
        (Nat.pow_le_pow_right (by decide) hin)
  have hz : 0 ∈ Nat.digits 10 (2 ^ k) := zeroWidth_residue_sound hw hsize (by
    simpa only [listedCheck, ite_eq_right (not_lt_of_ge hk), powTwoMod_eq] using hcheck)
  have hp : graysonProduct k = 0 := List.prod_eq_zero_iff.mpr hz
  exact ⟨hz, hp, by simp [graysonJoin, hp]⟩

end GraysonFinite
