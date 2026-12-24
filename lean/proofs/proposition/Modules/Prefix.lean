import Target
import Mathlib

namespace GraysonFinite

def isPowerTwo (n : ℕ) : Bool := decide (n = 2 ^ n.log2)

theorem isPowerTwo_spec (n : ℕ) : isPowerTwo n = true ↔ ∃ m : ℕ, n = 2 ^ m := by
  simp only [isPowerTwo, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨n.log2, h⟩
  · rintro ⟨m, rfl⟩
    rw [Nat.log2_two_pow]

def hitCheck (k : ℕ) : Bool :=
  isPowerTwo (graysonJoin (graysonSum k) (graysonProduct k)) ||
  isPowerTwo (graysonJoin (graysonProduct k) (graysonSum k))

theorem hitCheck_spec (k : ℕ) : hitCheck k = true ↔ graysonHit k := by
  simp only [hitCheck, Bool.or_eq_true, isPowerTwo_spec, graysonHit, exists_or]

def prefixCheck (bound : ℕ) : Bool :=
  (List.range (bound + 1)).all fun k ↦ hitCheck k == graysonInitial.contains k

theorem prefixCheck_spec {bound : ℕ} (h : prefixCheck bound = true) :
    ∀ k : ℕ, k ≤ bound → (graysonHit k ↔ k ∈ graysonInitial) := by
  intro k hk
  have hm : k ∈ List.range (bound + 1) := List.mem_range.mpr (by omega)
  have heq := List.all_eq_true.mp h k hm
  have hab : hitCheck k = graysonInitial.contains k := by simpa using heq
  rw [← hitCheck_spec, hab, List.contains_iff_mem]

theorem verified_prefix_200 :
    ∀ k : ℕ, k ≤ 200 → (graysonHit k ↔ k ∈ graysonInitial) :=
  prefixCheck_spec (by decide +kernel)

theorem printed_examples :
    (2 ^ 6 : ℕ) = 64 ∧ graysonSum 6 = 10 ∧ graysonProduct 6 = 24 ∧
    graysonJoin 10 24 = 1024 ∧ (1024 : ℕ) = 2 ^ 10 ∧
    (2 ^ 85 : ℕ) = 38685626227668133590597632 ∧
    graysonSum 85 = 128 ∧ graysonProduct 85 = 0 ∧
    graysonJoin 0 128 = 128 ∧ (128 : ℕ) = 2 ^ 7 := by decide +kernel

end GraysonFinite
