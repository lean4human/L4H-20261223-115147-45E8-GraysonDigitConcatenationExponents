import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Finset.Card

def graysonSum (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).sum

def graysonProduct (k : ℕ) : ℕ := (Nat.digits 10 (2 ^ k)).prod

def graysonJoin (x y : ℕ) : ℕ := x * 10 ^ (max 1 (Nat.digits 10 y).length) + y

def graysonHit (k : ℕ) : Prop :=
  ∃ m : ℕ, graysonJoin (graysonSum k) (graysonProduct k) = 2 ^ m ∨
    graysonJoin (graysonProduct k) (graysonSum k) = 2 ^ m

def graysonInitial : List ℕ :=
  [6,85,176,194,200,375,1517,1523,3042,5953,6043,6109,12068,12104,96251,
   193734,386797,387589]

def graysonExtra : List ℕ :=
  [1545477,3092224,3098800,6188717,6191693,6199469,24753865,99084345]

def wishpool_target_prop : Prop :=
  (∀ k : ℕ, k ≤ 387589 → (graysonHit k ↔ k ∈ graysonInitial)) ∧
  (∀ k ∈ graysonExtra, graysonHit k) ∧
  (∀ k ∈ graysonInitial ++ graysonExtra, 85 ≤ k →
    0 ∈ Nat.digits 10 (2 ^ k) ∧ graysonProduct k = 0 ∧
    graysonJoin (graysonProduct k) (graysonSum k) = graysonSum k) ∧
  (2 ^ 6 : ℕ) = 64 ∧ graysonSum 6 = 10 ∧ graysonProduct 6 = 24 ∧
  graysonJoin 10 24 = 1024 ∧ (1024 : ℕ) = 2 ^ 10 ∧
  (2 ^ 85 : ℕ) = 38685626227668133590597632 ∧
  graysonSum 85 = 128 ∧ graysonProduct 85 = 0 ∧
  graysonJoin 0 128 = 128 ∧ (128 : ℕ) = 2 ^ 7
