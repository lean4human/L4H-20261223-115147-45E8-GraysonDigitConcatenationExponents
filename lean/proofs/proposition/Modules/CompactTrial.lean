import Prefix

namespace GraysonFinite.Compact

def radix : ℕ := 1 <<< 8
def high : ℕ := 1 <<< 5
def ones (width : ℕ) : ℕ := ((1 <<< (8 * width)) - 1) / (radix - 1)
def carry (mask x : ℕ) : ℕ := (((x <<< 1) + (high - 10) * mask) &&& (high * mask)) >>> 5

def step (mask x : ℕ) : ℕ :=
  let c := carry mask x
  (x <<< 1) + (c <<< 8) - 10 * c

def tripleMask (groups : ℕ) : ℕ :=
  (((1 <<< (24 * groups)) - 1) / 16777215) * 16711680

def sum (mask x : ℕ) : ℕ :=
  (((x * 65793) &&& mask) >>> 16) % 16777215

def check (carryMask sumMask : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | n + 1, k, x =>
    (isPowerTwo (sum sumMask x) == graysonInitial.contains k) &&
      check carryMask sumMask n (k + 1) (step carryMask x)

/-- Build an initial packed value by dividing into fixed-width decimal blocks. -/
def encode : ℕ → ℕ → ℕ
  | 0, n => Nat.ofDigits radix (Nat.digits 10 n)
  | depth + 1, n =>
    let width := 16 * 2 ^ depth
    let divisor := 10 ^ width
    if n < divisor then encode depth n
    else encode depth (n % divisor) + (encode depth (n / divisor) <<< (8 * width))

end GraysonFinite.Compact
