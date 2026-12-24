import PackedTrial

namespace GraysonFinite.Packed

private theorem radix_eq : radix = 2 ^ 24 := by decide
private theorem high_eq : high = 2 ^ 5 := by decide

private theorem ones_product (w : ℕ) :
    Nat.ofDigits radix (List.replicate w 1) * (radix - 1) + 1 = radix ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ, Nat.ofDigits, Nat.pow_succ, ← ih]
    change (1 + radix * Nat.ofDigits radix (List.replicate w 1)) *
      (radix - 1) + 1 = (Nat.ofDigits radix (List.replicate w 1) * (radix - 1) + 1) * radix
    have hx : (radix - 1) + 1 = radix := by decide
    calc
      _ = (radix - 1 + 1) + radix * Nat.ofDigits radix (List.replicate w 1) *
          (radix - 1) := by ring
      _ = _ := by rw [hx]; ring

private theorem ones_eq_pack (w : ℕ) :
    ones w = Nat.ofDigits radix (List.replicate w 1) := by
  have hshift : 1 <<< (24 * w) = radix ^ w := by
    rw [Nat.shiftLeft_eq, one_mul, pow_mul, radix_eq]
  have hsub : radix ^ w - 1 = Nat.ofDigits radix (List.replicate w 1) * (radix - 1) := by
    rw [← ones_product w, Nat.add_sub_cancel]
  rw [ones, hshift, hsub, Nat.mul_div_cancel _ (by decide : 0 < radix - 1)]

private theorem ones_succ (w : ℕ) : ones (w + 1) = 1 + radix * ones w := by
  simp only [ones_eq_pack, List.replicate_succ, Nat.ofDigits, Nat.cast_id]

private theorem pack_affine (digits : List ℕ) (a b : ℕ) :
    Nat.ofDigits radix (digits.map (fun v ↦ a * v + b)) =
      a * Nat.ofDigits radix digits + b * ones digits.length := by
  induction digits with
  | nil => simp [Nat.ofDigits, ones]
  | cons d ds ih =>
    simp only [List.map_cons, Nat.ofDigits, Nat.cast_id, List.length_cons, ones_succ, ih]
    ring

private theorem pack_scale (digits : List ℕ) (a : ℕ) :
    Nat.ofDigits radix (digits.map (fun v ↦ a * v)) = a * Nat.ofDigits radix digits := by
  simpa using pack_affine digits a 0

private theorem pack_mask (w : ℕ) (d : ℕ) :
    Nat.ofDigits radix (List.replicate w d) = d * ones w := by
  rw [ones_eq_pack]
  simpa using pack_scale (List.replicate w 1) d

private theorem land_splice {a b u v : ℕ} (ha : a < radix) (hb : b < radix) :
    (radix * u + a) &&& (radix * v + b) = radix * (u &&& v) + (a &&& b) := by
  have hc : a &&& b < radix := (Nat.and_le_left (n := a) (m := b)).trans_lt ha
  simp only [radix_eq] at ha hb hc ⊢
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hc]
  split <;> rfl

private theorem pack_land_mask (digits : List ℕ) {d : ℕ}
    (hd : d < radix) (h : ∀ a ∈ digits, a < radix) :
    Nat.ofDigits radix digits &&& Nat.ofDigits radix (List.replicate digits.length d) =
      Nat.ofDigits radix (digits.map (fun a ↦ a &&& d)) := by
  induction digits with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih =>
    simp only [List.length_cons, List.replicate_succ, Nat.ofDigits, Nat.cast_id, List.map_cons]
    rw [add_comm a, add_comm d, land_splice (h a (by simp)) hd, ih]
    · rw [add_comm]
    · exact fun x hx ↦ h x (by simp [hx])

private def laneCarry (d : ℕ) : ℕ := 2 * d / 10

private theorem lane_carry_le_one {d : ℕ} (hd : d < 10) : laneCarry d ≤ 1 := by
  unfold laneCarry
  omega

private theorem lane_mask {d : ℕ} (hd : d < 10) :
    (2 * d + (high - 10)) &&& high = high * laneCarry d := by
  interval_cases d <;> decide

private theorem carry_eq_pack (digits : List ℕ) (h : ∀ d ∈ digits, d < 10) :
    carry (ones digits.length) (Nat.ofDigits radix digits) =
      Nat.ofDigits radix (digits.map laneCarry) := by
  have hsmall : ∀ d ∈ digits.map (fun a ↦ 2 * a + (high - 10)), d < radix := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
    have hh := h a ha
    rw [radix_eq, high_eq]
    omega
  have hbias := pack_affine digits 2 (high - 10)
  have hhigh : high < radix := by decide
  have hand := pack_land_mask _ hhigh hsmall
  rw [List.length_map, pack_mask] at hand
  rw [hbias] at hand
  unfold carry
  rw [Nat.shiftLeft_eq, pow_one, mul_comm (Nat.ofDigits radix digits) 2, hand, List.map_map]
  have hm : digits.map ((fun a ↦ a &&& high) ∘ (fun a ↦ 2 * a + (high - 10))) =
      digits.map (fun a ↦ high * laneCarry a) := by
    apply List.map_congr_left
    intro x hx
    exact lane_mask (h x hx)
  rw [hm]
  have hs := pack_scale (digits.map laneCarry) high
  rw [List.map_map] at hs
  change Nat.ofDigits radix (digits.map (fun a ↦ high * laneCarry a)) = _ at hs
  have cancel_shift (x i : ℕ) : (2 ^ i * x) >>> i = x :=
    (Nat.shiftRight_eq_div_pow _ i).trans (Nat.mul_div_cancel_left x (Nat.two_pow_pos i))
  have hs_shift : (high * Nat.ofDigits radix (digits.map laneCarry)) >>> 5 =
      Nat.ofDigits radix (digits.map laneCarry) :=
    high_eq.symm ▸ cancel_shift _ 5
  exact (congrArg (fun x : ℕ ↦ x >>> 5) hs).trans hs_shift

/-- Double decimal digits from least to most significant. -/
private def twiceDigits : List ℕ → ℕ → List ℕ
  | [], c => if c = 0 then [] else [c]
  | d :: ds, c => (2 * d + c) % 10 :: twiceDigits ds (laneCarry d)

private theorem twiceDigits_bounded {digits : List ℕ} {c : ℕ}
    (hd : ∀ d ∈ digits, d < 10) (hc : c ≤ 1) :
    ∀ d ∈ twiceDigits digits c, d < 10 := by
  induction digits generalizing c with
  | nil =>
    unfold twiceDigits
    split
    · simp
    · simpa using hc.trans_lt (by decide : 1 < 10)
  | cons d ds ih =>
    intro x hx
    simp only [twiceDigits, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.mod_lt _ (by decide)
    · exact ih (fun v hv ↦ hd v (by simp [hv])) (lane_carry_le_one (hd d (by simp))) x hx

private theorem lane_double {d c : ℕ} (hc : c ≤ 1) :
    (2 * d + c) % 10 + 10 * laneCarry d = 2 * d + c := by
  have h : (2 * d + c) / 10 = laneCarry d := by
    unfold laneCarry
    omega
  rw [← h]
  exact Nat.mod_add_div _ _

private theorem unpack_twice {digits : List ℕ} {c : ℕ}
    (hd : ∀ d ∈ digits, d < 10) (hc : c ≤ 1) :
    Nat.ofDigits 10 (twiceDigits digits c) = 2 * Nat.ofDigits 10 digits + c := by
  induction digits generalizing c with
  | nil =>
    unfold twiceDigits
    split
    · simp_all [Nat.ofDigits]
    · simp [Nat.ofDigits]
  | cons d ds ih =>
    have hh := hd d (by simp)
    have htail := ih (fun v hv ↦ hd v (by simp [hv])) (lane_carry_le_one hh)
    have hlocal := lane_double (d := d) hc
    simp only [twiceDigits, Nat.ofDigits, Nat.cast_id, htail]
    omega

private theorem twice_length {digits : List ℕ} {c : ℕ}
    (hd : ∀ d ∈ digits, d < 10) (hc : c ≤ 1)
    (hfit : 2 * Nat.ofDigits 10 digits + c < 10 ^ digits.length) :
    (twiceDigits digits c).length = digits.length := by
  induction digits generalizing c with
  | nil =>
    simp only [Nat.ofDigits, List.length_nil, pow_zero, Nat.mul_zero, Nat.zero_add] at hfit
    simp [twiceDigits, show c = 0 by omega]
  | cons d ds ih =>
    have hh := hd d (by simp)
    have hd' : ∀ v ∈ ds, v < 10 := fun v hv ↦ hd v (by simp [hv])
    have hc' := lane_carry_le_one hh
    have hlocal := lane_double (d := d) hc
    have hfit' : 2 * Nat.ofDigits 10 ds + laneCarry d < 10 ^ ds.length := by
      simp only [Nat.ofDigits, Nat.cast_id, List.length_cons, pow_succ] at hfit
      omega
    simp only [twiceDigits, List.length_cons, ih hd' hc' hfit']

private theorem pack_twice {digits : List ℕ} {c : ℕ} (hd : ∀ d ∈ digits, d < 10)
    (hc : c ≤ 1) :
    Nat.ofDigits radix (twiceDigits digits c) +
      10 * Nat.ofDigits radix (digits.map laneCarry) =
      2 * Nat.ofDigits radix digits + c + radix * Nat.ofDigits radix (digits.map laneCarry) := by
  induction digits generalizing c with
  | nil =>
    unfold twiceDigits
    split
    · simp_all [Nat.ofDigits]
    · simp [Nat.ofDigits]
  | cons d ds ih =>
    have hlocal := lane_double (d := d) hc
    have htail := ih (fun v hv ↦ hd v (by simp [hv])) (lane_carry_le_one (hd d (by simp)))
    simp only [twiceDigits, Nat.ofDigits, Nat.cast_id, List.map_cons] at htail ⊢
    rw [radix_eq] at htail ⊢
    norm_num at htail ⊢
    omega

def packedDigits (n : ℕ) : ℕ := Nat.ofDigits radix (Nat.digits 10 n)

theorem step_correct {w n : ℕ} (hfit : 2 * n < 10 ^ w) :
    step (ones w) (packedDigits n) = packedDigits (2 * n) := by
  let digits := Nat.digitsAppend 10 w n
  have hfit0 : n < 10 ^ w := by omega
  have hlen : digits.length = w := Nat.length_digitsAppend (by decide) w hfit0
  have hd : ∀ d ∈ digits, d < 10 :=
    fun d h ↦ Nat.lt_of_mem_digitsAppend (by decide) w d h
  have hunpack : Nat.ofDigits 10 digits = n := by
    simp [digits, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, Nat.ofDigits_digits]
  have hpack : Nat.ofDigits radix digits = packedDigits n := by
    simp [digits, Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, packedDigits]
  have hinputfit : 2 * Nat.ofDigits 10 digits + 0 < 10 ^ digits.length := by
    simpa [hlen, hunpack] using hfit
  have htwicelen := twice_length hd (by decide : 0 ≤ 1) hinputfit
  have htwicebounded := twiceDigits_bounded hd (by decide : 0 ≤ 1)
  have htwiceunpack : Nat.ofDigits 10 (twiceDigits digits 0) = 2 * n := by
    simpa [hunpack] using unpack_twice hd (by decide : 0 ≤ 1)
  have htwice : Nat.digitsAppend 10 w (2 * n) = twiceDigits digits 0 := by
    have hset := (Nat.setInvOn_digitsAppend_ofDigits (b := 10) (by decide) w).1
      (show twiceDigits digits 0 ∈ {L : List ℕ | L.length = w ∧ ∀ d ∈ L, d < 10} by
        exact ⟨htwicelen.trans hlen, htwicebounded⟩)
    rwa [htwiceunpack] at hset
  have htwicepack : Nat.ofDigits radix (twiceDigits digits 0) = packedDigits (2 * n) := by
    rw [← htwice]
    simp [Nat.digitsAppend, Nat.ofDigits_append_replicate_zero, packedDigits]
  have hcarry := carry_eq_pack digits hd
  rw [hlen, hpack] at hcarry
  simp only [step, hcarry, Nat.shiftLeft_eq, pow_one, ← radix_eq]
  have hm := pack_twice hd (by decide : 0 ≤ 1)
  rw [htwicepack, hpack, add_zero] at hm
  simp only [mul_comm (packedDigits n) 2, mul_comm _ radix]
  omega

private theorem ofDigits_one (digits : List ℕ) :
    Nat.ofDigits 1 digits = digits.sum := by
  induction digits with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih => simp [Nat.ofDigits, ih]

theorem sum_correct {n : ℕ} (h : (Nat.digits 10 n).sum < radix - 1) :
    sum (packedDigits n) = (Nat.digits 10 n).sum := by
  unfold sum packedDigits
  rw [Nat.ofDigits_mod, show radix % (radix - 1) = 1 by decide, ofDigits_one,
    Nat.mod_eq_of_lt h]

end GraysonFinite.Packed
