import ListedZeros
import Reduction
import ZeroBound

namespace GraysonFinite

private def bandCheck (i : ℕ) : Bool :=
  zeroRun 128 4096 (powTwoMod (10 ^ 128) (426 + 4096 * i))

/- Each certificate is a separate kernel reduction to keep the reduction cache bounded. -/

private theorem zeroBand_0 : bandCheck 0 = true := by decide +kernel
private theorem zeroBand_1 : bandCheck 1 = true := by decide +kernel
private theorem zeroBand_2 : bandCheck 2 = true := by decide +kernel
private theorem zeroBand_3 : bandCheck 3 = true := by decide +kernel
private theorem zeroBand_4 : bandCheck 4 = true := by decide +kernel
private theorem zeroBand_5 : bandCheck 5 = true := by decide +kernel
private theorem zeroBand_6 : bandCheck 6 = true := by decide +kernel
private theorem zeroBand_7 : bandCheck 7 = true := by decide +kernel
private theorem zeroBand_8 : bandCheck 8 = true := by decide +kernel
private theorem zeroBand_9 : bandCheck 9 = true := by decide +kernel
private theorem zeroBand_10 : bandCheck 10 = true := by decide +kernel
private theorem zeroBand_11 : bandCheck 11 = true := by decide +kernel
private theorem zeroBand_12 : bandCheck 12 = true := by decide +kernel
private theorem zeroBand_13 : bandCheck 13 = true := by decide +kernel
private theorem zeroBand_14 : bandCheck 14 = true := by decide +kernel
private theorem zeroBand_15 : bandCheck 15 = true := by decide +kernel
private theorem zeroBand_16 : bandCheck 16 = true := by decide +kernel
private theorem zeroBand_17 : bandCheck 17 = true := by decide +kernel
private theorem zeroBand_18 : bandCheck 18 = true := by decide +kernel
private theorem zeroBand_19 : bandCheck 19 = true := by decide +kernel
private theorem zeroBand_20 : bandCheck 20 = true := by decide +kernel
private theorem zeroBand_21 : bandCheck 21 = true := by decide +kernel
private theorem zeroBand_22 : bandCheck 22 = true := by decide +kernel
private theorem zeroBand_23 : bandCheck 23 = true := by decide +kernel
private theorem zeroBand_24 : bandCheck 24 = true := by decide +kernel
private theorem zeroBand_25 : bandCheck 25 = true := by decide +kernel
private theorem zeroBand_26 : bandCheck 26 = true := by decide +kernel
private theorem zeroBand_27 : bandCheck 27 = true := by decide +kernel
private theorem zeroBand_28 : bandCheck 28 = true := by decide +kernel
private theorem zeroBand_29 : bandCheck 29 = true := by decide +kernel
private theorem zeroBand_30 : bandCheck 30 = true := by decide +kernel
private theorem zeroBand_31 : bandCheck 31 = true := by decide +kernel
private theorem zeroBand_32 : bandCheck 32 = true := by decide +kernel
private theorem zeroBand_33 : bandCheck 33 = true := by decide +kernel
private theorem zeroBand_34 : bandCheck 34 = true := by decide +kernel
private theorem zeroBand_35 : bandCheck 35 = true := by decide +kernel
private theorem zeroBand_36 : bandCheck 36 = true := by decide +kernel
private theorem zeroBand_37 : bandCheck 37 = true := by decide +kernel
private theorem zeroBand_38 : bandCheck 38 = true := by decide +kernel
private theorem zeroBand_39 : bandCheck 39 = true := by decide +kernel
private theorem zeroBand_40 : bandCheck 40 = true := by decide +kernel
private theorem zeroBand_41 : bandCheck 41 = true := by decide +kernel
private theorem zeroBand_42 : bandCheck 42 = true := by decide +kernel
private theorem zeroBand_43 : bandCheck 43 = true := by decide +kernel
private theorem zeroBand_44 : bandCheck 44 = true := by decide +kernel
private theorem zeroBand_45 : bandCheck 45 = true := by decide +kernel
private theorem zeroBand_46 : bandCheck 46 = true := by decide +kernel
private theorem zeroBand_47 : bandCheck 47 = true := by decide +kernel
private theorem zeroBand_48 : bandCheck 48 = true := by decide +kernel
private theorem zeroBand_49 : bandCheck 49 = true := by decide +kernel
private theorem zeroBand_50 : bandCheck 50 = true := by decide +kernel
private theorem zeroBand_51 : bandCheck 51 = true := by decide +kernel
private theorem zeroBand_52 : bandCheck 52 = true := by decide +kernel
private theorem zeroBand_53 : bandCheck 53 = true := by decide +kernel
private theorem zeroBand_54 : bandCheck 54 = true := by decide +kernel
private theorem zeroBand_55 : bandCheck 55 = true := by decide +kernel
private theorem zeroBand_56 : bandCheck 56 = true := by decide +kernel
private theorem zeroBand_57 : bandCheck 57 = true := by decide +kernel
private theorem zeroBand_58 : bandCheck 58 = true := by decide +kernel
private theorem zeroBand_59 : bandCheck 59 = true := by decide +kernel
private theorem zeroBand_60 : bandCheck 60 = true := by decide +kernel
private theorem zeroBand_61 : bandCheck 61 = true := by decide +kernel
private theorem zeroBand_62 : bandCheck 62 = true := by decide +kernel
private theorem zeroBand_63 : bandCheck 63 = true := by decide +kernel
private theorem zeroBand_64 : bandCheck 64 = true := by decide +kernel
private theorem zeroBand_65 : bandCheck 65 = true := by decide +kernel
private theorem zeroBand_66 : bandCheck 66 = true := by decide +kernel
private theorem zeroBand_67 : bandCheck 67 = true := by decide +kernel
private theorem zeroBand_68 : bandCheck 68 = true := by decide +kernel
private theorem zeroBand_69 : bandCheck 69 = true := by decide +kernel
private theorem zeroBand_70 : bandCheck 70 = true := by decide +kernel
private theorem zeroBand_71 : bandCheck 71 = true := by decide +kernel
private theorem zeroBand_72 : bandCheck 72 = true := by decide +kernel
private theorem zeroBand_73 : bandCheck 73 = true := by decide +kernel
private theorem zeroBand_74 : bandCheck 74 = true := by decide +kernel
private theorem zeroBand_75 : bandCheck 75 = true := by decide +kernel
private theorem zeroBand_76 : bandCheck 76 = true := by decide +kernel
private theorem zeroBand_77 : bandCheck 77 = true := by decide +kernel
private theorem zeroBand_78 : bandCheck 78 = true := by decide +kernel
private theorem zeroBand_79 : bandCheck 79 = true := by decide +kernel
private theorem zeroBand_80 : bandCheck 80 = true := by decide +kernel
private theorem zeroBand_81 : bandCheck 81 = true := by decide +kernel
private theorem zeroBand_82 : bandCheck 82 = true := by decide +kernel
private theorem zeroBand_83 : bandCheck 83 = true := by decide +kernel
private theorem zeroBand_84 : bandCheck 84 = true := by decide +kernel
private theorem zeroBand_85 : bandCheck 85 = true := by decide +kernel
private theorem zeroBand_86 : bandCheck 86 = true := by decide +kernel
private theorem zeroBand_87 : bandCheck 87 = true := by decide +kernel
private theorem zeroBand_88 : bandCheck 88 = true := by decide +kernel
private theorem zeroBand_89 : bandCheck 89 = true := by decide +kernel
private theorem zeroBand_90 : bandCheck 90 = true := by decide +kernel
private theorem zeroBand_91 : bandCheck 91 = true := by decide +kernel
private theorem zeroBand_92 : bandCheck 92 = true := by decide +kernel
private theorem zeroBand_93 : bandCheck 93 = true := by decide +kernel
private theorem zeroBand_94 : bandCheck 94 = true := by decide +kernel

private theorem allBands (i : ℕ) (hi : i < 95) : bandCheck i = true := by
  interval_cases i <;>
    simp only [zeroBand_0, zeroBand_1, zeroBand_2, zeroBand_3, zeroBand_4, zeroBand_5, zeroBand_6, zeroBand_7, zeroBand_8, zeroBand_9,
      zeroBand_10, zeroBand_11, zeroBand_12, zeroBand_13, zeroBand_14, zeroBand_15, zeroBand_16, zeroBand_17, zeroBand_18, zeroBand_19,
      zeroBand_20, zeroBand_21, zeroBand_22, zeroBand_23, zeroBand_24, zeroBand_25, zeroBand_26, zeroBand_27, zeroBand_28, zeroBand_29,
      zeroBand_30, zeroBand_31, zeroBand_32, zeroBand_33, zeroBand_34, zeroBand_35, zeroBand_36, zeroBand_37, zeroBand_38, zeroBand_39,
      zeroBand_40, zeroBand_41, zeroBand_42, zeroBand_43, zeroBand_44, zeroBand_45, zeroBand_46, zeroBand_47, zeroBand_48, zeroBand_49,
      zeroBand_50, zeroBand_51, zeroBand_52, zeroBand_53, zeroBand_54, zeroBand_55, zeroBand_56, zeroBand_57, zeroBand_58, zeroBand_59,
      zeroBand_60, zeroBand_61, zeroBand_62, zeroBand_63, zeroBand_64, zeroBand_65, zeroBand_66, zeroBand_67, zeroBand_68, zeroBand_69,
      zeroBand_70, zeroBand_71, zeroBand_72, zeroBand_73, zeroBand_74, zeroBand_75, zeroBand_76, zeroBand_77, zeroBand_78, zeroBand_79,
      zeroBand_80, zeroBand_81, zeroBand_82, zeroBand_83, zeroBand_84, zeroBand_85, zeroBand_86, zeroBand_87, zeroBand_88, zeroBand_89,
      zeroBand_90, zeroBand_91, zeroBand_92, zeroBand_93, zeroBand_94]

theorem all_later_prefix_zero {k : ℕ} (hfirst : 87 ≤ k) (hlast : k ≤ 387589) :
    0 ∈ Nat.digits 10 (2 ^ k) := by
  by_cases hsmall : k < 426
  · exact early_zero hfirst hsmall
  let i := (k - 426) / 4096
  let j := (k - 426) % 4096
  have hi : i < 95 := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by omega)
  have hj : j < 4096 := Nat.mod_lt _ (by decide)
  have hkEq : k = 426 + 4096 * i + j := by
    have ha : j + 4096 * i = k - 426 := Nat.mod_add_div _ _
    omega
  have hr : zeroRun 128 4096 (2 ^ (426 + 4096 * i) % 10 ^ 128) = true := by
    simpa only [bandCheck, powTwoMod_eq] using allBands i hi
  have hpow := low_decimal_bound i
  rw [hkEq]
  exact zeroRun_sound (by decide) hpow hr j hj

end GraysonFinite
