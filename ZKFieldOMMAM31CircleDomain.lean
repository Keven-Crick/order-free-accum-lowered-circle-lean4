/-
ZKFieldOMMAM31CircleDomain — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGroup

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Twiddle facts from Fermat (P1) -/

theorem twid_one (c : Int) (hc : c % pM31Int ≠ 0) : (2 * c * fInv (2 * c)) % pM31Int = 1 := by
  have h2 : (2 * c) % pM31Int ≠ 0 := by
    intro h
    rcases fm_euclidI 2 c h with h' | h'
    · exact absurd h' (by decide +kernel)
    · exact hc h'
  exact fm_fInv_spec (2 * c) h2

theorem fpAux_red : ∀ (fuel : Nat) (b : Int) (e : Nat) (acc : Int), acc % pM31Int = acc →
    fpAux fuel b e acc % pM31Int = fpAux fuel b e acc
  | 0, _, _, _, h => h
  | fuel + 1, b, e, acc, h => by
    show (if e = 0 then acc else fpAux fuel ((b * b) % pM31Int) (e / 2)
        (if e % 2 = 1 then (acc * b) % pM31Int else acc)) % pM31Int =
      (if e = 0 then acc else fpAux fuel ((b * b) % pM31Int) (e / 2)
        (if e % 2 = 1 then (acc * b) % pM31Int else acc))
    by_cases h0 : e = 0
    · rw [ite_eq_left h0]; exact h
    · rw [ite_eq_right h0]
      apply fpAux_red
      by_cases h1 : e % 2 = 1
      · rw [ite_eq_left h1, Int.emod_emod]
      · rw [ite_eq_right h1]; exact h

theorem fInv_red (a : Int) : fInv a % pM31Int = fInv a :=
  fpAux_red 32 (a % pM31Int) (2147483647 - 2) 1 (by decide +kernel)

theorem fm_ac3 (c w : Int) : c * (2 * w) = 2 * c * w := by ac_rfl

theorem twid_rel (c : Int) (hc : c % pM31Int ≠ 0) : (2 * fInv (2 * c)) % pM31Int = fInv c := by
  have h1 : (c * (2 * fInv (2 * c))) % pM31Int = 1 := by rw [fm_ac3]; exact twid_one c hc
  have h2 : (c * fInv c) % pM31Int = 1 := fm_fInv_spec c hc
  have h3 : (c * (2 * fInv (2 * c) - fInv c)) % pM31Int = 0 := by
    rw [Int.mul_sub, Int.sub_emod, h1, h2] <;> decide +kernel
  rcases fm_euclidI _ _ h3 with h4 | h4
  · exact absurd h4 hc
  · have hr := fInv_red c
    have hP : pM31Int = 2147483647 := rfl
    rw [hP] at h4 hr ⊢
    omega

/-! ### Points with a zero coordinate -/

theorem gP_modr (e : Nat) : gP (e % 2147483648) = gP e := by
  have h := gP_perq (e % 2147483648) (e / 2147483648)
  rw [show (2 : Nat) ^ 31 = 2147483648 from rfl, Nat.div_add_mod] at h
  exact h.symm

theorem y_zero (e : Nat) (h : (gP e).2 = 0) : e % 1073741824 = 0 := by
  have h30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  have hon := gP_onC e
  unfold onC at hon
  rw [h, Int.mul_zero, Int.add_zero] at hon
  have hm := gP_modr e
  have hlt : e % 2147483648 < 2147483648 := by omega
  rcases fm_sq_one _ hon with h1 | h1
  · have hx : (gP e).1 = 1 := by rw [← gP_red1 e]; exact h1
    have hz : gP (e % 2147483648) = gP 0 := by
      rw [hm, show gP e = ((gP e).1, (gP e).2) from rfl, hx, h] <;> rfl
    have := gP_inj (e % 2147483648) 0 hlt (by decide +kernel) hz
    omega
  · have hx : (gP e).1 = pM31Int - 1 := by rw [← gP_red1 e]; exact h1
    have hz : gP (e % 2147483648) = gP (2 ^ 30) := by
      rw [hm, g_half, show gP e = ((gP e).1, (gP e).2) from rfl, hx, h] <;> rfl
    have := gP_inj (e % 2147483648) (2 ^ 30) hlt (by decide +kernel) hz
    omega

theorem x0_cases (e : Nat) (h : (gP e).1 = 0) : gP e = (0, 1) ∨ gP e = (0, pM31Int - 1) := by
  have hon := gP_onC e
  unfold onC at hon
  rw [h, Int.mul_zero, Int.zero_add] at hon
  rcases fm_sq_one _ hon with h1 | h1
  · left; rw [show gP e = ((gP e).1, (gP e).2) from rfl, h, ← gP_red2 e, h1]
  · right; rw [show gP e = ((gP e).1, (gP e).2) from rfl, h, ← gP_red2 e, h1]

theorem x_zero (e : Nat) (h : (gP e).1 = 0) : e % 1073741824 = 536870912 := by
  have h29 : (2 : Nat) ^ 29 = 536870912 := rfl
  have h30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  have key : gP e = gP (2 ^ 29) ∨ gP e = gP (2 ^ 29 + 2 ^ 30) := by
    rcases x0_cases e h with he | he <;> rcases x0_cases (2 ^ 29) g_quarter_x with hw | hw
    · left; rw [he, hw]
    · right; rw [gP_neg, hw, he] <;> decide +kernel
    · right; rw [gP_neg, hw, he] <;> decide +kernel
    · left; rw [he, hw]
  have hlt : e % 2147483648 < 2147483648 := by omega
  rcases key with k | k
  · have := gP_inj (e % 2147483648) (2 ^ 29) hlt (by decide +kernel) (by rw [gP_modr]; exact k)
    omega
  · have := gP_inj (e % 2147483648) (2 ^ 29 + 2 ^ 30) hlt (by decide +kernel) (by rw [gP_modr]; exact k)
    omega

/-! ### The domain exponents 2^a (2i + 1) -/

theorem fm_ac5 (A C q : Nat) : A * C * 2 * q = A * (2 * (C * q)) := by ac_rfl

theorem pow_odd_ne (a c i q : Nat) (h : 2 ^ a * (2 * i + 1) = 2 ^ (a + c + 1) * q) : False := by
  have h2 : 2 ^ a * (2 * i + 1) = 2 ^ a * (2 * (2 ^ c * q)) := by
    rw [h, Nat.pow_succ, Nat.pow_add]; exact fm_ac5 _ _ _
  have h3 := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h2
  omega

theorem odd_not_div (a i : Nat) (ha : a ≤ 29) (h : (2 ^ a * (2 * i + 1)) % 1073741824 = 0) : False := by
  have h1 : 2 ^ a * (2 * i + 1) = 1073741824 * (2 ^ a * (2 * i + 1) / 1073741824) := by omega
  rw [show (1073741824 : Nat) = 2 ^ (a + (29 - a) + 1) by rw [show a + (29 - a) + 1 = 30 by omega] <;> rfl] at h1
  exact pow_odd_ne a (29 - a) i _ h1

theorem odd_not_quarter (a i : Nat) (ha : a ≤ 28) (h : (2 ^ a * (2 * i + 1)) % 1073741824 = 536870912) : False := by
  have h1 : 2 ^ a * (2 * i + 1) = 536870912 * (2 * (2 ^ a * (2 * i + 1) / 1073741824) + 1) := by omega
  rw [show (536870912 : Nat) = 2 ^ (a + (28 - a) + 1) by rw [show a + (28 - a) + 1 = 29 by omega] <;> rfl] at h1
  exact pow_odd_ne a (28 - a) i _ h1

theorem y_nz (a i : Nat) (ha : a ≤ 29) : (gP (2 ^ a * (2 * i + 1))).2 % pM31Int ≠ 0 := by
  rw [gP_red2]; intro h; exact odd_not_div a i ha (y_zero _ h)

theorem x_nz (a i : Nat) (ha : a ≤ 28) : (gP (2 ^ a * (2 * i + 1))).1 % pM31Int ≠ 0 := by
  rw [gP_red1]; intro h; exact odd_not_quarter a i ha (x_zero _ h)

theorem rev_exp (a m i : Nat) (hi : i < 2 ^ m) :
    2 ^ a * (2 * (2 ^ (m + 1) - 1 - i) + 1) + 2 ^ a * (2 * i + 1) = 2 ^ a * 2 ^ (m + 2) := by
  rw [← Nat.mul_add]
  congr 1
  have h1 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
  have h2 : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := Nat.pow_succ 2 (m + 1)
  omega

theorem pw (a b c : Nat) (h : a + b = c) : 2 ^ a * 2 ^ b = 2 ^ c := by rw [← Nat.pow_add, h]

/-! ### The x-level family and its fold -/

def xsStd (a m : Nat) : Fin (2 ^ m) → Int := fun i => (gP (2 ^ a * (2 * i.val + 1))).1

theorem fold_std (a m : Nat) : foldX m (xsStd a (m + 1)) = xsStd (a + 1) m := funext fun i => by
  show v2M (gP (2 ^ a * (2 * i.val + 1))).1 = (gP (2 ^ (a + 1) * (2 * i.val + 1))).1
  rw [show 2 ^ (a + 1) * (2 * i.val + 1) = 2 ^ a * (2 * i.val + 1) + 2 ^ a * (2 * i.val + 1) by
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc, Nat.two_mul], gP_dbl_x]

theorem x_pair (a m : Nat) (h : a + (m + 1) = 29) (i : Fin (2 ^ m)) :
    xsStd a (m + 1) (rev2 m i) = (-xsStd a (m + 1) (lo2 m i)) % pM31Int := by
  have hi := i.isLt
  have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have h30 : (2 : Nat) ^ 30 = 1073741824 := rfl
  have hs : 2 ^ a * (2 * (2 ^ (m + 1) - 1 - i.val) + 1) + 2 ^ a * (2 * i.val + 1) = 2 ^ 30 := by
    rw [rev_exp a m i.val hi, pw a (m + 2) 30 (by omega)]
  have h1 : gP (2 ^ a * (2 * (2 ^ (m + 1) - 1 - i.val) + 1)) = cNeg (cConj (gP (2 ^ a * (2 * i.val + 1)))) := by
    rw [← gP_per (2 ^ a * (2 * (2 ^ (m + 1) - 1 - i.val) + 1)),
      show 2 ^ a * (2 * (2 ^ (m + 1) - 1 - i.val) + 1) + 2 ^ 31 = (2 ^ 31 - 2 ^ a * (2 * i.val + 1)) + 2 ^ 30 by omega,
      gP_neg, gP_conj (2 ^ a * (2 * i.val + 1)) (by omega)]
  exact congrArg Prod.fst h1

theorem goodX_std : ∀ m a : Nat, a + m = 29 → goodX m (xsStd a m)
  | 0, _, _ => True.intro
  | m + 1, a, h => by
    have h3 : goodX m (foldX m (xsStd a (m + 1))) := by
      rw [fold_std]; exact goodX_std m (a + 1) (by omega)
    unfold goodX
    exact ⟨fun i => x_pair a m h i, fun i => twid_one _ (x_nz a i.val (by omega)), h3⟩

theorem goodXU_std : ∀ m a : Nat, a + m = 29 → goodXU m (xsStd a m)
  | 0, _, _ => True.intro
  | m + 1, a, h => by
    have h3 : goodXU m (foldX m (xsStd a (m + 1))) := by
      rw [fold_std]; exact goodXU_std m (a + 1) (by omega)
    unfold goodXU
    exact ⟨fun i => twid_rel _ (x_nz a i.val (by omega)), h3⟩

/-! ### The standard-position twin coset for every n <= 29 -/

/-- The domain exponent: Dstd n k = gM31 ^ dExp n k. -/
def dExp (n i : Nat) : Nat := 2 ^ (29 - n) * (2 * i + 1)

/-- Closed spot (kernel) directly after dExp: N = 256 and N = 16 coset exponents and the twin-coset pairing sum 2^31. -/
theorem dexp_spot : dExp 7 0 = 4194304 ∧ dExp 7 5 = 46137344 ∧ dExp 7 255 + dExp 7 0 = 2147483648 ∧
    dExp 3 0 = 67108864 ∧ dExp 3 15 + dExp 3 0 = 2147483648 := by decide +kernel

def Dstd (n : Nat) (k : Fin (2 ^ (n + 1))) : Int × Int := gP (dExp n k.val)

theorem xsC_std (n : Nat) : xsC n (Dstd n) = xsStd (29 - n) n := funext fun _ => rfl

theorem c_pair (n : Nat) (hn : n ≤ 29) (i : Fin (2 ^ n)) :
    Dstd n (rev2 n i) = ((Dstd n (lo2 n i)).1, (-(Dstd n (lo2 n i)).2) % pM31Int) := by
  have hi := i.isLt
  have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have hs : 2 ^ (29 - n) * (2 * (2 ^ (n + 1) - 1 - i.val) + 1) + 2 ^ (29 - n) * (2 * i.val + 1) = 2 ^ 31 := by
    rw [rev_exp (29 - n) n i.val hi, pw (29 - n) (n + 2) 31 (by omega)]
  have h1 : gP (2 ^ (29 - n) * (2 * (2 ^ (n + 1) - 1 - i.val) + 1)) =
      cConj (gP (2 ^ (29 - n) * (2 * i.val + 1))) := by
    rw [show 2 ^ (29 - n) * (2 * (2 ^ (n + 1) - 1 - i.val) + 1) = 2 ^ 31 - 2 ^ (29 - n) * (2 * i.val + 1) by omega]
    exact gP_conj _ (by omega)
  exact h1

/-- **The domain hypotheses hold on the standard twin coset, for every size 2^(n+1), n <= 29.** -/
theorem goodC_std (n : Nat) (hn : n ≤ 29) : goodC n (Dstd n) := by
  have h3 : goodX n (xsC n (Dstd n)) := by rw [xsC_std]; exact goodX_std n (29 - n) (by omega)
  unfold goodC
  exact ⟨fun i => c_pair n hn i, fun i => twid_one _ (y_nz (29 - n) i.val (by omega)), h3⟩

/-- **The twiddle relation holds on the standard twin coset, for every n <= 29.** -/
theorem goodCU_std (n : Nat) (hn : n ≤ 29) : goodCU n (Dstd n) := by
  have h3 : goodXU n (xsC n (Dstd n)) := by rw [xsC_std]; exact goodXU_std n (29 - n) (by omega)
  unfold goodCU
  exact ⟨fun i => twid_rel _ (y_nz (29 - n) i.val (by omega)), h3⟩

/-! ### Corollaries for every n <= 29 (no hypotheses beyond canonical inputs) -/

theorem fftStd_inv (n : Nat) (hn : n ≤ 29) (c : Fin (2 ^ (n + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int)
    (j : Fin (2 ^ (n + 1))) : cFFT n (Dstd n) (fun k => evalC n c (Dstd n k)) j = c j :=
  (cFFT_inv n (Dstd n) (goodC_std n hn) c j).trans (Int.emod_eq_of_lt (hc j).1 (hc j).2)

theorem fftStd_left (n : Nat) (hn : n ≤ 29) (f : Fin (2 ^ (n + 1)) → Int) (hf : ∀ k, 0 ≤ f k ∧ f k < pM31Int)
    (k : Fin (2 ^ (n + 1))) : evalC n (cFFT n (Dstd n) f) (Dstd n k) = f k :=
  (cFFT_left n (Dstd n) (goodC_std n hn) f k).trans (Int.emod_eq_of_lt (hf k).1 (hf k).2)

theorem fftUStd_eq (n : Nat) (hn : n ≤ 29) (f : Fin (2 ^ (n + 1)) → Int) (j : Fin (2 ^ (n + 1))) :
    cFFTU n (Dstd n) f j = ((2 : Int) ^ (n + 1) * cFFT n (Dstd n) f j) % pM31Int :=
  cFFTU_eq n (Dstd n) (goodCU_std n hn) f j

/-! ### Closed kernel spot checks (same module) -/

theorem dom_spot_twid3 : (2 * fInv (2 * 3)) % pM31Int = fInv 3 := by decide +kernel

theorem dom_spot_red5 : fInv 5 % pM31Int = fInv 5 := by decide +kernel

end ZKFieldOMMAM31Circle
