/-
ZKFieldOMMAM31CircleGroup — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleFermat

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-- Exponent form of the order-2^31 circle generator. -/
def gP (e : Nat) : Int × Int := cPowM31 gM31 e

def cNeg (z : Int × Int) : Int × Int := ((-z.1) % pM31Int, (-z.2) % pM31Int)

def cConj (z : Int × Int) : Int × Int := (z.1, (-z.2) % pM31Int)

def onC (z : Int × Int) : Prop := (z.1 * z.1 + z.2 * z.2) % pM31Int = 1

/-! ### Basic exponent laws (from the gated cPow lemmas) -/

theorem gP_red (e : Nat) : ((gP e).1 % pM31Int, (gP e).2 % pM31Int) = gP e := cPow_red gM31 e

theorem gP_red1 (e : Nat) : (gP e).1 % pM31Int = (gP e).1 := congrArg Prod.fst (gP_red e)

theorem gP_red2 (e : Nat) : (gP e).2 % pM31Int = (gP e).2 := congrArg Prod.snd (gP_red e)

theorem gP_add (a b : Nat) : gP (a + b) = cMulM31 (gP a) (gP b) := cPow_add gM31 a b

theorem gP_pow (a b : Nat) : cPowM31 (gP a) b = gP (a * b) := (cPow_mul gM31 a b).symm

theorem cPow_one_base : ∀ k : Nat, cPowM31 (1, 0) k = (1, 0)
  | 0 => rfl
  | k + 1 => by rw [cPow_succ, cPow_one_base k] <;> decide +kernel

theorem sq_to_gP (n : Nat) : sqAux n gM31 = gP (2 ^ n) := by
  have h := sq_pow n gM31 g_red 1
  rw [cPow_one_red _ (sq_red n gM31 g_red), Nat.mul_one] at h
  exact h

/-! ### Closed squarings of gM31 (kernel) -/

theorem g_sq31 : sqAux 31 gM31 = (1, 0) := by decide +kernel

theorem g_sq30 : sqAux 30 gM31 = (pM31Int - 1, 0) := by decide +kernel

theorem g_sq29x : (sqAux 29 gM31).1 = 0 := by decide +kernel

theorem g_ord : gP (2 ^ 31) = (1, 0) := by rw [← sq_to_gP]; exact g_sq31

theorem g_half : gP (2 ^ 30) = (pM31Int - 1, 0) := by rw [← sq_to_gP]; exact g_sq30

theorem g_quarter_x : (gP (2 ^ 29)).1 = 0 := by rw [← sq_to_gP]; exact g_sq29x

/-! ### Periodicity and negation -/

theorem gP_per (e : Nat) : gP (e + 2 ^ 31) = gP e := by
  rw [gP_add, g_ord, cMul_one_right, gP_red]

theorem gP_perq (r : Nat) : ∀ q : Nat, gP (2 ^ 31 * q + r) = gP r
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | q + 1 => by
    rw [show 2 ^ 31 * (q + 1) + r = (2 ^ 31 * q + r) + 2 ^ 31 by rw [Nat.mul_add, Nat.mul_one]; omega, gP_per,
      gP_perq r q]

theorem gP_neg (e : Nat) : gP (e + 2 ^ 30) = cNeg (gP e) := by
  rw [gP_add, g_half]
  simp only [cMulM31, cNeg, Int.mul_zero, Int.sub_zero, Int.zero_add, Prod.mk.injEq]
  have hP : pM31Int = 2147483647 := rfl
  rw [hP]
  constructor <;> omega

/-! ### Every power lies on the circle -/

theorem norm_id (a1 a2 b1 b2 : Int) :
    (a1 * b1 - a2 * b2) * (a1 * b1 - a2 * b2) + (a1 * b2 + a2 * b1) * (a1 * b2 + a2 * b1) =
      (a1 * a1 + a2 * a2) * (b1 * b1 + b2 * b2) := by
  first
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] <;> omega)
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
       simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
       omega)

theorem sqmod1 (u : Int) : ((u % pM31Int) * (u % pM31Int)) % pM31Int = (u * u) % pM31Int := by
  rw [cm_emod_mul_left, cm_mul_emod_inner]

theorem sqmod (u v : Int) :
    ((u % pM31Int) * (u % pM31Int) + (v % pM31Int) * (v % pM31Int)) % pM31Int = (u * u + v * v) % pM31Int :=
  cm_add_congr (sqmod1 u) (sqmod1 v)

theorem onC_mul (a b : Int × Int) (ha : onC a) (hb : onC b) : onC (cMulM31 a b) := by
  unfold onC at *
  show (((a.1 * b.1 - a.2 * b.2) % pM31Int) * ((a.1 * b.1 - a.2 * b.2) % pM31Int) +
      ((a.1 * b.2 + a.2 * b.1) % pM31Int) * ((a.1 * b.2 + a.2 * b.1) % pM31Int)) % pM31Int = 1
  rw [sqmod, norm_id, Int.mul_emod, ha, hb] <;> decide +kernel

theorem g_onC : onC gM31 := by unfold onC; decide +kernel

theorem gP_onC : ∀ e : Nat, onC (gP e)
  | 0 => by unfold onC; decide +kernel
  | e + 1 => onC_mul gM31 (gP e) g_onC (gP_onC e)

/-! ### Conjugate = inverse -/

theorem conj_mul (z : Int × Int) (hz : onC z) : cMulM31 z (cConj z) = (1, 0) := by
  unfold onC at hz
  have hP : pM31Int = 2147483647 := rfl
  simp only [cMulM31, cConj, Prod.mk.injEq]
  constructor
  · rw [cm_sub_congr rfl (cm_mul_emod_inner z.2 (-z.2) pM31Int), Int.mul_comm z.2 (-z.2), Int.neg_mul]
    rw [hP] at hz ⊢
    omega
  · rw [cm_add_congr (cm_mul_emod_inner z.1 (-z.2) pM31Int) rfl, Int.mul_comm z.1 (-z.2), Int.neg_mul]
    rw [hP]
    omega

theorem gP_conj (e : Nat) (he : e ≤ 2 ^ 31) : gP (2 ^ 31 - e) = cConj (gP e) := by
  have h1 : cMulM31 (gP e) (gP (2 ^ 31 - e)) = (1, 0) := by
    rw [← gP_add, show e + (2 ^ 31 - e) = 2 ^ 31 by omega, g_ord]
  have h2 := conj_mul (gP e) (gP_onC e)
  have hc : cMulM31 (1, 0) (cConj (gP e)) = cConj (gP e) := by
    rw [cMul_one_left]
    simp only [cConj, Int.emod_emod, gP_red1]
  calc gP (2 ^ 31 - e) = cMulM31 (gP (2 ^ 31 - e)) (1, 0) := by rw [cMul_one_right, gP_red]
    _ = cMulM31 (gP (2 ^ 31 - e)) (cMulM31 (gP e) (cConj (gP e))) := by rw [h2]
    _ = cMulM31 (cMulM31 (gP e) (gP (2 ^ 31 - e))) (cConj (gP e)) := by
        rw [cMul_assoc, cMul_comm (gP (2 ^ 31 - e)) (gP e)]
    _ = cConj (gP e) := by rw [h1, hc]

/-! ### The fold map on x-coordinates -/

theorem gP_dbl_x (e : Nat) : (gP (e + e)).1 = v2M (gP e).1 := by
  rw [gP_add]
  show ((gP e).1 * (gP e).1 - (gP e).2 * (gP e).2) % pM31Int = (2 * (gP e).1 * (gP e).1 - 1) % pM31Int
  have h := gP_onC e
  unfold onC at h
  rw [Int.mul_assoc 2 (gP e).1 (gP e).1]
  have hP : pM31Int = 2147483647 := rfl
  rw [hP] at h ⊢
  omega

/-! ### Order exactly 2^31 and injectivity -/

theorem fm_val : ∀ n d : Nat, d ≤ n → 0 < d → ∃ s u : Nat, d = 2 ^ s * (2 * u + 1) := by
  intro n
  induction n with
  | zero => intro d h0 h1; omega
  | succ n ih =>
    intro d hn hd
    by_cases h2 : d % 2 = 0
    · obtain ⟨s, u, hsu⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨s + 1, u, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ s) 2, Nat.mul_assoc, ← hsu]
      omega
    · exact ⟨0, d / 2, by rw [Nat.pow_zero, Nat.one_mul]; omega⟩

theorem gP_ne_one (d : Nat) (h0 : 0 < d) (h1 : d < 2147483648) : gP d ≠ (1, 0) := by
  intro hd
  obtain ⟨s, u, hsu⟩ := fm_val d d (Nat.le_refl d) h0
  have hle : 2 ^ s ≤ d := by
    have h := hsu
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have hs : s ≤ 30 := by
    by_cases hs : s ≤ 30
    · exact hs
    · exfalso
      have h2 : 2 ^ s = 2147483648 * 2 ^ (s - 31) := by
        rw [show (2147483648 : Nat) = 2 ^ 31 from rfl, ← Nat.pow_add]
        congr 1
        omega
      have h3 := Nat.two_pow_pos (s - 31)
      omega
  have h30 : 2 ^ s * 2 ^ (30 - s) = 2 ^ 30 := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have key : d * 2 ^ (30 - s) = 2 ^ 31 * u + 2 ^ 30 := by
    rw [hsu, Nat.mul_assoc, Nat.mul_comm (2 * u + 1) (2 ^ (30 - s)), ← Nat.mul_assoc, h30,
      show (2 : Nat) ^ 30 = 1073741824 from rfl, show (2 : Nat) ^ 31 = 2147483648 from rfl]
    omega
  have e1 : gP (2 ^ 30) = gP (d * 2 ^ (30 - s)) := by rw [key, gP_perq]
  have e2 : gP (d * 2 ^ (30 - s)) = (1, 0) := by rw [← gP_pow, hd, cPow_one_base]
  have h := g_half
  rw [e1, e2] at h
  exact absurd h (by decide +kernel)

theorem gP_inj_lt (a b : Nat) (hab : a < b) (hb : b < 2147483648) (h : gP a = gP b) : False := by
  have h31 : (2 : Nat) ^ 31 = 2147483648 := rfl
  have h1 : gP b = cMulM31 (gP a) (gP (b - a)) := by
    rw [← gP_add]
    congr 1
    omega
  have h2 : cMulM31 (gP (2 ^ 31 - a)) (gP a) = (1, 0) := by
    rw [← gP_add, show 2 ^ 31 - a + a = 2 ^ 31 by omega, g_ord]
  have hd : gP (b - a) = (1, 0) := by
    calc gP (b - a) = cMulM31 (1, 0) (gP (b - a)) := by rw [cMul_one_left, gP_red]
      _ = cMulM31 (cMulM31 (gP (2 ^ 31 - a)) (gP a)) (gP (b - a)) := by rw [h2]
      _ = cMulM31 (gP (2 ^ 31 - a)) (gP b) := by rw [← cMul_assoc, ← h1]
      _ = cMulM31 (gP (2 ^ 31 - a)) (gP a) := by rw [h]
      _ = (1, 0) := h2
  exact gP_ne_one (b - a) (by omega) (by omega) hd

/-- **Injectivity below 2^31.** -/
theorem gP_inj (a b : Nat) (ha : a < 2147483648) (hb : b < 2147483648) (h : gP a = gP b) : a = b := by
  by_cases h1 : a < b
  · exact (gP_inj_lt a b h1 hb h).elim
  · by_cases h2 : b < a
    · exact (gP_inj_lt b a h2 ha h.symm).elim
    · omega

/-! ### Closed kernel spot checks (same module) -/

theorem gp_spot_sq : sqAux 2 gM31 = gP 4 := by decide +kernel

theorem gp_spot_onC : onC (gP 7) := by unfold onC; decide +kernel

theorem gp_spot_dbl : (gP 6).1 = v2M (gP 3).1 := by decide +kernel

theorem gp_spot_conj : cMulM31 (gP 5) (cConj (gP 5)) = (1, 0) := by decide +kernel

theorem gp_spot_neg : cMulM31 (gP 2) (pM31Int - 1, 0) = cNeg (gP 2) := by decide +kernel

end ZKFieldOMMAM31Circle
