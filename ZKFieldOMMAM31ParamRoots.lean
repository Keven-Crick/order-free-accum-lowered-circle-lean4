/-
ZKFieldOMMAM31ParamRoots — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31C256Pow

namespace ZKFieldOMMAM31Param

open ZKFieldOMMA ZKFieldOMMAM31C256

/-- The J0 circle generator (order 2^31). -/
def gM31 : Int × Int := (429496730, 858993458)

/-- n successive squarings (accumulator form, as the BabyBear fastPowAux). -/
def sqAux : Nat → Int × Int → Int × Int
  | 0, z => z
  | n + 1, z => sqAux n (cMulM31 z z)

def zTop : Int × Int := sqAux 3 gM31

/-- The family root of order 16^m (m <= 7). -/
def rootP (m : Nat) : Int × Int := sqAux (28 - 4 * m) zTop

/-! ### Closed facts (at most 31 squarings) -/

theorem g_red : (gM31.1 % pM31Int, gM31.2 % pM31Int) = gM31 := by
  decide +kernel

theorem zTop_sq28 : sqAux 28 zTop = (1, 0) := by
  decide +kernel

theorem zTop_sq27 : sqAux 27 zTop = (pM31Int - 1, 0) := by
  decide +kernel

/-- The family's 16-point root IS the base package's zetaM31 (connects m = 1 to the gated base results). -/
theorem rootP_one : rootP 1 = zetaM31 := by
  decide +kernel

/-! ### Structure -/

theorem red_cMul (a b : Int × Int) :
    ((cMulM31 a b).1 % pM31Int, (cMulM31 a b).2 % pM31Int) = cMulM31 a b := by
  simp only [cMulM31, Int.emod_emod]

theorem sq_red : ∀ (n : Nat) (z : Int × Int), (z.1 % pM31Int, z.2 % pM31Int) = z →
    ((sqAux n z).1 % pM31Int, (sqAux n z).2 % pM31Int) = sqAux n z := by
  intro n
  induction n with
  | zero => intro z hz; exact hz
  | succ n ih => intro z _; exact ih (cMulM31 z z) (red_cMul z z)

theorem cPow_one_red (x : Int × Int) (hx : (x.1 % pM31Int, x.2 % pM31Int) = x) : cPowM31 x 1 = x := by
  show cMulM31 x (cPowM31 x 0) = x
  rw [cPow_zero, cMul_one_right, hx]

theorem sq_eq_pow2 (z : Int × Int) (hz : (z.1 % pM31Int, z.2 % pM31Int) = z) : cMulM31 z z = cPowM31 z 2 := by
  show cMulM31 z z = cMulM31 z (cMulM31 z (cPowM31 z 0))
  rw [cPow_zero, cMul_one_right, hz]

/-- Squaring n times multiplies exponents by 2^n. -/
theorem sq_pow : ∀ (n : Nat) (z : Int × Int), (z.1 % pM31Int, z.2 % pM31Int) = z →
    ∀ k : Nat, cPowM31 (sqAux n z) k = cPowM31 z (2 ^ n * k) := by
  intro n
  induction n with
  | zero =>
    intro z _ k
    show cPowM31 z k = cPowM31 z (2 ^ 0 * k)
    rw [Nat.pow_zero, Nat.one_mul]
  | succ n ih =>
    intro z hz k
    show cPowM31 (sqAux n (cMulM31 z z)) k = cPowM31 z (2 ^ (n + 1) * k)
    rw [ih (cMulM31 z z) (red_cMul z z) k, sq_eq_pow2 z hz, ← cPow_mul, Nat.pow_succ, Nat.mul_comm (2 ^ n) 2,
      Nat.mul_assoc]

theorem zTop_red : (zTop.1 % pM31Int, zTop.2 % pM31Int) = zTop := sq_red 3 gM31 g_red

theorem rootP_red (m : Nat) : ((rootP m).1 % pM31Int, (rootP m).2 % pM31Int) = rootP m :=
  sq_red (28 - 4 * m) zTop zTop_red

theorem rootP_pow (m k : Nat) : cPowM31 (rootP m) k = cPowM31 zTop (2 ^ (28 - 4 * m) * k) :=
  sq_pow (28 - 4 * m) zTop zTop_red k

theorem zTop_ord : cPowM31 zTop (2 ^ 28) = (1, 0) := by
  have h := sq_pow 28 zTop zTop_red 1
  rw [cPow_one_red _ (sq_red 28 zTop zTop_red), zTop_sq28, Nat.mul_one] at h
  exact h.symm

theorem e16 (m : Nat) : 16 ^ m = 2 ^ (4 * m) := (Nat.pow_mul 2 4 m).symm

/-- rootP m has order dividing 16^m. -/
theorem rootP_ord (m : Nat) (hm : m ≤ 7) : cPowM31 (rootP m) (16 ^ m) = (1, 0) := by
  rw [rootP_pow, e16 m, ← Nat.pow_add, show 28 - 4 * m + 4 * m = 28 by omega, zTop_ord]

/-- The family is a tower: rootP (m + 1) ^ 16 = rootP m. -/
theorem root_step (m : Nat) (hm : m + 1 ≤ 7) : cPowM31 (rootP (m + 1)) 16 = rootP m := by
  rw [rootP_pow, ← cPow_one_red (rootP m) (rootP_red m), rootP_pow]
  congr 1
  have h : 28 - 4 * m = (28 - 4 * (m + 1)) + 4 := by omega
  rw [h, Nat.pow_add, Nat.mul_one]
  all_goals rfl

/-- Exponent reduction modulo 16^m. -/
theorem z_modP (m : Nat) (hm : m ≤ 7) (e : Nat) : cPowM31 (rootP m) e = cPowM31 (rootP m) (e % 16 ^ m) := by
  have hadd : ∀ r : Nat, cPowM31 (rootP m) (16 ^ m + r) = cPowM31 (rootP m) r := fun r => by
    rw [cPow_add, rootP_ord m hm, cMul_one_left, cPow_red]
  have h : ∀ q r : Nat, cPowM31 (rootP m) (16 ^ m * q + r) = cPowM31 (rootP m) r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih =>
      rw [show 16 ^ m * (q + 1) + r = 16 ^ m + (16 ^ m * q + r) by rw [Nat.mul_add, Nat.mul_one]; omega, hadd, ih]
  have h2 := h (e / 16 ^ m) (e % 16 ^ m)
  rw [Nat.div_add_mod] at h2
  exact h2

end ZKFieldOMMAM31Param
