/-
ZKFieldOMMAM31C256Pow — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31C256CPow
import ZKFieldOMMAM31C256Defs

namespace ZKFieldOMMAM31C256

open ZKFieldOMMA

theorem cMul_one_left (x : Int × Int) : cMulM31 (1, 0) x = (x.1 % pM31Int, x.2 % pM31Int) := by
  simp only [cMulM31, Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]

theorem cPow_mul (z : Int × Int) (m n : Nat) : cPowM31 z (m * n) = cPowM31 (cPowM31 z m) n := by
  induction n with
  | zero => rw [Nat.mul_zero, cPow_zero, cPow_zero]
  | succ n ih =>
    rw [show m * (n + 1) = m * n + m by rw [Nat.mul_add, Nat.mul_one], cPow_add z (m * n) m, ih,
      cPow_succ (cPowM31 z m) n]
    exact cMul_comm _ _

/-- Order exactly 256, derived structurally from the two depth-16 closed facts. -/
theorem zeta256_pow256 : cPowM31 zeta256M31 256 = (1, 0) := by
  have h := cPow_mul zeta256M31 16 16
  rw [zeta256_pow16, zetaM31_pow16] at h
  exact h

theorem zeta256_pow128 : cPowM31 zeta256M31 128 = (pM31Int - 1, 0) := by
  have h := cPow_mul zeta256M31 16 8
  rw [zeta256_pow16, zetaM31_pow8] at h
  exact h

theorem z_add256 (e : Nat) : cPowM31 zeta256M31 (256 + e) = cPowM31 zeta256M31 e := by
  rw [cPow_add, zeta256_pow256, cMul_one_left, cPow_red]

theorem z_mod256 (e : Nat) : cPowM31 zeta256M31 e = cPowM31 zeta256M31 (e % 256) := by
  have h : ∀ q r : Nat, cPowM31 zeta256M31 (256 * q + r) = cPowM31 zeta256M31 r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih => rw [show 256 * (q + 1) + r = 256 + (256 * q + r) by omega, z_add256, ih]
  have h2 := h (e / 256) (e % 256)
  rw [Nat.div_add_mod] at h2
  exact h2

theorem zM_add16 (e : Nat) : cPowM31 zetaM31 (16 + e) = cPowM31 zetaM31 e := by
  rw [cPow_add, zetaM31_pow16, cMul_one_left, cPow_red]

theorem zM_mod16 (e : Nat) : cPowM31 zetaM31 e = cPowM31 zetaM31 (e % 16) := by
  have h : ∀ q r : Nat, cPowM31 zetaM31 (16 * q + r) = cPowM31 zetaM31 r := by
    intro q r
    induction q with
    | zero => rw [Nat.mul_zero, Nat.zero_add]
    | succ q ih => rw [show 16 * (q + 1) + r = 16 + (16 * q + r) by omega, zM_add16, ih]
  have h2 := h (e / 16) (e % 16)
  rw [Nat.div_add_mod] at h2
  exact h2

theorem z16 (m : Nat) : cPowM31 zeta256M31 (16 * m) = cPowM31 zetaM31 m := by
  rw [cPow_mul, zeta256_pow16]

/-- Radix-16 split of one geometric term: zeta256^(d(16 n1 + n2)) = zetaM31^(d n1) * zeta256^(d n2). -/
theorem g_split (d n1 n2 : Nat) :
    cPowM31 zeta256M31 ((d * (16 * n1 + n2)) % 256) =
      cMulM31 (cPowM31 zetaM31 ((d * n1) % 16)) (cPowM31 zeta256M31 ((d * n2) % 256)) := by
  rw [← z_mod256 (d * (16 * n1 + n2)), ← zM_mod16 (d * n1), ← z_mod256 (d * n2),
    show d * (16 * n1 + n2) = 16 * (d * n1) + d * n2 by rw [Nat.mul_add, Nat.mul_left_comm],
    cPow_add zeta256M31 (16 * (d * n1)) (d * n2), z16]

theorem hBlem (e n : Nat) : cPowM31 zeta256M31 ((16 * e * n) % 256) = cPowM31 zetaM31 ((e * n) % 16) := by
  rw [← z_mod256 (16 * e * n), ← zM_mod16 (e * n), Nat.mul_assoc, z16]

theorem nat_mulmod16 (d n : Nat) : (d * n) % 16 = (d % 16 * n) % 16 := by
  first
    | rw [Nat.mul_mod d n 16, Nat.mul_mod (d % 16) n 16, Nat.mod_mod]
    | simp [Nat.mul_mod, Nat.mod_mod]

end ZKFieldOMMAM31C256
