/-
ZKFieldOMMAM31CircleVan — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleExt

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-- The lab-defined vanishing polynomial of the size-2^(n+1) standard coset, on x-coordinates. -/
def Zv : Nat → Int → Int
  | 0, x => x % pM31Int
  | t + 1, x => v2M (Zv t x)

/-- Closed spot (kernel) directly after Zv. -/
theorem zv_spot : Zv 0 (-1) = 2147483646 ∧ Zv 1 3 = 17 ∧ Zv 2 3 = 577 := by decide +kernel

/-- Folding t times multiplies the exponent by 2^t. -/
theorem zv_gP : ∀ (t e : Nat), Zv t (gP e).1 = (gP (2 ^ t * e)).1
  | 0, e => by
    show (gP e).1 % pM31Int = (gP (2 ^ 0 * e)).1
    rw [gP_red1, Nat.pow_zero, Nat.one_mul]
  | t + 1, e => by
    show v2M (Zv t (gP e).1) = (gP (2 ^ (t + 1) * e)).1
    rw [zv_gP t e, ← gP_dbl_x, show 2 ^ (t + 1) * e = 2 ^ t * e + 2 ^ t * e by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ t) 2, Nat.mul_assoc, Nat.two_mul]]

/-- Every odd multiple of 2^29 has x-coordinate 0. -/
theorem x_quarter_odd : ∀ k : Nat, (gP (2 ^ 29 + 2 ^ 30 * k)).1 = 0
  | 0 => by rw [Nat.mul_zero, Nat.add_zero]; exact g_quarter_x
  | k + 1 => by
    rw [show 2 ^ 29 + 2 ^ 30 * (k + 1) = (2 ^ 29 + 2 ^ 30 * k) + 2 ^ 30 by rw [Nat.mul_add, Nat.mul_one]; omega, gP_neg]
    show (-(gP (2 ^ 29 + 2 ^ 30 * k)).1) % pM31Int = 0
    rw [x_quarter_odd k] <;> decide +kernel

/-- **Zv n vanishes on the standard coset Dstd n**, every n <= 29. -/
theorem zv_vanish (n : Nat) (hn : n ≤ 29) (k : Fin (2 ^ (n + 1))) : Zv n (Dstd n k).1 = 0 := by
  show Zv n (gP (dExp n k.val)).1 = 0
  rw [zv_gP, show 2 ^ n * dExp n k.val = 2 ^ 29 + 2 ^ 30 * k.val by
    unfold dExp
    rw [← Nat.mul_assoc, pw n (29 - n) 29 (by omega), show (2 : Nat) ^ 29 = 536870912 from rfl,
      show (2 : Nat) ^ 30 = 1073741824 from rfl]
    omega]
  exact x_quarter_odd k.val

/-- **Zv n is nonzero mod p at every point of the disjoint coset Dstd (n+b)**, every b >= 1, n + b <= 29. -/
theorem zv_nonzero (n b : Nat) (hb : 1 ≤ b) (hnb : n + b ≤ 29) (k : Fin (2 ^ (n + b + 1))) :
    (Zv n (Dstd (n + b) k).1) % pM31Int ≠ 0 := by
  show (Zv n (gP (dExp (n + b) k.val)).1) % pM31Int ≠ 0
  rw [zv_gP, show 2 ^ n * dExp (n + b) k.val = 2 ^ (29 - b) * (2 * k.val + 1) by
    unfold dExp
    rw [← Nat.mul_assoc, pw n (29 - (n + b)) (29 - b) (by omega)]]
  exact x_nz (29 - b) k.val (by omega)

/-- **Invertibility**: the gated fInv inverts Zv n at every point of Dstd (n+b), every b >= 1, n + b <= 29. -/
theorem zv_inv (n b : Nat) (hb : 1 ≤ b) (hnb : n + b ≤ 29) (k : Fin (2 ^ (n + b + 1))) :
    (Zv n (Dstd (n + b) k).1 * fInv (Zv n (Dstd (n + b) k).1)) % pM31Int = 1 :=
  fm_fInv_spec _ (zv_nonzero n b hb hnb k)

/-! ### Closed spots via the gated squaring form of Dstd (Dstd_form) -/

/-- Zv 1 at the point Dstd 1 3 (squaring form: counts 28 / 29) is 0: the b = 0 case of zv_nonzero is false. -/
theorem van_spot : Zv 1 (cMulM31 (sqAux 28 gM31) (cPowM31 (sqAux 29 gM31) 3)).1 = 0 ∧
    Zv 1 (cMulM31 (sqAux 27 gM31) (cPowM31 (sqAux 28 gM31) 5)).1 % pM31Int ≠ 0 := by decide +kernel

end ZKFieldOMMAM31Circle
