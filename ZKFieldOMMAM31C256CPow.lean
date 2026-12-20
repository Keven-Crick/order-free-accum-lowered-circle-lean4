/-
ZKFieldOMMAM31C256CPow — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMA

namespace ZKFieldOMMAM31C256

open ZKFieldOMMA

theorem cm_mul_emod_inner (a s p : Int) : (a * (s % p)) % p = (a * s) % p := by
  rw [Int.mul_emod a (s % p) p, Int.emod_emod, ← Int.mul_emod a s p]

theorem cm_emod_mul_left (a b p : Int) : (a % p * b) % p = (a * b) % p := by
  rw [Int.mul_emod (a % p) b p, Int.emod_emod, ← Int.mul_emod a b p]

theorem cm_sub_congr {A A' B B' p : Int} (hA : A % p = A' % p) (hB : B % p = B' % p) :
    (A - B) % p = (A' - B') % p := by
  rw [Int.sub_emod, hA, hB, ← Int.sub_emod]

theorem cm_add_congr {A A' B B' p : Int} (hA : A % p = A' % p) (hB : B % p = B' % p) :
    (A + B) % p = (A' + B') % p := by
  rw [Int.add_emod, hA, hB, ← Int.add_emod]

/-- Real part of (a(bc)) = real part of ((ab)c), as an identity of integer polynomials. -/
theorem poly_re (a1 a2 b1 b2 c1 c2 : Int) :
    a1 * (b1 * c1 - b2 * c2) - a2 * (b1 * c2 + b2 * c1) =
      (a1 * b1 - a2 * b2) * c1 - (a1 * b2 + a2 * b1) * c2 := by
  first
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] <;> omega)
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
       simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
       omega)

/-- Imaginary part of (a(bc)) = imaginary part of ((ab)c). -/
theorem poly_im (a1 a2 b1 b2 c1 c2 : Int) :
    a1 * (b1 * c2 + b2 * c1) + a2 * (b1 * c1 - b2 * c2) =
      (a1 * b1 - a2 * b2) * c2 + (a1 * b2 + a2 * b1) * c1 := by
  first
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc, Int.mul_comm,
        Int.mul_left_comm] <;> omega)
    | (simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul]
       simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
       omega)

theorem cMul_comm (a b : Int × Int) : cMulM31 a b = cMulM31 b a := by
  first
    | (unfold cMulM31
       rw [Int.mul_comm a.1 b.1, Int.mul_comm a.2 b.2, Int.mul_comm a.1 b.2, Int.mul_comm a.2 b.1,
         Int.add_comm (b.2 * a.1)])
    | (simp only [cMulM31, Int.mul_comm, Int.add_comm])

theorem cMul_assoc (a b c : Int × Int) : cMulM31 a (cMulM31 b c) = cMulM31 (cMulM31 a b) c := by
  simp only [cMulM31, Prod.mk.injEq]
  constructor
  · rw [cm_sub_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _),
      cm_sub_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), poly_re]
  · rw [cm_add_congr (cm_mul_emod_inner _ _ _) (cm_mul_emod_inner _ _ _),
      cm_add_congr (cm_emod_mul_left _ _ _) (cm_emod_mul_left _ _ _), poly_im]

theorem cMul_one_right (x : Int × Int) : cMulM31 x (1, 0) = (x.1 % pM31Int, x.2 % pM31Int) := by
  simp only [cMulM31, Int.mul_one, Int.mul_zero, Int.sub_zero, Int.zero_add]

theorem cPow_zero (z : Int × Int) : cPowM31 z 0 = (1, 0) := rfl

theorem cPow_succ (z : Int × Int) (n : Nat) : cPowM31 z (n + 1) = cMulM31 z (cPowM31 z n) := rfl

/-- Every power is already reduced modulo p componentwise. -/
theorem cPow_red (z : Int × Int) (m : Nat) :
    ((cPowM31 z m).1 % pM31Int, (cPowM31 z m).2 % pM31Int) = cPowM31 z m := by
  cases m with
  | zero =>
    show ((1 : Int) % pM31Int, (0 : Int) % pM31Int) = ((1 : Int), (0 : Int))
    decide +kernel
  | succ n => simp only [cPowM31, cMulM31, Int.emod_emod]

/-- Power law, by induction on n, from associativity and commutativity. -/
theorem cPow_add (z : Int × Int) (m n : Nat) : cPowM31 z (m + n) = cMulM31 (cPowM31 z m) (cPowM31 z n) := by
  induction n with
  | zero => rw [Nat.add_zero, cPow_zero, cMul_one_right, cPow_red]
  | succ n ih =>
    rw [← Nat.add_assoc, cPow_succ z (m + n), ih, cPow_succ z n, cMul_assoc z, cMul_comm z (cPowM31 z m),
      ← cMul_assoc]

/-- Non-vacuity instance at the base's order-16 root. -/
theorem cPow_add_zeta16 : cPowM31 zetaM31 (5 + 11) = cMulM31 (cPowM31 zetaM31 5) (cPowM31 zetaM31 11) :=
  cPow_add zetaM31 5 11

end ZKFieldOMMAM31C256
