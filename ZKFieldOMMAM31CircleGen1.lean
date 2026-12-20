/-
ZKFieldOMMAM31CircleGen1 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleScale

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Radix-2 index and sum recursion over Fin (2^n) -/

def idx2 (n : Nat) (a : Fin (2 ^ n)) (e : Fin 2) : Fin (2 ^ (n + 1)) :=
  ⟨2 * a.val + e.val, by have := a.isLt; have := e.isLt; rw [Nat.pow_succ]; omega⟩

theorem idx2_zero_val (n : Nat) (a : Fin (2 ^ n)) : (idx2 n a 0).val = 2 * a.val := rfl

theorem idx2_one_val (n : Nat) (a : Fin (2 ^ n)) : (idx2 n a 1).val = 2 * a.val + 1 := rfl

def sum2P : (n : Nat) → (Fin (2 ^ n) → Int) → Int
  | 0, f => f ⟨0, by decide⟩
  | n + 1, f => sum2P n (fun a => f (idx2 n a 0)) + sum2P n (fun a => f (idx2 n a 1))

theorem sum2P_succ (n : Nat) (f : Fin (2 ^ (n + 1)) → Int) :
    sum2P (n + 1) f = sum2P n (fun a => f (idx2 n a 0)) + sum2P n (fun a => f (idx2 n a 1)) := rfl

theorem sum2P_congr : ∀ (n : Nat) (f g : Fin (2 ^ n) → Int), (∀ i, f i = g i) → sum2P n f = sum2P n g := by
  intro n
  induction n with
  | zero => intro f g h; exact h _
  | succ n ih =>
    intro f g h
    rw [sum2P_succ, sum2P_succ, ih _ _ (fun a => h (idx2 n a 0)), ih (fun a => f (idx2 n a 1)) _ (fun a => h (idx2 n a 1))]

theorem sum2P_mod_congr (p : Int) : ∀ (n : Nat) (f g : Fin (2 ^ n) → Int), (∀ i, f i % p = g i % p) →
    (sum2P n f) % p = (sum2P n g) % p := by
  intro n
  induction n with
  | zero => intro f g h; exact h _
  | succ n ih =>
    intro f g h
    rw [sum2P_succ, sum2P_succ, Int.add_emod, ih _ (fun a => g (idx2 n a 0)) (fun a => h (idx2 n a 0)),
      ih (fun a => f (idx2 n a 1)) (fun a => g (idx2 n a 1)) (fun a => h (idx2 n a 1)), ← Int.add_emod]

theorem sum2P_mul_left : ∀ (n : Nat) (c : Int) (f : Fin (2 ^ n) → Int), sum2P n (fun i => c * f i) = c * sum2P n f := by
  intro n
  induction n with
  | zero => intro c f; rfl
  | succ n ih =>
    intro c f
    rw [sum2P_succ, sum2P_succ, ih c (fun a => f (idx2 n a 0)), ih c (fun a => f (idx2 n a 1)), Int.mul_add]

theorem sum2P_add : ∀ (n : Nat) (f g : Fin (2 ^ n) → Int), sum2P n (fun i => f i + g i) = sum2P n f + sum2P n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    rw [sum2P_succ, sum2P_succ, sum2P_succ, ih (fun a => f (idx2 n a 0)) (fun a => g (idx2 n a 0)),
      ih (fun a => f (idx2 n a 1)) (fun a => g (idx2 n a 1))]
    omega

theorem sum2P_sub : ∀ (n : Nat) (f g : Fin (2 ^ n) → Int), sum2P n (fun i => f i - g i) = sum2P n f - sum2P n g := by
  intro n
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    rw [sum2P_succ, sum2P_succ, sum2P_succ, ih (fun a => f (idx2 n a 0)) (fun a => g (idx2 n a 0)),
      ih (fun a => f (idx2 n a 1)) (fun a => g (idx2 n a 1))]
    omega

/-! ### The recursive bases -/

/-- x-layer basis of size 2^m: bxP (m+1) (2a + e) x = x^e · bxP m a (2x^2 - 1) (mod p). -/
def bxP : Nat → Nat → Int → Int
  | 0, _, _ => 1
  | m + 1, j, x => ((if j % 2 = 1 then x else 1) * bxP m (j / 2) (v2M x)) % pM31Int

/-- Circle basis of size 2^(n+1): y as the lowest bit, then the x-basis of size 2^n. -/
def bcP (n j : Nat) (pt : Int × Int) : Int := ((if j % 2 = 1 then pt.2 else 1) * bxP n (j / 2) pt.1) % pM31Int

def evalX (m : Nat) (c : Fin (2 ^ m) → Int) (x : Int) : Int := (sum2P m (fun j => c j * bxP m j.val x)) % pM31Int

def evalC (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int) : Int :=
  (sum2P (n + 1) (fun j => c j * bcP n j.val pt)) % pM31Int

theorem bx_even (m a : Nat) (x : Int) : bxP (m + 1) (2 * a) x = bxP m a (v2M x) % pM31Int := by
  show ((if (2 * a) % 2 = 1 then x else 1) * bxP m (2 * a / 2) (v2M x)) % pM31Int = _
  rw [show (2 * a) % 2 = 0 by omega, show 2 * a / 2 = a by omega, ite_eq_right (by decide : ¬ ((0 : Nat) = 1)), Int.one_mul]

theorem bx_odd (m a : Nat) (x : Int) : bxP (m + 1) (2 * a + 1) x = (x * bxP m a (v2M x)) % pM31Int := by
  show ((if (2 * a + 1) % 2 = 1 then x else 1) * bxP m ((2 * a + 1) / 2) (v2M x)) % pM31Int = _
  rw [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega, ite_eq_left rfl]

theorem bc_even (n a : Nat) (pt : Int × Int) : bcP n (2 * a) pt = bxP n a pt.1 % pM31Int := by
  show ((if (2 * a) % 2 = 1 then pt.2 else 1) * bxP n (2 * a / 2) pt.1) % pM31Int = _
  rw [show (2 * a) % 2 = 0 by omega, show 2 * a / 2 = a by omega, ite_eq_right (by decide : ¬ ((0 : Nat) = 1)), Int.one_mul]

theorem bc_odd (n a : Nat) (pt : Int × Int) : bcP n (2 * a + 1) pt = (pt.2 * bxP n a pt.1) % pM31Int := by
  show ((if (2 * a + 1) % 2 = 1 then pt.2 else 1) * bxP n ((2 * a + 1) / 2) pt.1) % pM31Int = _
  rw [show (2 * a + 1) % 2 = 1 by omega, show (2 * a + 1) / 2 = a by omega, ite_eq_left rfl]

theorem mod_lin (a b x : Int) : ((a % pM31Int) + x * (b % pM31Int)) % pM31Int = (a + x * b) % pM31Int := by
  rw [Int.add_emod, Int.emod_emod, cm_mul_emod_inner, ← Int.add_emod]

/-! ### Basis-split identities (n-generic) -/

/-- x-layer split: evaluating a size-2^(m+1) x-combination at x is the even part at 2x^2 - 1 plus x times the odd part. -/
theorem evalX_split (m : Nat) (c : Fin (2 ^ (m + 1)) → Int) (x : Int) :
    evalX (m + 1) c x =
      (evalX m (fun a => c (idx2 m a 0)) (v2M x) + x * evalX m (fun a => c (idx2 m a 1)) (v2M x)) % pM31Int := by
  have h0 : (sum2P m (fun a => c (idx2 m a 0) * bxP (m + 1) (idx2 m a 0).val x)) % pM31Int =
      (sum2P m (fun a => c (idx2 m a 0) * bxP m a.val (v2M x))) % pM31Int :=
    sum2P_mod_congr pM31Int m _ _ (fun a => by rw [idx2_zero_val, bx_even]; exact cm_mul_emod_inner _ _ _)
  have h1 : (sum2P m (fun a => c (idx2 m a 1) * bxP (m + 1) (idx2 m a 1).val x)) % pM31Int =
      (x * sum2P m (fun a => c (idx2 m a 1) * bxP m a.val (v2M x))) % pM31Int := by
    rw [← sum2P_mul_left]
    exact sum2P_mod_congr pM31Int m _ _ (fun a => by rw [idx2_one_val, bx_odd, cm_mul_emod_inner, Int.mul_left_comm])
  unfold evalX
  rw [mod_lin, sum2P_succ, Int.add_emod, h0, h1, ← Int.add_emod]

/-- y-layer split: evaluating a size-2^(n+1) circle combination at (x, y) is the even x-part plus y times the odd x-part. -/
theorem evalC_split (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int) :
    evalC n c pt =
      (evalX n (fun a => c (idx2 n a 0)) pt.1 + pt.2 * evalX n (fun a => c (idx2 n a 1)) pt.1) % pM31Int := by
  have h0 : (sum2P n (fun a => c (idx2 n a 0) * bcP n (idx2 n a 0).val pt)) % pM31Int =
      (sum2P n (fun a => c (idx2 n a 0) * bxP n a.val pt.1)) % pM31Int :=
    sum2P_mod_congr pM31Int n _ _ (fun a => by rw [idx2_zero_val, bc_even]; exact cm_mul_emod_inner _ _ _)
  have h1 : (sum2P n (fun a => c (idx2 n a 1) * bcP n (idx2 n a 1).val pt)) % pM31Int =
      (pt.2 * sum2P n (fun a => c (idx2 n a 1) * bxP n a.val pt.1)) % pM31Int := by
    rw [← sum2P_mul_left]
    exact sum2P_mod_congr pM31Int n _ _ (fun a => by rw [idx2_one_val, bc_odd, cm_mul_emod_inner, Int.mul_left_comm])
  unfold evalC evalX
  rw [mod_lin, sum2P_succ, Int.add_emod, h0, h1, ← Int.add_emod]

/-! ### Kernel tie to the gated N = 16 basis -/

/-- The generic circle basis at n = 3 (size 16) agrees with b16 at every point of D_4. -/
theorem bc_b16_tie : ∀ j k : Fin 16, bcP 3 j.val (circDn k.val) = b16 j.val (circDn k.val) := by
  decide +kernel

end ZKFieldOMMAM31Circle
