/-
ZKFieldOMMAM31CircleGen2 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGen1

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The squaring map is even mod p -/

theorem v2M_congr (a b : Int) (h : a % pM31Int = b % pM31Int) : v2M a = v2M b := by
  have h2 : (2 * a) % pM31Int = (2 * b) % pM31Int := by
    rw [Int.mul_emod, h, ← Int.mul_emod]
  have h3 : (2 * a * a) % pM31Int = (2 * b * b) % pM31Int := by
    rw [Int.mul_emod, h2, h, ← Int.mul_emod]
  unfold v2M
  rw [Int.sub_emod, h3, ← Int.sub_emod]

theorem v2M_neg (x : Int) : v2M ((-x) % pM31Int) = v2M x := by
  rw [v2M_congr ((-x) % pM31Int) (-x) (Int.emod_emod _ _)]
  unfold v2M
  rw [Int.mul_assoc, Int.neg_mul_neg, ← Int.mul_assoc]

/-! ### Pure algebra mod p -/

theorem alg_negpart (A B x : Int) : (A + ((-x) % pM31Int) * B) % pM31Int = (A - x * B) % pM31Int := by
  rw [Int.add_emod, Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod, Int.neg_mul, ← Int.sub_eq_add_neg]

theorem alg_even (A B x : Int) (hA : A % pM31Int = A) :
    ((((A + x * B) % pM31Int) + ((A + ((-x) % pM31Int) * B) % pM31Int)) * inv2) % pM31Int = A := by
  have hk : (A + x * B + (A + ((-x) % pM31Int) * B)) % pM31Int = (2 * A) % pM31Int := by
    rw [Int.add_emod (A + x * B), alg_negpart, ← Int.add_emod, show A + x * B + (A - x * B) = 2 * A by omega]
  rw [mod_addmul, Int.mul_emod, hk, ← Int.mul_emod, Int.mul_comm 2 A, Int.mul_assoc, Int.mul_emod, inv2_ok, Int.mul_one,
    Int.emod_emod, hA]

theorem alg_odd (A B x tw : Int) (hB : B % pM31Int = B) (htw : (2 * x * tw) % pM31Int = 1) :
    ((((A + x * B) % pM31Int) - ((A + ((-x) % pM31Int) * B) % pM31Int)) * tw) % pM31Int = B := by
  have hk : (A + x * B - (A + ((-x) % pM31Int) * B)) % pM31Int = (2 * (x * B)) % pM31Int := by
    rw [Int.sub_emod (A + x * B), alg_negpart, ← Int.sub_emod, show A + x * B - (A - x * B) = 2 * (x * B) by omega]
  have e : 2 * (x * B) * tw = B * (2 * x * tw) := by ac_rfl
  rw [mod_submul, Int.mul_emod, hk, ← Int.mul_emod, e, Int.mul_emod, htw, Int.mul_one, Int.emod_emod, hB]

/-- A rearrangement over plain variables (kept free of inv2, whose definitional unfolding is expensive). -/
theorem ac_xtw (x tw t i : Int) : x * tw * (t * i) = t * x * tw * i := by ac_rfl

theorem xtw_inv2 (x tw : Int) (htw : (2 * x * tw) % pM31Int = 1) : (x * tw) % pM31Int = inv2 % pM31Int := by
  rw [← Int.mul_one (x * tw), ← inv2_ok, cm_mul_emod_inner, ac_xtw x tw 2 inv2, ← cm_emod_mul_left, htw, Int.one_mul]

theorem mod_lin_sub (a b x : Int) : ((a % pM31Int) - x * (b % pM31Int)) % pM31Int = (a - x * b) % pM31Int := by
  rw [Int.sub_emod, Int.emod_emod, cm_mul_emod_inner, ← Int.sub_emod]

/-- Recombination (+): from the even / odd outputs of a layer, the value at x is recovered. -/
theorem recomb_plus (u v x tw : Int) (htw : (2 * x * tw) % pM31Int = 1) :
    ((((u + v) * inv2) % pM31Int) + x * (((u - v) * tw) % pM31Int)) % pM31Int = u % pM31Int := by
  rw [mod_lin, Int.mul_left_comm x (u - v) tw,
    Int.add_emod ((u + v) * inv2), Int.mul_emod (u - v) (x * tw), xtw_inv2 x tw htw, ← Int.mul_emod, ← Int.add_emod,
    ← Int.add_mul, show u + v + (u - v) = 2 * u by omega, Int.mul_comm 2 u, Int.mul_assoc, Int.mul_emod u, inv2_ok,
    Int.mul_one, Int.emod_emod]

/-- Recombination (-): the value at the partner -x is recovered. -/
theorem recomb_minus (u v x tw : Int) (htw : (2 * x * tw) % pM31Int = 1) :
    ((((u + v) * inv2) % pM31Int) + ((-x) % pM31Int) * (((u - v) * tw) % pM31Int)) % pM31Int = v % pM31Int := by
  rw [alg_negpart, mod_lin_sub, Int.mul_left_comm x (u - v) tw,
    Int.sub_emod ((u + v) * inv2), Int.mul_emod (u - v) (x * tw), xtw_inv2 x tw htw, ← Int.mul_emod, ← Int.sub_emod,
    ← Int.sub_mul, show u + v - (u - v) = 2 * v by omega, Int.mul_comm 2 v, Int.mul_assoc, Int.mul_emod v, inv2_ok,
    Int.mul_one, Int.emod_emod]

/-! ### The structural layer lemma (n-generic) -/

/-- **x-layer, even part**: half the sum of the values at x and -x is the even part at 2x^2 - 1. -/
theorem pair_evenX (m : Nat) (c : Fin (2 ^ (m + 1)) → Int) (x : Int) :
    ((evalX (m + 1) c x + evalX (m + 1) c ((-x) % pM31Int)) * inv2) % pM31Int =
      evalX m (fun a => c (idx2 m a 0)) (v2M x) := by
  rw [evalX_split m c x, evalX_split m c ((-x) % pM31Int), v2M_neg]
  exact alg_even _ _ x (Int.emod_emod _ _)

/-- **x-layer, odd part** (explicit hypothesis (2x·tw) mod p = 1): the difference times tw is the odd part. -/
theorem pair_oddX (m : Nat) (c : Fin (2 ^ (m + 1)) → Int) (x tw : Int) (htw : (2 * x * tw) % pM31Int = 1) :
    ((evalX (m + 1) c x - evalX (m + 1) c ((-x) % pM31Int)) * tw) % pM31Int =
      evalX m (fun a => c (idx2 m a 1)) (v2M x) := by
  rw [evalX_split m c x, evalX_split m c ((-x) % pM31Int), v2M_neg]
  exact alg_odd _ _ x tw (Int.emod_emod _ _) htw

/-- **y-layer, even part**: over the J-pair (x, y), (x, -y). -/
theorem pair_evenC (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int) :
    ((evalC n c pt + evalC n c (pt.1, (-pt.2) % pM31Int)) * inv2) % pM31Int = evalX n (fun a => c (idx2 n a 0)) pt.1 := by
  rw [evalC_split n c pt, evalC_split n c (pt.1, (-pt.2) % pM31Int)]
  exact alg_even _ _ pt.2 (Int.emod_emod _ _)

/-- **y-layer, odd part** (explicit hypothesis (2y·tw) mod p = 1). -/
theorem pair_oddC (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int) (tw : Int)
    (htw : (2 * pt.2 * tw) % pM31Int = 1) :
    ((evalC n c pt - evalC n c (pt.1, (-pt.2) % pM31Int)) * tw) % pM31Int = evalX n (fun a => c (idx2 n a 1)) pt.1 := by
  rw [evalC_split n c pt, evalC_split n c (pt.1, (-pt.2) % pM31Int)]
  exact alg_odd _ _ pt.2 tw (Int.emod_emod _ _) htw

end ZKFieldOMMAM31Circle
