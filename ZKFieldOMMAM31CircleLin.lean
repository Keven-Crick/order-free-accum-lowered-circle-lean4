/-
ZKFieldOMMAM31CircleLin — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleDefs
import ZKFieldOMMAM31C256Geo

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Mod-p helpers -/

theorem mod_addmul (x y C p : Int) : ((x % p + y % p) * C) % p = ((x + y) * C) % p := by
  rw [Int.mul_emod, ← Int.add_emod, ← Int.mul_emod]

theorem mod_submul (x y C p : Int) : ((x % p - y % p) * C) % p = ((x - y) * C) % p := by
  rw [Int.mul_emod, ← Int.sub_emod, ← Int.mul_emod]

theorem comb_addI (c : Fin 16 → Int) (u : Fin 16 → Fin 16 → Int) (A B : Fin 16) (C : Int) :
    (((sum16 (fun j => c j * u j A)) % pM31Int + (sum16 (fun j => c j * u j B)) % pM31Int) * C) % pM31Int =
      (sum16 (fun j => c j * (((u j A + u j B) * C) % pM31Int))) % pM31Int := by
  rw [mod_addmul, mod_sum16_congr_c pM31Int _ (fun j => c j * ((u j A + u j B) * C)) (fun j => cm_mul_emod_inner _ _ _),
    ← sum16_add_c, ← sum16_mul_right_c]
  exact congrArg (· % pM31Int) (sum16_congr_c (fun j => by rw [← Int.mul_add, Int.mul_assoc]))

theorem comb_subI (c : Fin 16 → Int) (u : Fin 16 → Fin 16 → Int) (A B : Fin 16) (C : Int) :
    (((sum16 (fun j => c j * u j A)) % pM31Int - (sum16 (fun j => c j * u j B)) % pM31Int) * C) % pM31Int =
      (sum16 (fun j => c j * (((u j A - u j B) * C) % pM31Int))) % pM31Int := by
  rw [mod_submul, mod_sum16_congr_c pM31Int _ (fun j => c j * ((u j A - u j B) * C)) (fun j => cm_mul_emod_inner _ _ _),
    ← sum16_sub_c, ← sum16_mul_right_c]
  exact congrArg (· % pM31Int) (sum16_congr_c (fun j => by rw [← Int.mul_sub, Int.mul_assoc]))

/-! ### The shape of one layer -/

theorem layer_even (t : Nat) (k : Fin 16) (h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0) (v : Fin 16 → Int) :
    layer t v k = ((v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) +
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * inv2) % pM31Int := by
  unfold layer
  rw [ite_eq_left h]

theorem layer_odd (t : Nat) (k : Fin 16) (h : ¬ ((k.val % (2 * 2 ^ t)) / 2 ^ t = 0)) (v : Fin 16 → Int) :
    layer t v k = ((v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) -
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * tw t (k.val / (2 * 2 ^ t)))
      % pM31Int := by
  unfold layer
  rw [ite_eq_right h]

/-! ### Linearity, congruence and scalars (every layer t) -/

/-- **Layer linearity**: a layer applied to an integer combination (mod p) is the combination of the layers (mod p). -/
theorem layer_lin (t : Nat) (c : Fin 16 → Int) (u : Fin 16 → Fin 16 → Int) (k : Fin 16) :
    layer t (fun i => (sum16 (fun j => c j * u j i)) % pM31Int) k = (sum16 (fun j => c j * layer t (u j) k)) % pM31Int := by
  by_cases h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0
  · simp only [layer_even t k h]
    exact comb_addI c u _ _ inv2
  · simp only [layer_odd t k h]
    exact comb_subI c u _ _ _

theorem layer_congr (t : Nat) (v w : Fin 16 → Int) (hvw : ∀ i, v i % pM31Int = w i % pM31Int) (k : Fin 16) :
    layer t v k = layer t w k := by
  by_cases h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0
  · rw [layer_even t k h v, layer_even t k h w, ← mod_addmul, hvw, hvw, mod_addmul]
  · rw [layer_odd t k h v, layer_odd t k h w, ← mod_submul, hvw, hvw, mod_submul]

theorem layer_smul (t : Nat) (s : Int) (w : Fin 16 → Int) (k : Fin 16) :
    layer t (fun i => (s * w i) % pM31Int) k = (s * layer t w k) % pM31Int := by
  by_cases h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0
  · rw [layer_even t k h, layer_even t k h, mod_addmul, cm_mul_emod_inner, ← Int.mul_add, Int.mul_assoc]
  · rw [layer_odd t k h, layer_odd t k h, mod_submul, cm_mul_emod_inner, ← Int.mul_sub, Int.mul_assoc]

end ZKFieldOMMAM31Circle
