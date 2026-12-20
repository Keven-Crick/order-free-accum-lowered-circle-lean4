/-
ZKFieldOMMAM31CircleScale — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleFFT16

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-- Unscaled twiddles: 1/y at layer 0, 1/x at layers >= 1. -/
def twU (t i : Nat) : Int := if t = 0 then fInv ((circDn i).2) else fInv (Xs t i)

/-- Kernel check: 2 · (1/(2y)) = 1/y and 2 · (1/(2x)) = 1/x (mod p) at every twiddle position used. -/
theorem twU_spot : ∀ t : Fin 4, ∀ i : Fin 8, (2 * tw t.val i.val) % pM31Int = twU t.val i.val := by
  decide +kernel

/-- The unscaled layer (no per-layer 1/2). -/
def layerU (t : Nat) (v : Fin 16 → Int) (k : Fin 16) : Int :=
  ((if (k.val % (2 * 2 ^ t)) / 2 ^ t = 0 then
      (v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) +
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)))
    else
      (v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) -
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * twU t (k.val / (2 * 2 ^ t))))
    % pM31Int

def circleFFT16U (v : Fin 16 → Int) : Fin 16 → Int := layerU 3 (layerU 2 (layerU 1 (layerU 0 v)))

theorem layerU_even (t : Nat) (k : Fin 16) (h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0) (v : Fin 16 → Int) :
    layerU t v k = (v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) +
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) % pM31Int := by
  unfold layerU
  rw [ite_eq_left h]

theorem layerU_odd (t : Nat) (k : Fin 16) (h : ¬ ((k.val % (2 * 2 ^ t)) / 2 ^ t = 0)) (v : Fin 16 → Int) :
    layerU t v k = ((v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) -
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * twU t (k.val / (2 * 2 ^ t)))
      % pM31Int := by
  unfold layerU
  rw [ite_eq_right h]

/-- One unscaled layer is twice the scaled one (mod p). -/
theorem layerU_eq (t : Nat) (ht : t < 4) (v : Fin 16 → Int) (k : Fin 16) :
    layerU t v k = (2 * layer t v k) % pM31Int := by
  by_cases h : (k.val % (2 * 2 ^ t)) / 2 ^ t = 0
  · rw [layerU_even t k h v, layer_even t k h v, cm_mul_emod_inner, Int.mul_left_comm, Int.mul_emod, inv2_ok, Int.mul_one,
      Int.emod_emod]
  · have hk := k.isLt
    have hX := Nat.two_pow_pos t
    have hi : k.val / (2 * 2 ^ t) < 8 := Nat.div_lt_of_lt_mul (by omega)
    have htw : (2 * tw t (k.val / (2 * 2 ^ t))) % pM31Int = twU t (k.val / (2 * 2 ^ t)) := twU_spot ⟨t, ht⟩ ⟨_, hi⟩
    rw [layerU_odd t k h v, layer_odd t k h v, cm_mul_emod_inner, Int.mul_left_comm,
      ← cm_mul_emod_inner _ (2 * tw t (k.val / (2 * 2 ^ t))), htw]

theorem layerU_scaled (t : Nat) (ht : t < 4) (s : Int) (w : Fin 16 → Int) (k : Fin 16) :
    layerU t (fun i => (s * w i) % pM31Int) k = ((2 * s) * layer t w k) % pM31Int := by
  rw [layerU_eq t ht, layer_smul, cm_mul_emod_inner, Int.mul_assoc]

/-- **Scale lemma**: the unscaled circle FFT is 16 times the per-layer-1/2 circle FFT (mod p), for every input. -/
theorem fftU_eq (v : Fin 16 → Int) (k : Fin 16) : circleFFT16U v k = (16 * circleFFT16 v k) % pM31Int := by
  unfold circleFFT16U circleFFT16
  rw [show layerU 0 v = (fun i => (2 * layer 0 v i) % pM31Int) from funext (layerU_eq 0 (by decide) v),
    show layerU 1 (fun i => (2 * layer 0 v i) % pM31Int) = (fun i => ((2 * 2) * layer 1 (layer 0 v) i) % pM31Int) from
      funext (layerU_scaled 1 (by decide) 2 (layer 0 v)),
    show layerU 2 (fun i => ((2 * 2) * layer 1 (layer 0 v) i) % pM31Int) =
        (fun i => ((2 * (2 * 2)) * layer 2 (layer 1 (layer 0 v)) i) % pM31Int) from
      funext (layerU_scaled 2 (by decide) (2 * 2) (layer 1 (layer 0 v))),
    layerU_scaled 3 (by decide) (2 * (2 * 2)) (layer 2 (layer 1 (layer 0 v)))]
  all_goals rfl

end ZKFieldOMMAM31Circle
