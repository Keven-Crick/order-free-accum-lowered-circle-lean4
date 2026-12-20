/-
ZKFieldOMMAM31CircleFFT16 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleLin

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

theorem fft_lin (c : Fin 16 → Int) (u : Fin 16 → Fin 16 → Int) (k : Fin 16) :
    circleFFT16 (fun i => (sum16 (fun j => c j * u j i)) % pM31Int) k =
      (sum16 (fun j => c j * circleFFT16 (u j) k)) % pM31Int := by
  unfold circleFFT16
  rw [show layer 0 (fun i => (sum16 (fun j => c j * u j i)) % pM31Int) =
        (fun i => (sum16 (fun j => c j * layer 0 (u j) i)) % pM31Int) from funext (layer_lin 0 c u),
    show layer 1 (fun i => (sum16 (fun j => c j * layer 0 (u j) i)) % pM31Int) =
        (fun i => (sum16 (fun j => c j * layer 1 (layer 0 (u j)) i)) % pM31Int) from
      funext (layer_lin 1 c (fun j => layer 0 (u j))),
    show layer 2 (fun i => (sum16 (fun j => c j * layer 1 (layer 0 (u j)) i)) % pM31Int) =
        (fun i => (sum16 (fun j => c j * layer 2 (layer 1 (layer 0 (u j))) i)) % pM31Int) from
      funext (layer_lin 2 c (fun j => layer 1 (layer 0 (u j))))]
  exact layer_lin 3 c (fun j => layer 2 (layer 1 (layer 0 (u j)))) k

theorem fft_congr (v w : Fin 16 → Int) (hvw : ∀ i, v i % pM31Int = w i % pM31Int) (k : Fin 16) :
    circleFFT16 v k = circleFFT16 w k := by
  unfold circleFFT16
  rw [show layer 0 v = layer 0 w from funext (layer_congr 0 v w hvw)]

theorem evalE_form (c : Fin 16 → Int) : evalE16 c = fun i => (sum16 (fun j => c j * E16 i j)) % pM31Int :=
  funext fun i => congrArg (· % pM31Int) (sum16_congr_c (fun j => Int.mul_comm _ _))

/-- **FFT ∘ E = identity mod p, for every integer coefficient vector.** -/
theorem fft16_invAll (c : Fin 16 → Int) (k : Fin 16) : circleFFT16 (evalE16 c) k = c k % pM31Int := by
  have h1 := fft_lin c (fun j i => E16 i j) k
  have h2 : ∀ j, c j * circleFFT16 (fun i => E16 i j) k = (if k = j then (1 : Int) else 0) * c j := fun j => by
    rw [fft_E_unit j k]
    unfold unitV
    exact Int.mul_comm _ _
  rw [evalE_form]
  exact h1.trans (congrArg (· % pM31Int) ((sum16_congr_c h2).trans (sum16_delta_select_c k c)))

theorem fft16_inv (c : Fin 16 → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int) (k : Fin 16) : circleFFT16 (evalE16 c) k = c k :=
  (fft16_invAll c k).trans (Int.emod_eq_of_lt (hc k).1 (hc k).2)

/-- **E ∘ FFT = identity mod p, for every integer value vector.** -/
theorem fft16_leftAll (f : Fin 16 → Int) (k : Fin 16) : evalE16 (circleFFT16 f) k = f k % pM31Int := by
  have hdelta : ∀ i : Fin 16, sum16 (fun j => f j * unitV j i) = f i := fun i =>
    (sum16_congr_c (fun j => (by unfold unitV; exact Int.mul_comm _ _ : f j * unitV j i = (if i = j then (1 : Int) else 0) * f j))).trans
      (sum16_delta_select_c i f)
  have hF : ∀ l, circleFFT16 f l = (sum16 (fun j => f j * circleFFT16 (unitV j) l)) % pM31Int := fun l => by
    rw [← fft_lin f unitV l]
    exact fft_congr _ _ (fun i => by rw [Int.emod_emod, hdelta i]) l
  unfold evalE16
  calc (sum16 (fun l => E16 k l * circleFFT16 f l)) % pM31Int
      = (sum16 (fun l => E16 k l * ((sum16 (fun j => f j * circleFFT16 (unitV j) l)) % pM31Int))) % pM31Int := by
        rw [show (fun l => E16 k l * circleFFT16 f l) =
          (fun l => E16 k l * ((sum16 (fun j => f j * circleFFT16 (unitV j) l)) % pM31Int)) from funext (fun l => by rw [hF l])]
    _ = (sum16 (fun l => E16 k l * sum16 (fun j => f j * circleFFT16 (unitV j) l))) % pM31Int :=
        mod_sum16_congr_c _ _ _ (fun l => cm_mul_emod_inner _ _ _)
    _ = (sum16 (fun l => sum16 (fun j => E16 k l * (f j * circleFFT16 (unitV j) l)))) % pM31Int :=
        congrArg (· % pM31Int) (sum16_congr_c (fun l => (sum16_mul_left_c _ _).symm))
    _ = (sum16 (fun j => sum16 (fun l => E16 k l * (f j * circleFFT16 (unitV j) l)))) % pM31Int :=
        congrArg (· % pM31Int) (sum16_sum16_swap_c _)
    _ = (sum16 (fun j => f j * sum16 (fun l => E16 k l * circleFFT16 (unitV j) l))) % pM31Int :=
        congrArg (· % pM31Int) (sum16_congr_c (fun j => by
          rw [← sum16_mul_left_c]
          exact sum16_congr_c (fun l => Int.mul_left_comm _ _ _)))
    _ = (sum16 (fun j => f j * ((sum16 (fun l => E16 k l * circleFFT16 (unitV j) l)) % pM31Int))) % pM31Int :=
        (mod_sum16_congr_c _ _ _ (fun j => cm_mul_emod_inner _ _ _)).symm
    _ = (sum16 (fun j => f j * unitV j k)) % pM31Int := by
        rw [show (fun j => f j * ((sum16 (fun l => E16 k l * circleFFT16 (unitV j) l)) % pM31Int)) =
          (fun j => f j * unitV j k) from funext (fun j => by
            rw [show (sum16 (fun l => E16 k l * circleFFT16 (unitV j) l)) % pM31Int = unitV j k from E_fft_unit j k])]
    _ = f k % pM31Int := by rw [hdelta k]

theorem fft16_left (f : Fin 16 → Int) (hf : ∀ i, 0 ≤ f i ∧ f i < pM31Int) (k : Fin 16) : evalE16 (circleFFT16 f) k = f k :=
  (fft16_leftAll f k).trans (Int.emod_eq_of_lt (hf k).1 (hf k).2)

end ZKFieldOMMAM31Circle
