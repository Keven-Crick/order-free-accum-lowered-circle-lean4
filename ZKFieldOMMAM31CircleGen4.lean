/-
ZKFieldOMMAM31CircleGen4 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGen3

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The n = 8 standard-position coset -/

/-- q8 = g^(2^22), of order 2^9. -/
def q8C : Int × Int := sqAux 22 gM31

/-- Spot check (kernel): q8 has order exactly 512. -/
theorem q8_spot : sqAux 9 q8C = (1, 0) ∧ sqAux 8 q8C ≠ (1, 0) := by
  decide +kernel

/-- g8 = g^(2^23), of order 2^8. -/
def g8C : Int × Int := sqAux 23 gM31

/-- Spot check (kernel): g8 has order exactly 256. -/
theorem g8_spot : sqAux 8 g8C = (1, 0) ∧ sqAux 7 g8C ≠ (1, 0) := by
  decide +kernel

def D256 (k : Fin (2 ^ (7 + 1))) : Int × Int := cMulM31 q8C (cPowM31 g8C k.val)

/-! ### Bool mirrors of the domain hypotheses -/

def goodXb : (m : Nat) → (Fin (2 ^ m) → Int) → Bool
  | 0, _ => true
  | m + 1, xs => decide (∀ i : Fin (2 ^ m), xs (rev2 m i) = (-xs (lo2 m i)) % pM31Int) &&
      decide (∀ i : Fin (2 ^ m), (2 * xs (lo2 m i) * fInv (2 * xs (lo2 m i))) % pM31Int = 1) && goodXb m (foldX m xs)

theorem goodX_of_b : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int), goodXb m xs = true → goodX m xs := by
  intro m
  induction m with
  | zero => intro _ _; trivial
  | succ m ih =>
    intro xs h
    simp only [goodXb, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold goodX
    exact ⟨h.1.1, h.1.2, ih _ h.2⟩

def goodCb (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) : Bool :=
  decide (∀ i : Fin (2 ^ n), D (rev2 n i) = ((D (lo2 n i)).1, (-(D (lo2 n i)).2) % pM31Int)) &&
    decide (∀ i : Fin (2 ^ n), (2 * (D (lo2 n i)).2 * fInv (2 * (D (lo2 n i)).2)) % pM31Int = 1) && goodXb n (xsC n D)

theorem goodC_of_b (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (h : goodCb n D = true) : goodC n D := by
  simp only [goodCb, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold goodC
  exact ⟨h.1.1, h.1.2, goodX_of_b n _ h.2⟩

/-- The n = 8 domain hypotheses at every fold, by ONE kernel decide. -/
theorem goodC256 : goodC 7 D256 := goodC_of_b 7 D256 (by decide +kernel)

/-- Spot check (kernel): the FFT of the 5th column of the stated transform is the 5th unit vector (outputs 5 and 6). -/
theorem fft256_spot : cFFT 7 D256 (fun k => bcP 7 5 (D256 k)) ⟨5, by decide⟩ = 1 ∧
    cFFT 7 D256 (fun k => bcP 7 5 (D256 k)) ⟨6, by decide⟩ = 0 := by
  decide +kernel

/-! ### N = 256: both directions for every canonical input, as corollaries of the n-generic theorems -/

theorem fft256_inv (c : Fin (2 ^ (7 + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int) (j : Fin (2 ^ (7 + 1))) :
    cFFT 7 D256 (fun k => evalC 7 c (D256 k)) j = c j :=
  (cFFT_inv 7 D256 goodC256 c j).trans (Int.emod_eq_of_lt (hc j).1 (hc j).2)

theorem fft256_left (f : Fin (2 ^ (7 + 1)) → Int) (hf : ∀ k, 0 ≤ f k ∧ f k < pM31Int) (k : Fin (2 ^ (7 + 1))) :
    evalC 7 (cFFT 7 D256 f) (D256 k) = f k :=
  (cFFT_left 7 D256 goodC256 f k).trans (Int.emod_eq_of_lt (hf k).1 (hf k).2)

end ZKFieldOMMAM31Circle
