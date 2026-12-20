/-
ZKFieldOMMAM31CircleExt — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleBridge

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### The basis nests -/

theorem bx_nest : ∀ (m j : Nat) (x : Int), j < 2 ^ m → bxP (m + 1) j x = bxP m j x
  | 0, j, x, h => by
    have h0 : j = 0 := by have : (2 : Nat) ^ 0 = 1 := rfl; omega
    subst h0
    show ((if 0 % 2 = 1 then x else 1) * bxP 0 (0 / 2) (v2M x)) % pM31Int = 1
    rw [ite_eq_right (by decide +kernel : ¬ (0 % 2 = 1))] <;> rfl
  | m + 1, j, x, h => by
    show ((if j % 2 = 1 then x else 1) * bxP (m + 1) (j / 2) (v2M x)) % pM31Int =
      ((if j % 2 = 1 then x else 1) * bxP m (j / 2) (v2M x)) % pM31Int
    rw [bx_nest m (j / 2) (v2M x) (by have := Nat.pow_succ 2 m; omega)]

theorem bc_nest (n j : Nat) (pt : Int × Int) (hj : j < 2 ^ (n + 1)) : bcP (n + 1) j pt = bcP n j pt := by
  unfold bcP
  rw [bx_nest n (j / 2) pt.1 (by have := Nat.pow_succ 2 n; omega)]

/-! ### A sum over a vector supported on the low half -/

theorem sum2P_low : ∀ (m : Nat) (f : Fin (2 ^ (m + 1)) → Int), (∀ j : Fin (2 ^ (m + 1)), 2 ^ m ≤ j.val → f j = 0) →
    sum2P (m + 1) f = sum2P m (fun a => f (lo2 m a))
  | 0, f, h => by
    show f (idx2 0 ⟨0, by decide +kernel⟩ 0) + f (idx2 0 ⟨0, by decide +kernel⟩ 1) = f (lo2 0 ⟨0, by decide +kernel⟩)
    rw [h (idx2 0 ⟨0, by decide +kernel⟩ 1) (by decide +kernel), Int.add_zero] <;> rfl
  | m + 1, f, h => by
    rw [sum2P_succ (m + 1) f,
      sum2P_low m (fun a => f (idx2 (m + 1) a 0)) (fun j hj => h (idx2 (m + 1) j 0)
        (by show 2 ^ (m + 1) ≤ 2 * j.val; have := Nat.pow_succ 2 m; omega)),
      sum2P_low m (fun a => f (idx2 (m + 1) a 1)) (fun j hj => h (idx2 (m + 1) j 1)
        (by show 2 ^ (m + 1) ≤ 2 * j.val + 1; have := Nat.pow_succ 2 m; omega)),
      sum2P_succ m (fun a => f (lo2 (m + 1) a))] <;> rfl

/-! ### Zero padding to the next size -/

/-- Coefficients of size 2^(n+1), zero-padded to size 2^(n+2) (high indices are 0). -/
def padC (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (j : Fin (2 ^ (n + 1 + 1))) : Int :=
  if h : j.val < 2 ^ (n + 1) then c ⟨j.val, h⟩ else 0

/-- Closed spot (kernel) directly after padC. -/
theorem pad_spot : padC 1 (fun j => (j.val : Int) + 1) ⟨0, by decide +kernel⟩ = 1 ∧
    padC 1 (fun j => (j.val : Int) + 1) ⟨3, by decide +kernel⟩ = 4 ∧
    padC 1 (fun j => (j.val : Int) + 1) ⟨5, by decide +kernel⟩ = 0 := by decide +kernel

theorem padC_canon (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int) :
    ∀ j, 0 ≤ padC n c j ∧ padC n c j < pM31Int := by
  intro j
  unfold padC
  split
  · exact hc _
  · exact ⟨by decide +kernel, by decide +kernel⟩

theorem evalC_pad (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int) :
    evalC (n + 1) (padC n c) pt = evalC n c pt := by
  unfold evalC
  rw [sum2P_low (n + 1) (fun j => padC n c j * bcP (n + 1) j.val pt) (fun j hj => by
    show padC n c j * bcP (n + 1) j.val pt = 0
    rw [show padC n c j = 0 from dif_neg (by omega), Int.zero_mul])]
  congr 1
  apply sum2P_congr
  intro a
  show padC n c (lo2 (n + 1) a) * bcP (n + 1) a.val pt = c a * bcP n a.val pt
  rw [show padC n c (lo2 (n + 1) a) = c a from dif_pos a.isLt, bc_nest n a.val pt a.isLt]

/-- **Lab-defined extension, blowup 2**: the circle FFT on the twice-larger standard coset of the values of c returns c
zero-padded, for every n + 1 <= 29 and canonical c. -/
theorem lde_std (n : Nat) (hn : n + 1 ≤ 29) (c : Fin (2 ^ (n + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int)
    (j : Fin (2 ^ (n + 1 + 1))) : cFFT (n + 1) (Dstd (n + 1)) (fun k => evalC n c (Dstd (n + 1) k)) j = padC n c j := by
  have h := fftStd_inv (n + 1) hn (padC n c) (padC_canon n c hc) j
  simp only [evalC_pad] at h
  exact h

/-! ### Blowup 2^b -/

/-- Zero padding b times (size 2^(n+1) to size 2^(n+b+1)). -/
def padN : (b n : Nat) → (Fin (2 ^ (n + 1)) → Int) → Fin (2 ^ (n + b + 1)) → Int
  | 0, _, c => c
  | b + 1, n, c => padC (n + b) (padN b n c)

/-- Closed spot (kernel) directly after padN. -/
theorem padN_spot : padN 2 0 (fun _ => 7) ⟨1, by decide +kernel⟩ = 7 ∧ padN 2 0 (fun _ => 7) ⟨2, by decide +kernel⟩ = 0 ∧
    padN 2 0 (fun _ => 7) ⟨5, by decide +kernel⟩ = 0 := by decide +kernel

theorem padN_canon : ∀ (b n : Nat) (c : Fin (2 ^ (n + 1)) → Int), (∀ j, 0 ≤ c j ∧ c j < pM31Int) →
    ∀ j, 0 ≤ padN b n c j ∧ padN b n c j < pM31Int
  | 0, _, _, hc => hc
  | b + 1, n, c, hc => padC_canon (n + b) (padN b n c) (padN_canon b n c hc)

theorem evalC_padN : ∀ (b n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (pt : Int × Int),
    evalC (n + b) (padN b n c) pt = evalC n c pt
  | 0, _, _, _ => rfl
  | b + 1, n, c, pt => by
    show evalC (n + b + 1) (padC (n + b) (padN b n c)) pt = evalC n c pt
    rw [evalC_pad, evalC_padN b n c pt]

/-- **Lab-defined extension, blowup 2^b**: for every n + b <= 29 and canonical c. -/
theorem lde_std_pow (b n : Nat) (hb : n + b ≤ 29) (c : Fin (2 ^ (n + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int)
    (j : Fin (2 ^ (n + b + 1))) :
    cFFT (n + b) (Dstd (n + b)) (fun k => evalC n c (Dstd (n + b) k)) j = padN b n c j := by
  have h := fftStd_inv (n + b) hb (padN b n c) (padN_canon b n c hc) j
  simp only [evalC_padN] at h
  exact h

end ZKFieldOMMAM31Circle
