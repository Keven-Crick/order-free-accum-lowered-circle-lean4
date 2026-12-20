/-
ZKFieldOMMAM31CircleLow — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleVan

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Ranges (requirement 1) -/

/-- Every integer in [-p, p] lies in the kernel's balanced 11-limb range [minBal8_11, maxBal8_11]. -/
theorem inBal_of_sym (v : Int) (h : -pM31Int ≤ v ∧ v ≤ pM31Int) : minBal8_11 ≤ v ∧ v ≤ maxBal8_11 := by
  unfold minBal8_11 maxBal8_11; unfold pM31Int at h; omega

theorem emod_canon (X : Int) : 0 ≤ X % pM31Int ∧ X % pM31Int < pM31Int :=
  ⟨Int.emod_nonneg _ (by show (2147483647 : Int) ≠ 0; omega), Int.emod_lt_of_pos _ (by show (0 : Int) < 2147483647; omega)⟩

/-- Every twiddle produced by the gated fInv is a canonical residue. -/
theorem fInv_canon (a : Int) : 0 ≤ fInv a ∧ fInv a < pM31Int := by
  rw [← fInv_red a]; exact emod_canon _

theorem inv2_range : 0 ≤ inv2 ∧ inv2 < pM31Int := fInv_canon 2

/-! ### Gather (pairs into kernel blocks) -/

def pairOf (b c : Nat) : Nat := 8 * b + c / 2

/-- Closed spot (kernel) directly after pairOf. -/
theorem low_pair_spot : pairOf 3 9 = 28 ∧ pairOf 0 15 = 7 ∧ pairOf 3 8 = 28 := by decide +kernel

def gS (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (k : Nat) : Int := if h : k < 2 ^ m then g (lo2 m ⟨k, h⟩) else 0

def gR (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (k : Nat) : Int := if h : k < 2 ^ m then g (rev2 m ⟨k, h⟩) else 0

def gath (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (b : Nat) (c : Fin 16) : Int :=
  if c.val % 2 = 0 then gS m g (pairOf b c.val) else gR m g (pairOf b c.val)

/-- Closed spot (kernel) directly after the gather: the pairs for N = 16 (m = 3), N = 256 (m = 7), and a padded block (N = 4). -/
theorem gath_spot : gath 3 (fun k => (k.val : Int)) 0 ⟨4, by decide +kernel⟩ = 2 ∧
    gath 3 (fun k => (k.val : Int)) 0 ⟨5, by decide +kernel⟩ = 13 ∧
    gath 7 (fun k => (k.val : Int)) 3 ⟨8, by decide +kernel⟩ = 28 ∧
    gath 7 (fun k => (k.val : Int)) 3 ⟨9, by decide +kernel⟩ = 227 ∧
    gath 1 (fun k => (k.val : Int)) 0 ⟨5, by decide +kernel⟩ = 0 := by decide +kernel

/-! ### Scatter (pair index to kernel block and row) -/

def blkOf (i : Nat) : Nat := i / 8

def rowE (i : Nat) : Nat := 2 * (i % 8)

/-- Closed spot (kernel) directly after the scatter maps: pair 28 is block 3 row 8, pair 227 is block 28 row 6. -/
theorem scatter_spot : blkOf 28 = 3 ∧ rowE 28 = 8 ∧ blkOf 227 = 28 ∧ rowE 227 = 6 := by decide +kernel

/-! ### The block matrix -/

def blkW (tw : Nat → Int) (b : Nat) (r c : Fin 16) : Int :=
  if c.val / 2 = r.val / 2 then
    (if r.val % 2 = 0 then inv2 else if c.val % 2 = 0 then tw (8 * b + r.val / 2) else -tw (8 * b + r.val / 2))
  else 0

/-- Closed spot (kernel) directly after blkW. -/
theorem blkW_spot : blkW (fun k => (k : Int) + 100) 2 ⟨3, by decide +kernel⟩ ⟨2, by decide +kernel⟩ = 117 ∧
    blkW (fun k => (k : Int) + 100) 2 ⟨3, by decide +kernel⟩ ⟨3, by decide +kernel⟩ = -117 ∧
    blkW (fun k => (k : Int) + 100) 2 ⟨2, by decide +kernel⟩ ⟨3, by decide +kernel⟩ = inv2 ∧
    blkW (fun k => (k : Int) + 100) 2 ⟨2, by decide +kernel⟩ ⟨5, by decide +kernel⟩ = 0 := by decide +kernel

theorem blkW_sym (tw : Nat → Int) (htw : ∀ k, 0 ≤ tw k ∧ tw k < pM31Int) (b : Nat) (r c : Fin 16) :
    -pM31Int ≤ blkW tw b r c ∧ blkW tw b r c ≤ pM31Int := by
  have hi := inv2_range
  have ht := htw (8 * b + r.val / 2)
  unfold blkW
  split
  · split
    · omega
    · split <;> omega
  · omega

theorem gS_canon (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int) (k : Nat) :
    0 ≤ gS m g k ∧ gS m g k < pM31Int := by
  unfold gS; split
  · exact hg _
  · exact ⟨Int.le_refl 0, by show (0 : Int) < 2147483647; omega⟩

theorem gR_canon (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int) (k : Nat) :
    0 ≤ gR m g k ∧ gR m g k < pM31Int := by
  unfold gR; split
  · exact hg _
  · exact ⟨Int.le_refl 0, by show (0 : Int) < 2147483647; omega⟩

theorem gath_sym (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int) (b : Nat) (c : Fin 16) :
    -pM31Int ≤ gath m g b c ∧ gath m g b c ≤ pM31Int := by
  have h1 := gS_canon m g hg (pairOf b c.val)
  have h2 := gR_canon m g hg (pairOf b c.val)
  unfold gath; split <;> omega

/-- **Requirement 1**: every matrix and vector entry fed to the base kernel lies in its range [minBal8_11, maxBal8_11]. -/
theorem circle_kernel_ranges (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int)
    (tw : Nat → Int) (htw : ∀ k, 0 ≤ tw k ∧ tw k < pM31Int) (b : Nat) :
    (∀ r c : Fin 16, minBal8_11 ≤ blkW tw b r c ∧ blkW tw b r c ≤ maxBal8_11) ∧
    (∀ c : Fin 16, minBal8_11 ≤ gath m g b c ∧ gath m g b c ≤ maxBal8_11) :=
  ⟨fun r c => inBal_of_sym _ (blkW_sym tw htw b r c), fun c => inBal_of_sym _ (gath_sym m g hg b c)⟩

/-! ### One block row collapses to its 2x2 butterfly -/

theorem blk_even (m : Nat) (tw : Nat → Int) (g : Fin (2 ^ (m + 1)) → Int) (b q : Nat) (hq : q < 8) :
    sum16 (fun c => blkW tw b ⟨2 * q, by omega⟩ c * gath m g b c) =
      inv2 * gS m g (pairOf b (2 * q)) + inv2 * gR m g (pairOf b (2 * q + 1)) := by
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sum16, blkW, gath]

theorem blk_odd (m : Nat) (tw : Nat → Int) (g : Fin (2 ^ (m + 1)) → Int) (b q : Nat) (hq : q < 8) :
    sum16 (fun c => blkW tw b ⟨2 * q + 1, by omega⟩ c * gath m g b c) =
      tw (8 * b + q) * gS m g (pairOf b (2 * q)) + -tw (8 * b + q) * gR m g (pairOf b (2 * q + 1)) := by
  have hc : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [sum16, blkW, gath]

/-! ### The lowered fold equals the gated fold (every m, canonical input) -/

theorem gS_eq (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (i : Fin (2 ^ m)) : gS m g i.val = g (lo2 m i) := dif_pos i.isLt

theorem gR_eq (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (i : Fin (2 ^ m)) : gR m g i.val = g (rev2 m i) := dif_pos i.isLt

theorem lin_even (u A B : Int) : u * A + u * B = (A + B) * u := by
  rw [Int.add_mul, Int.mul_comm A u, Int.mul_comm B u]

theorem lin_odd (t A B : Int) : t * A + -t * B = (A - B) * t := by
  rw [Int.sub_mul, Int.mul_comm A t, Int.mul_comm B t, Int.neg_mul, Int.sub_eq_add_neg]

/-- Lowered even half of one fold (one base kernel call per block of 8 pairs). -/
def evenPL (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (i : Fin (2 ^ m)) : Int :=
  (loweredLimbMatVec16 guardSpec39_36 (blkW (fun _ => 0) (blkOf i.val)) (gath m g (blkOf i.val))
    ⟨rowE i.val, by unfold rowE; omega⟩) % pM31Int

def twX (m : Nat) (xs : Fin (2 ^ (m + 1)) → Int) (k : Nat) : Int :=
  if h : k < 2 ^ m then fInv (2 * xs (lo2 m ⟨k, h⟩)) else 0

theorem twX_eq (m : Nat) (xs : Fin (2 ^ (m + 1)) → Int) (i : Fin (2 ^ m)) :
    twX m xs i.val = fInv (2 * xs (lo2 m i)) := dif_pos i.isLt

theorem twX_canon (m : Nat) (xs : Fin (2 ^ (m + 1)) → Int) (k : Nat) : 0 ≤ twX m xs k ∧ twX m xs k < pM31Int := by
  unfold twX; split
  · exact fInv_canon _
  · exact ⟨Int.le_refl 0, by show (0 : Int) < 2147483647; omega⟩

/-- Lowered odd half of one fold. -/
def oddPL (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) (i : Fin (2 ^ m)) : Int :=
  (loweredLimbMatVec16 guardSpec39_36 (blkW (twX m xs) (blkOf i.val)) (gath m g (blkOf i.val))
    ⟨rowE i.val + 1, by unfold rowE; omega⟩) % pM31Int

theorem evenPL_eq (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int) (i : Fin (2 ^ m)) :
    evenPL m g i = evenP m g i := by
  have hk := circle_kernel_ranges m g hg (fun _ => 0)
    (fun _ => ⟨Int.le_refl 0, by show (0 : Int) < 2147483647; omega⟩) (blkOf i.val)
  have hq : i.val % 8 < 8 := Nat.mod_lt _ (by decide +kernel)
  have hb := blk_even m (fun _ => 0) g (blkOf i.val) (i.val % 8) hq
  have hp0 : pairOf (blkOf i.val) (2 * (i.val % 8)) = i.val := by unfold pairOf blkOf; omega
  have hp1 : pairOf (blkOf i.val) (2 * (i.val % 8) + 1) = i.val := by unfold pairOf blkOf; omega
  show (loweredLimbMatVec16 guardSpec39_36 (blkW (fun _ => 0) (blkOf i.val)) (gath m g (blkOf i.val))
    ⟨2 * (i.val % 8), by omega⟩) % pM31Int = ((g (lo2 m i) + g (rev2 m i)) * inv2) % pM31Int
  rw [loweredLimbMatVec16_eq_exact _ _ hk.1 hk.2, hb, hp0, hp1, gS_eq, gR_eq, lin_even]

theorem oddPL_eq (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) (hg : ∀ k, 0 ≤ g k ∧ g k < pM31Int) (i : Fin (2 ^ m)) :
    oddPL m xs g i = oddP m xs g i := by
  have hk := circle_kernel_ranges m g hg (twX m xs) (twX_canon m xs) (blkOf i.val)
  have hq : i.val % 8 < 8 := Nat.mod_lt _ (by decide +kernel)
  have hb := blk_odd m (twX m xs) g (blkOf i.val) (i.val % 8) hq
  have hp0 : pairOf (blkOf i.val) (2 * (i.val % 8)) = i.val := by unfold pairOf blkOf; omega
  have hp1 : pairOf (blkOf i.val) (2 * (i.val % 8) + 1) = i.val := by unfold pairOf blkOf; omega
  have h8 : 8 * blkOf i.val + i.val % 8 = i.val := by unfold blkOf; omega
  show (loweredLimbMatVec16 guardSpec39_36 (blkW (twX m xs) (blkOf i.val)) (gath m g (blkOf i.val))
    ⟨2 * (i.val % 8) + 1, by omega⟩) % pM31Int = ((g (lo2 m i) - g (rev2 m i)) * fInv (2 * xs (lo2 m i))) % pM31Int
  rw [loweredLimbMatVec16_eq_exact _ _ hk.1 hk.2, hb, hp0, hp1, h8, gS_eq, gR_eq, twX_eq, lin_odd]

/-! ### The lowered circle FFT (every fold through the base kernel) equals the gated circle FFT -/

def xFFTL : (m : Nat) → (Fin (2 ^ m) → Int) → (Fin (2 ^ m) → Int) → Fin (2 ^ m) → Int
  | 0, _, g, _ => g ⟨0, by decide⟩ % pM31Int
  | m + 1, xs, g, j =>
    if j.val % 2 = 0 then xFFTL m (foldX m xs) (evenPL m g) (hi2 m j)
    else xFFTL m (foldX m xs) (oddPL m xs g) (hi2 m j)

def cFFTL (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int) (j : Fin (2 ^ (n + 1))) : Int :=
  if j.val % 2 = 0 then xFFTL n (xsC n D) (evenPL n f) (hi2 n j)
  else xFFTL n (xsC n D) (oddPL n (fun k => (D k).2) f) (hi2 n j)

theorem xFFTL_eq : ∀ (m : Nat) (xs g : Fin (2 ^ m) → Int), (∀ k, 0 ≤ g k ∧ g k < pM31Int) →
    ∀ j, xFFTL m xs g j = xFFT m xs g j
  | 0, _, _, _, _ => rfl
  | m + 1, xs, g, hg, j => by
    show (if j.val % 2 = 0 then xFFTL m (foldX m xs) (evenPL m g) (hi2 m j)
        else xFFTL m (foldX m xs) (oddPL m xs g) (hi2 m j)) =
      (if j.val % 2 = 0 then xFFT m (foldX m xs) (evenP m g) (hi2 m j)
        else xFFT m (foldX m xs) (oddP m xs g) (hi2 m j))
    rw [show evenPL m g = evenP m g from funext (evenPL_eq m g hg),
      show oddPL m xs g = oddP m xs g from funext (oddPL_eq m xs g hg),
      xFFTL_eq m (foldX m xs) (evenP m g) (fun _ => emod_canon _),
      xFFTL_eq m (foldX m xs) (oddP m xs g) (fun _ => emod_canon _)]

/-- **Kernel coverage**: the lowered circle FFT equals the gated circle FFT for every size and every canonical input. -/
theorem cFFTL_eq (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int)
    (hf : ∀ k, 0 ≤ f k ∧ f k < pM31Int) (j : Fin (2 ^ (n + 1))) : cFFTL n D f j = cFFT n D f j := by
  show (if j.val % 2 = 0 then xFFTL n (xsC n D) (evenPL n f) (hi2 n j)
      else xFFTL n (xsC n D) (oddPL n (fun k => (D k).2) f) (hi2 n j)) =
    (if j.val % 2 = 0 then xFFT n (xsC n D) (evenP n f) (hi2 n j)
      else xFFT n (xsC n D) (oddPC n D f) (hi2 n j))
  rw [show evenPL n f = evenP n f from funext (evenPL_eq n f hf),
    show oddPL n (fun k => (D k).2) f = oddPC n D f from funext (oddPL_eq n (fun k => (D k).2) f hf),
    xFFTL_eq n (xsC n D) (evenP n f) (fun _ => emod_canon _),
    xFFTL_eq n (xsC n D) (oddPC n D f) (fun _ => emod_canon _)]

/-- Lowered inverse on the standard coset, every n <= 29. -/
theorem fftStdL_inv (n : Nat) (hn : n ≤ 29) (c : Fin (2 ^ (n + 1)) → Int) (hc : ∀ j, 0 ≤ c j ∧ c j < pM31Int)
    (j : Fin (2 ^ (n + 1))) : cFFTL n (Dstd n) (fun k => evalC n c (Dstd n k)) j = c j := by
  rw [cFFTL_eq n (Dstd n) (fun k => evalC n c (Dstd n k)) (fun _ => emod_canon _) j]; exact fftStd_inv n hn c hc j

/-- Lowered left inverse on the standard coset, every n <= 29. -/
theorem fftStdL_left (n : Nat) (hn : n ≤ 29) (f : Fin (2 ^ (n + 1)) → Int) (hf : ∀ k, 0 ≤ f k ∧ f k < pM31Int)
    (k : Fin (2 ^ (n + 1))) : evalC n (cFFTL n (Dstd n) f) (Dstd n k) = f k := by
  rw [show cFFTL n (Dstd n) f = cFFT n (Dstd n) f from funext (cFFTL_eq n (Dstd n) f hf)]
  exact fftStd_left n hn f hf k

end ZKFieldOMMAM31Circle
