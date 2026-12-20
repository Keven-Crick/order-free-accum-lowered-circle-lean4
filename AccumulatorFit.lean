/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init
import ZKFieldOMMA.BalancedE2M1

/-!
Exact single-limb and diagonal-accumulated guard-bit alignment accumulator bounds
(`w_dot = 39`, `w_acc = 36`) and exact IEEE-754 binary32 (`FP32`, 24-bit
significand) integer representability for `K`-element balanced `E2M1` limb dot
products (`K = 16` Radix-16 NTT butterfly and `K = 64` matrix tile).
-/

namespace ZKFieldOMMA

/-- Signed integer fit strictly within `[-2^23, 2^23]` (`[-8388608, 8388608]`). -/
def FitsFP32HalfMantissa (z : Int) : Prop :=
  -(2 ^ 23 : Int) ≤ z ∧ z ≤ (2 ^ 23 : Int)

/-- Exact IEEE-754 binary32 (`FP32`) contiguous integer range `[-2^24, 2^24]`:
    every integer in this interval is represented as `sign * mant24 * 2^0` with a
    24-bit unsigned significand `mant24 ≤ 2^24` and zero rounding loss. -/
def IsExactFP32Int (z : Int) : Prop :=
  -(2 ^ 24 : Int) ≤ z ∧ z ≤ (2 ^ 24 : Int)

theorem fitsFP32Half_implies_exactFP32Int {z : Int} (h : FitsFP32HalfMantissa z) :
    IsExactFP32Int z ∧ z.natAbs ≤ 2 ^ 23 := by
  unfold FitsFP32HalfMantissa IsExactFP32Int at *
  have hp23 : (2 ^ 23 : Int) = 8388608 := by decide
  have hp24 : (2 ^ 24 : Int) = 16777216 := by decide
  have hn23 : 2 ^ 23 = 8388608 := by decide
  omega

/-- Signed magnitude bound `|z| < 2^(w - 1)` for a `w`-bit guard-bit alignment adder. -/
def FitsGuardWidth (w : Nat) (z : Int) : Prop :=
  0 < w ∧ -((2 ^ (w - 1) : Nat) : Int) < z ∧ z < ((2 ^ (w - 1) : Nat) : Int)

/-- Abstract finite-width sign-magnitude truncation modeling a `w`-bit alignment
    adder: returns `z` unchanged whenever `|z| < 2^(w - 1)`. -/
def truncGuardWidth (w : Nat) (z : Int) : Int :=
  if w = 0 then 0
  else
    let bound : Int := ((2 ^ (w - 1) : Nat) : Int)
    if -bound < z ∧ z < bound then z else z % bound

theorem truncGuardWidth_exact {w : Nat} {z : Int} (h : FitsGuardWidth w z) :
    truncGuardWidth w z = z := by
  unfold FitsGuardWidth at h
  unfold truncGuardWidth
  have hw0 : w ≠ 0 := by omega
  simp only [hw0, ↓reduceIte]
  split
  · rfl
  · next hnot => exfalso; exact hnot ⟨h.2.1, h.2.2⟩

/-- Parameterized two-stage guard-bit alignment accumulator `(w_dot, w_acc)`. -/
structure GuardBitSpec where
  w_dot : Nat
  w_acc : Nat
  deriving Repr, DecidableEq

/-- Canonical `(w_dot = 39, w_acc = 36)` guard-bit alignment specification. -/
def guardSpec39_36 : GuardBitSpec :=
  { w_dot := 39, w_acc := 36 }

/-- Prefix sum `∑_{i=0}^{t-1} a_i * b_i` of a `K`-element integer dot product. -/
def partialDot {K : Nat} (a b : Fin K → Int) : (t : Nat) → t ≤ K → Int
  | 0, _ => 0
  | t + 1, ht =>
    partialDot a b t (by omega) + a ⟨t, by omega⟩ * b ⟨t, by omega⟩

/-- Full `K`-element integer dot product `∑_{i=0}^{K-1} a_i * b_i`. -/
def exactDotK (K : Nat) (a b : Fin K → Int) : Int :=
  partialDot a b K (Nat.le_refl K)

/-- Guard-bit step-by-step evaluation of a `K`-element limb dot product added onto
    initial accumulator `cIn`, applying `w_dot` at every prefix sum step and
    `w_acc` on accumulator writeback. -/
def guardPartialDot (spec : GuardBitSpec) {K : Nat} (a b : Fin K → Int) :
    (t : Nat) → t ≤ K → Int
  | 0, _ => 0
  | t + 1, ht =>
    truncGuardWidth spec.w_dot
      (guardPartialDot spec a b t (by omega) + a ⟨t, by omega⟩ * b ⟨t, by omega⟩)

def evalGuardDotAcc (spec : GuardBitSpec) (K : Nat) (a b : Fin K → Int) (cIn : Int) : Int :=
  truncGuardWidth spec.w_acc (cIn + guardPartialDot spec a b K (Nat.le_refl K))

/-- Single balanced-`E2M1` digit product bound: `a, b ∈ [-4, 4] → a * b ∈ [-16, 16]`. -/
theorem symBal8_mul_bound {a b : Int} (ha : IsSymBal8 a) (hb : IsSymBal8 b) :
    -16 ≤ a * b ∧ a * b ≤ 16 := by
  unfold IsSymBal8 at ha hb
  have hcases_a :
      a = -4 ∨ a = -3 ∨ a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
    omega
  have hcases_b :
      b = -4 ∨ b = -3 ∨ b = -2 ∨ b = -1 ∨ b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by
    omega
  rcases hcases_a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hcases_b with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- Exact inductive prefix-sum bound `|partialDot a b t| ≤ 16 * t` for all `t ≤ K`. -/
theorem partialDot_symBal8_bound {K : Nat} (a b : Fin K → Int)
    (ha : ∀ i : Fin K, IsSymBal8 (a i)) (hb : ∀ i : Fin K, IsSymBal8 (b i)) :
    ∀ (t : Nat) (ht : t ≤ K),
      -(16 * (t : Int)) ≤ partialDot a b t ht ∧
      partialDot a b t ht ≤ 16 * (t : Int)
  | 0, _ => by simp [partialDot]
  | t + 1, ht => by
    have ih := partialDot_symBal8_bound a b ha hb t (by omega)
    have hprod := symBal8_mul_bound (ha ⟨t, by omega⟩) (hb ⟨t, by omega⟩)
    simp only [partialDot]
    omega

theorem fitsFP32Half_implies_guard39_36 {z : Int} (h : FitsFP32HalfMantissa z) :
    FitsGuardWidth 39 z ∧ FitsGuardWidth 36 z := by
  unfold FitsFP32HalfMantissa at h
  unfold FitsGuardWidth
  have hp23 : (2 ^ 23 : Int) = 8388608 := by decide
  have hp35 : ((2 ^ 35 : Nat) : Int) = 34359738368 := by decide
  have hp38 : ((2 ^ 38 : Nat) : Int) = 274877906944 := by decide
  omega

theorem guardPartialDot_eq_partialDot (spec : GuardBitSpec)
    (hw_dot : 25 ≤ spec.w_dot) {K : Nat} (hK : K ≤ 524288)
    (a b : Fin K → Int)
    (ha : ∀ i : Fin K, IsSymBal8 (a i)) (hb : ∀ i : Fin K, IsSymBal8 (b i)) :
    ∀ (t : Nat) (ht : t ≤ K),
      guardPartialDot spec a b t ht = partialDot a b t ht
  | 0, _ => rfl
  | t + 1, ht => by
    have ih := guardPartialDot_eq_partialDot spec hw_dot hK a b ha hb t (by omega)
    have hbnd := partialDot_symBal8_bound a b ha hb (t + 1) ht
    simp only [guardPartialDot, ih]
    have hsum_eq :
        partialDot a b t (by omega) + a ⟨t, by omega⟩ * b ⟨t, by omega⟩ =
          partialDot a b (t + 1) ht := rfl
    rw [hsum_eq]
    apply truncGuardWidth_exact
    unfold FitsGuardWidth
    have hpow24_nat : 2 ^ 24 ≤ 2 ^ (spec.w_dot - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hpow24 : ((2 ^ 24 : Nat) : Int) ≤ ((2 ^ (spec.w_dot - 1) : Nat) : Int) :=
      Int.ofNat_le.mpr hpow24_nat
    have hp24 : ((2 ^ 24 : Nat) : Int) = 16777216 := by decide
    omega

/-- General `K`-element single-limb guard-bit accumulator fit theorem (`K ≤ 524,288`):
    every prefix sum and final dot product fits inside `[-16 * K, 16 * K] ⊆ [-2^23, 2^23]`
    (exact `FP32`), inside signed `36`-bit and `39`-bit guard-bit adders, and evaluates
    with zero overflow and zero rounding loss whenever `25 ≤ w_dot` and `25 ≤ w_acc`
    (in particular at `guardSpec39_36 = ⟨39, 36⟩`). -/
theorem single_limb_guard_accumulator_fit {K : Nat} (hK : K ≤ 524288)
    (a b : Fin K → Int)
    (ha : ∀ i : Fin K, IsSymBal8 (a i)) (hb : ∀ i : Fin K, IsSymBal8 (b i)) :
    (∀ (t : Nat) (ht : t ≤ K),
      -(16 * (t : Int)) ≤ partialDot a b t ht ∧
      partialDot a b t ht ≤ 16 * (t : Int) ∧
      FitsFP32HalfMantissa (partialDot a b t ht) ∧
      IsExactFP32Int (partialDot a b t ht) ∧
      FitsGuardWidth 39 (partialDot a b t ht) ∧
      FitsGuardWidth 36 (partialDot a b t ht)) ∧
    evalGuardDotAcc guardSpec39_36 K a b 0 = exactDotK K a b := by
  constructor
  · intro t ht
    have hbnd := partialDot_symBal8_bound a b ha hb t ht
    have hfp : FitsFP32HalfMantissa (partialDot a b t ht) := by
      unfold FitsFP32HalfMantissa
      have hp23 : (2 ^ 23 : Int) = 8388608 := by decide
      omega
    have hex := (fitsFP32Half_implies_exactFP32Int hfp).1
    have hg := fitsFP32Half_implies_guard39_36 hfp
    exact ⟨hbnd.1, hbnd.2, hfp, hex, hg.1, hg.2⟩
  · unfold evalGuardDotAcc exactDotK
    have hgd := guardPartialDot_eq_partialDot guardSpec39_36 (by decide) hK a b ha hb K (Nat.le_refl K)
    rw [hgd, Int.zero_add]
    have hbnd := partialDot_symBal8_bound a b ha hb K (Nat.le_refl K)
    have hfp : FitsFP32HalfMantissa (partialDot a b K (Nat.le_refl K)) := by
      unfold FitsFP32HalfMantissa
      have hp23 : (2 ^ 23 : Int) = 8388608 := by decide
      omega
    exact truncGuardWidth_exact (fitsFP32Half_implies_guard39_36 hfp).2

/-- Sum of up to 11 cross-limb dot products along a fixed radix-8 convolution diagonal. -/
def diagConvSum11 (d : Fin 11 → Int) : Int :=
  d ⟨0, by omega⟩ + d ⟨1, by omega⟩ + d ⟨2, by omega⟩ + d ⟨3, by omega⟩ +
  d ⟨4, by omega⟩ + d ⟨5, by omega⟩ + d ⟨6, by omega⟩ + d ⟨7, by omega⟩ +
  d ⟨8, by omega⟩ + d ⟨9, by omega⟩ + d ⟨10, by omega⟩

/-- Instantiation at `K = 16` (Radix-16 NTT butterfly) and `K = 64` (64-element
    matrix tile), plus 11-diagonal accumulated cross-limb sums (`≤ 2,816` at `K = 16`
    and `≤ 11,264` at `K = 64`), all strictly inside `[-2^23, 2^23]` and exact under
    `guardSpec39_36 = ⟨39, 36⟩`. -/
theorem k16_and_k64_limb_accumulator_exact :
    (∀ (a b : Fin 16 → Int),
      (∀ i : Fin 16, IsSymBal8 (a i)) → (∀ i : Fin 16, IsSymBal8 (b i)) →
      -256 ≤ exactDotK 16 a b ∧ exactDotK 16 a b ≤ 256 ∧
      FitsFP32HalfMantissa (exactDotK 16 a b) ∧
      FitsGuardWidth 39 (exactDotK 16 a b) ∧
      FitsGuardWidth 36 (exactDotK 16 a b) ∧
      evalGuardDotAcc guardSpec39_36 16 a b 0 = exactDotK 16 a b) ∧
    (∀ (a b : Fin 64 → Int),
      (∀ i : Fin 64, IsSymBal8 (a i)) → (∀ i : Fin 64, IsSymBal8 (b i)) →
      -1024 ≤ exactDotK 64 a b ∧ exactDotK 64 a b ≤ 1024 ∧
      FitsFP32HalfMantissa (exactDotK 64 a b) ∧
      FitsGuardWidth 39 (exactDotK 64 a b) ∧
      FitsGuardWidth 36 (exactDotK 64 a b) ∧
      evalGuardDotAcc guardSpec39_36 64 a b 0 = exactDotK 64 a b) ∧
    (∀ (d : Fin 11 → Int),
      (∀ l : Fin 11, -1024 ≤ d l ∧ d l ≤ 1024) →
      -11264 ≤ diagConvSum11 d ∧ diagConvSum11 d ≤ 11264 ∧
      FitsFP32HalfMantissa (diagConvSum11 d) ∧
      FitsGuardWidth 36 (diagConvSum11 d) ∧
      truncGuardWidth 36 (diagConvSum11 d) = diagConvSum11 d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb
    have hmain := single_limb_guard_accumulator_fit (K := 16) (by decide) a b ha hb
    have h16 := hmain.1 16 (Nat.le_refl 16)
    have heq : partialDot a b 16 (Nat.le_refl 16) = exactDotK 16 a b := rfl
    rw [heq] at h16
    exact ⟨by omega, by omega, h16.2.2.1, h16.2.2.2.2.1, h16.2.2.2.2.2, hmain.2⟩
  · intro a b ha hb
    have hmain := single_limb_guard_accumulator_fit (K := 64) (by decide) a b ha hb
    have h64 := hmain.1 64 (Nat.le_refl 64)
    have heq : partialDot a b 64 (Nat.le_refl 64) = exactDotK 64 a b := rfl
    rw [heq] at h64
    exact ⟨by omega, by omega, h64.2.2.1, h64.2.2.2.2.1, h64.2.2.2.2.2, hmain.2⟩
  · intro d hd
    have h0 := hd ⟨0, by omega⟩; have h1 := hd ⟨1, by omega⟩
    have h2 := hd ⟨2, by omega⟩; have h3 := hd ⟨3, by omega⟩
    have h4 := hd ⟨4, by omega⟩; have h5 := hd ⟨5, by omega⟩
    have h6 := hd ⟨6, by omega⟩; have h7 := hd ⟨7, by omega⟩
    have h8 := hd ⟨8, by omega⟩; have h9 := hd ⟨9, by omega⟩
    have h10 := hd ⟨10, by omega⟩
    have hfp : FitsFP32HalfMantissa (diagConvSum11 d) := by
      unfold FitsFP32HalfMantissa diagConvSum11
      have hp23 : (2 ^ 23 : Int) = 8388608 := by decide
      omega
    have hg36 := (fitsFP32Half_implies_guard39_36 hfp).2
    refine ⟨?_, ?_, hfp, hg36, truncGuardWidth_exact hg36⟩
    · unfold diagConvSum11; omega
    · unfold diagConvSum11; omega

end ZKFieldOMMA
