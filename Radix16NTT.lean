/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init
import ZKFieldOMMA.PrimeFields
import ZKFieldOMMA.BalancedE2M1
import ZKFieldOMMA.AccumulatorFit

/-!
Exact Radix-16 NTT matrix-vector homomorphism soundness over `Z / p_M31 Z`
(`p_M31 = 2^31 - 1`, general `16 x 16` twiddle matrices plus Circle / `F_{p_M31}[i]`
primitive 16-th root DFT and inverse) and `Z / p_BB Z` (`p_BB = 2^31 - 2^27 + 1`,
general `16 x 16` twiddle matrices plus scalar primitive 16-th root NTT and inverse)
via 11-limb balanced `E2M1` matrix-vector dot products in `guardSpec39_36 = ⟨39, 36⟩`
followed by exact radix-8 recombination and bit-31 modular folding.
-/

namespace ZKFieldOMMA

/-- Explicit sum over `Fin 11`. -/
def sum11 (f : Fin 11 → Int) : Int :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩

/-- Explicit sum over `Fin 16`. -/
def sum16 (f : Fin 16 → Int) : Int :=
  f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ +
  f ⟨4, by omega⟩ + f ⟨5, by omega⟩ + f ⟨6, by omega⟩ + f ⟨7, by omega⟩ +
  f ⟨8, by omega⟩ + f ⟨9, by omega⟩ + f ⟨10, by omega⟩ + f ⟨11, by omega⟩ +
  f ⟨12, by omega⟩ + f ⟨13, by omega⟩ + f ⟨14, by omega⟩ + f ⟨15, by omega⟩

/-- Radix-8 limb weight `8^l`. -/
def pow8 (l : Fin 11) : Int :=
  (8 ^ l.val : Int)

private theorem reconstructBal8_eq_sum11 (d : LimbVec11) :
    reconstructBal8 d = sum11 (fun l => pow8 l * d l) := by
  unfold reconstructBal8 sum11 pow8
  dsimp only
  omega

private theorem sum11_congr {f g : Fin 11 → Int} (h : ∀ l : Fin 11, f l = g l) :
    sum11 f = sum11 g := by
  unfold sum11
  simp only [h]

private theorem sum16_congr {f g : Fin 16 → Int} (h : ∀ i : Fin 16, f i = g i) :
    sum16 f = sum16 g := by
  unfold sum16
  simp only [h]

private theorem sum16_add (f g : Fin 16 → Int) :
    sum16 (fun i => f i + g i) = sum16 f + sum16 g := by
  unfold sum16; dsimp only; omega

private theorem sum16_sub (f g : Fin 16 → Int) :
    sum16 (fun i => f i - g i) = sum16 f - sum16 g := by
  unfold sum16; dsimp only; omega

private theorem sum16_mul_left (c : Int) (f : Fin 16 → Int) :
    sum16 (fun i => c * f i) = c * sum16 f := by
  unfold sum16; dsimp only
  simp only [Int.mul_add]

private theorem sum16_mul_right (f : Fin 16 → Int) (c : Int) :
    sum16 (fun i => f i * c) = sum16 f * c := by
  unfold sum16; dsimp only
  simp only [Int.add_mul]

private theorem sum11_mul_left (c : Int) (f : Fin 11 → Int) :
    c * sum11 f = sum11 (fun l => c * f l) := by
  unfold sum11; dsimp only
  simp only [Int.mul_add]

private theorem sum11_mul_right (f : Fin 11 → Int) (c : Int) :
    sum11 f * c = sum11 (fun l => f l * c) := by
  unfold sum11; dsimp only
  simp only [Int.add_mul]

private theorem sum16_sum11_swap (F : Fin 16 → Fin 11 → Int) :
    sum16 (fun c => sum11 (fun l => F c l)) = sum11 (fun l => sum16 (fun c => F c l)) := by
  unfold sum16 sum11; dsimp only; omega

private theorem sum16_sum16_swap (F : Fin 16 → Fin 16 → Int) :
    sum16 (fun i => sum16 (fun j => F i j)) = sum16 (fun j => sum16 (fun i => F i j)) := by
  unfold sum16; dsimp only; omega

private theorem exactDotK_16_eq_sum16 (a b : Fin 16 → Int) :
    exactDotK 16 a b = sum16 (fun c => a c * b c) := by
  simp only [exactDotK, partialDot, sum16]
  omega

private theorem pow8_mul_pow8 (la lb : Fin 11) :
    pow8 la * pow8 lb = (8 ^ (la.val + lb.val) : Int) := by
  revert la lb
  decide

private theorem limb_term_reassoc (la lb : Fin 11) (x y : Int) :
    (pow8 la * x) * (pow8 lb * y) = (8 ^ (la.val + lb.val) : Int) * (x * y) := by
  have h1 : (pow8 la * x) * (pow8 lb * y) = (pow8 la * pow8 lb) * (x * y) := by ac_rfl
  rw [h1, pow8_mul_pow8]

/-- Lowered `16 x 16` balanced-`E2M1` limb matrix-vector accumulator before modular folding:
    decomposes every matrix entry `W r c` and vector entry `x c` into 11 canonical
    balanced radix-8 `E2M1` limbs, evaluates all `11 x 11` length-16 dot products
    inside `guardSpec39_36 = ⟨39, 36⟩`, and recombines by `8^(la + lb)`. -/
def loweredLimbMatVec16 (spec : GuardBitSpec)
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int) (r : Fin 16) : Int :=
  sum11 (fun la =>
    sum11 (fun lb =>
      (8 ^ (la.val + lb.val) : Int) *
        evalGuardDotAcc spec 16
          (fun c => decompBal8 (W r c) la)
          (fun c => decompBal8 (x c) lb) 0))

/-- Exact integer equality between the lowered `11 x 11` balanced-`E2M1` guard-bit
    limb matrix-vector product and the exact `16 x 16` integer matrix-vector product. -/
theorem loweredLimbMatVec16_eq_exact
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int)
    (hW : ∀ r c : Fin 16, minBal8_11 ≤ W r c ∧ W r c ≤ maxBal8_11)
    (hx : ∀ c : Fin 16, minBal8_11 ≤ x c ∧ x c ≤ maxBal8_11)
    (r : Fin 16) :
    loweredLimbMatVec16 guardSpec39_36 W x r = sum16 (fun c => W r c * x c) := by
  have hbij := bal8_11limb_unique_bijection
  have hdot_eq : ∀ la lb : Fin 11,
      evalGuardDotAcc guardSpec39_36 16
        (fun c => decompBal8 (W r c) la)
        (fun c => decompBal8 (x c) lb) 0 =
      sum16 (fun c => decompBal8 (W r c) la * decompBal8 (x c) lb) := by
    intro la lb
    have ha : ∀ c : Fin 16, IsSymBal8 (decompBal8 (W r c) la) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (W r c) la)).1
    have hb : ∀ c : Fin 16, IsSymBal8 (decompBal8 (x c) lb) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (x c) lb)).1
    have hk := (k16_and_k64_limb_accumulator_exact.1 _ _ ha hb).2.2.2.2.2
    rw [hk, exactDotK_16_eq_sum16]
  unfold loweredLimbMatVec16
  have hstep1 :
      sum11 (fun la => sum11 (fun lb =>
        (8 ^ (la.val + lb.val) : Int) *
          evalGuardDotAcc guardSpec39_36 16
            (fun c => decompBal8 (W r c) la)
            (fun c => decompBal8 (x c) lb) 0)) =
      sum11 (fun la => sum11 (fun lb =>
        sum16 (fun c => (pow8 la * decompBal8 (W r c) la) * (pow8 lb * decompBal8 (x c) lb)))) := by
    apply sum11_congr; intro la
    apply sum11_congr; intro lb
    rw [hdot_eq la lb, ← sum16_mul_left]
    apply sum16_congr; intro c
    exact (limb_term_reassoc la lb _ _).symm
  rw [hstep1]
  have hswap1 :
      sum11 (fun la => sum11 (fun lb =>
        sum16 (fun c => (pow8 la * decompBal8 (W r c) la) * (pow8 lb * decompBal8 (x c) lb)))) =
      sum11 (fun la => sum16 (fun c =>
        sum11 (fun lb => (pow8 la * decompBal8 (W r c) la) * (pow8 lb * decompBal8 (x c) lb)))) := by
    apply sum11_congr; intro la
    exact (sum16_sum11_swap _).symm
  rw [hswap1, ← sum16_sum11_swap]
  apply sum16_congr; intro c
  have hfact :
      sum11 (fun la => sum11 (fun lb =>
        (pow8 la * decompBal8 (W r c) la) * (pow8 lb * decompBal8 (x c) lb))) =
      sum11 (fun la => pow8 la * decompBal8 (W r c) la) *
      sum11 (fun lb => pow8 lb * decompBal8 (x c) lb) := by
    rw [sum11_mul_right]
    apply sum11_congr; intro la
    rw [sum11_mul_left]
  rw [hfact, ← reconstructBal8_eq_sum11, ← reconstructBal8_eq_sum11]
  rw [(hbij.2.1 (W r c) (hW r c)).2, (hbij.2.1 (x c) (hx c)).2]

/-- Lowered Mersenne-31 `16 x 16` matrix-vector product via balanced `E2M1` limbs and
    exact bit-31 Mersenne folding. -/
def m31LoweredMatVec16 (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int) (r : Fin 16) : Int :=
  foldM31Canon (loweredLimbMatVec16 guardSpec39_36 W x r)

/-- Lowered BabyBear `16 x 16` matrix-vector product via balanced `E2M1` limbs and
    exact `2^31 ≡ 2^27 - 1` BabyBear folding. -/
def babybearLoweredMatVec16 (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int) (r : Fin 16) : Int :=
  foldBBCanon (loweredLimbMatVec16 guardSpec39_36 W x r)

/-- **Exact Mersenne-31 Radix-16 NTT / Modular Matrix-Vector Homomorphism Soundness:**
    For every `16 x 16` modular matrix `W` and every input vector `x` with entries in
    `[-p_M31, p_M31]` (including `[0, p_M31 - 1]`), every balanced radix-8 limb encodes
    losslessly in OCP `E2M1` with zero `±5` and zero nibble-7, every length-16 limb dot
    product fits in `[-256, 256] ⊂ [-2^23, 2^23]` inside `guardSpec39_36 = ⟨39, 36⟩`
    with zero rounding loss, and `m31LoweredMatVec16 W x r` produces the exact
    `Z / p_M31 Z` residue in `[0, p_M31 - 1]`. -/
theorem m31_radix16_ntt_exact
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int)
    (hW : ∀ r c : Fin 16, -pM31Int ≤ W r c ∧ W r c ≤ pM31Int)
    (hx : ∀ c : Fin 16, -pM31Int ≤ x c ∧ x c ≤ pM31Int) :
    (∀ r c : Fin 16, ∀ l : Fin 11,
      Dyadic.equiv (e2m1FP (encodeE2M1 (decompBal8 (W r c) l))) ⟨decompBal8 (W r c) l, 0⟩ ∧
      ¬ isNibble7 (encodeE2M1 (decompBal8 (W r c) l))) ∧
    (∀ c : Fin 16, ∀ l : Fin 11,
      Dyadic.equiv (e2m1FP (encodeE2M1 (decompBal8 (x c) l))) ⟨decompBal8 (x c) l, 0⟩ ∧
      ¬ isNibble7 (encodeE2M1 (decompBal8 (x c) l))) ∧
    (∀ r : Fin 16, ∀ la lb : Fin 11,
      let d := exactDotK 16 (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb);
      -256 ≤ d ∧ d ≤ 256 ∧ FitsFP32HalfMantissa d ∧
      evalGuardDotAcc guardSpec39_36 16
        (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb) 0 = d) ∧
    (∀ r : Fin 16,
      m31LoweredMatVec16 W x r = (sum16 (fun c => W r c * x c)) % pM31Int ∧
      0 ≤ m31LoweredMatVec16 W x r ∧
      m31LoweredMatVec16 W x r < pM31Int) := by
  have hW_bal : ∀ r c : Fin 16, minBal8_11 ≤ W r c ∧ W r c ≤ maxBal8_11 := by
    intro r c; have h := hW r c; unfold minBal8_11 maxBal8_11; unfold pM31Int at h; omega
  have hx_bal : ∀ c : Fin 16, minBal8_11 ≤ x c ∧ x c ≤ maxBal8_11 := by
    intro c; have h := hx c; unfold minBal8_11 maxBal8_11; unfold pM31Int at h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c l
    have hrep := (m31_and_babybear_bal8_unique_rep (W r c) (hW r c)).2.2.1 l
    exact ⟨hrep.1, hrep.2.1⟩
  · intro c l
    have hrep := (m31_and_babybear_bal8_unique_rep (x c) (hx c)).2.2.1 l
    exact ⟨hrep.1, hrep.2.1⟩
  · intro r la lb
    have ha : ∀ c : Fin 16, IsSymBal8 (decompBal8 (W r c) la) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (W r c) la)).1
    have hb : ∀ c : Fin 16, IsSymBal8 (decompBal8 (x c) lb) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (x c) lb)).1
    have hk := k16_and_k64_limb_accumulator_exact.1 _ _ ha hb
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.2⟩
  · intro r
    unfold m31LoweredMatVec16
    rw [loweredLimbMatVec16_eq_exact W x hW_bal hx_bal r]
    exact foldM31Canon_exact (sum16 (fun c => W r c * x c))

/-! ### Explicit BabyBear Scalar Primitive 16-th Root Radix-16 NTT & Inverse -/

/-- Bounded modular exponentiation `(base ^ exp) % modulus` over `Int`. -/
def modPowInt (base : Int) (exp : Nat) (modulus : Int) : Int :=
  match exp with
  | 0 => 1 % modulus
  | n + 1 => (base * modPowInt base n modulus) % modulus

/-- Canonical primitive order-16 multiplicative root in `(Z / p_BB Z)^×`: `31^((p_BB - 1)/16) mod p_BB`. -/
def omegaBB : Int := 196396260

/-- Multiplicative inverse of `16` modulo `p_BB`: `16 * 1887436801 ≡ 1 (mod p_BB)`. -/
def inv16BB : Int := 1887436801

/-- Explicit `16 x 16` BabyBear forward Radix-16 NTT twiddle matrix `ω_BB^(r * c) mod p_BB`. -/
def nttMatBB (r c : Fin 16) : Int :=
  modPowInt omegaBB ((r.val * c.val) % 16) pBBInt

/-- Explicit `16 x 16` BabyBear inverse Radix-16 NTT twiddle matrix `16⁻¹ * ω_BB^(-r * c) mod p_BB`. -/
def inttMatBB (r c : Fin 16) : Int :=
  (inv16BB * modPowInt omegaBB ((16 - (r.val * c.val) % 16) % 16) pBBInt) % pBBInt

/-- Exact order-16 primitivity and orthogonality `inttMatBB * nttMatBB ≡ I_16 (mod p_BB)`. -/
theorem babybear_primitive_root16_and_orthogonality :
    modPowInt omegaBB 8 pBBInt = pBBInt - 1 ∧
    modPowInt omegaBB 16 pBBInt = 1 ∧
    (16 * inv16BB) % pBBInt = 1 ∧
    (∀ r c : Fin 16, 0 ≤ nttMatBB r c ∧ nttMatBB r c < pBBInt ∧
      0 ≤ inttMatBB r c ∧ inttMatBB r c < pBBInt) ∧
    (∀ i j : Fin 16,
      (sum16 (fun k => inttMatBB i k * nttMatBB k j)) % pBBInt =
        if i = j then 1 else 0) := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · intro r c; revert r c; decide
  · intro i j; revert i j; decide

private theorem mod_mul_sum16_congr (p : Int) (f g : Fin 16 → Int)
    (hfg : ∀ k : Fin 16, f k % p = g k % p) :
    (sum16 f) % p = (sum16 g) % p := by
  unfold sum16
  have h0 := hfg ⟨0, by omega⟩; have h1 := hfg ⟨1, by omega⟩
  have h2 := hfg ⟨2, by omega⟩; have h3 := hfg ⟨3, by omega⟩
  have h4 := hfg ⟨4, by omega⟩; have h5 := hfg ⟨5, by omega⟩
  have h6 := hfg ⟨6, by omega⟩; have h7 := hfg ⟨7, by omega⟩
  have h8 := hfg ⟨8, by omega⟩; have h9 := hfg ⟨9, by omega⟩
  have h10 := hfg ⟨10, by omega⟩; have h11 := hfg ⟨11, by omega⟩
  have h12 := hfg ⟨12, by omega⟩; have h13 := hfg ⟨13, by omega⟩
  have h14 := hfg ⟨14, by omega⟩; have h15 := hfg ⟨15, by omega⟩
  have step : ∀ a b c d : Int, a % p = c % p → b % p = d % p → (a + b) % p = (c + d) % p := by
    intro a b c d hac hbd
    rw [Int.add_emod, hac, hbd, ← Int.add_emod]
  exact step _ _ _ _
    (step _ _ _ _
      (step _ _ _ _
        (step _ _ _ _
          (step _ _ _ _
            (step _ _ _ _
              (step _ _ _ _
                (step _ _ _ _
                  (step _ _ _ _
                    (step _ _ _ _
                      (step _ _ _ _
                        (step _ _ _ _
                          (step _ _ _ _
                            (step _ _ _ _
                              (step _ _ _ _ h0 h1) h2) h3) h4) h5) h6) h7) h8) h9) h10) h11) h12) h13) h14) h15

private theorem sum16_delta_select (i : Fin 16) (x : Fin 16 → Int) :
    sum16 (fun j => (if i = j then (1 : Int) else 0) * x j) = x i := by
  unfold sum16
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | _ + 16 => omega

/-- **Exact BabyBear Radix-16 NTT Matrix-Vector Homomorphism & Inverse Round-Trip Soundness:**
    1. For ANY `16 x 16` matrix `W` and input vector `x` in `[-p_BB, p_BB]`,
       `babybearLoweredMatVec16 W x r` produces the exact `Z / p_BB Z` output in `[0, p_BB - 1]`
       with all limb dot products in `[-256, 256] ⊂ [-2^23, 2^23]` and zero nibble-7 `E2M1` digits.
    2. Instantiated to `nttMatBB` and `inttMatBB`, for EVERY canonical input vector
       `x : Fin 16 → Int` (`0 ≤ x c < p_BB`), applying the lowered balanced-`E2M1` forward
       Radix-16 NTT followed by the lowered balanced-`E2M1` inverse Radix-16 NTT recovers `x`
       identically (`intt(ntt(x)) = x`). -/
theorem babybear_radix16_ntt_exact
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int)
    (hW : ∀ r c : Fin 16, -pBBInt ≤ W r c ∧ W r c ≤ pBBInt)
    (hx : ∀ c : Fin 16, -pBBInt ≤ x c ∧ x c ≤ pBBInt) :
    (∀ r c : Fin 16, ∀ l : Fin 11,
      Dyadic.equiv (e2m1FP (encodeE2M1 (decompBal8 (W r c) l))) ⟨decompBal8 (W r c) l, 0⟩ ∧
      ¬ isNibble7 (encodeE2M1 (decompBal8 (W r c) l))) ∧
    (∀ r : Fin 16, ∀ la lb : Fin 11,
      let d := exactDotK 16 (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb);
      -256 ≤ d ∧ d ≤ 256 ∧ FitsFP32HalfMantissa d ∧
      evalGuardDotAcc guardSpec39_36 16
        (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb) 0 = d) ∧
    (∀ r : Fin 16,
      babybearLoweredMatVec16 W x r = (sum16 (fun c => W r c * x c)) % pBBInt ∧
      0 ≤ babybearLoweredMatVec16 W x r ∧
      babybearLoweredMatVec16 W x r < pBBInt) ∧
    ((∀ c : Fin 16, 0 ≤ x c ∧ x c < pBBInt) →
      ∀ i : Fin 16,
        babybearLoweredMatVec16 inttMatBB (babybearLoweredMatVec16 nttMatBB x) i = x i) := by
  have hW_bal : ∀ r c : Fin 16, minBal8_11 ≤ W r c ∧ W r c ≤ maxBal8_11 := by
    intro r c; have h := hW r c; unfold minBal8_11 maxBal8_11; unfold pBBInt at h; omega
  have hx_bal : ∀ c : Fin 16, minBal8_11 ≤ x c ∧ x c ≤ maxBal8_11 := by
    intro c; have h := hx c; unfold minBal8_11 maxBal8_11; unfold pBBInt at h; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c l
    have hm := babybear_residue_in_m31_sym_range (W r c) (hW r c)
    have hrep := (m31_and_babybear_bal8_unique_rep (W r c) hm).2.2.1 l
    exact ⟨hrep.1, hrep.2.1⟩
  · intro r la lb
    have ha : ∀ c : Fin 16, IsSymBal8 (decompBal8 (W r c) la) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (W r c) la)).1
    have hb : ∀ c : Fin 16, IsSymBal8 (decompBal8 (x c) lb) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (x c) lb)).1
    have hk := k16_and_k64_limb_accumulator_exact.1 _ _ ha hb
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.2.2⟩
  · intro r
    unfold babybearLoweredMatVec16
    rw [loweredLimbMatVec16_eq_exact W x hW_bal hx_bal r]
    exact foldBBCanon_exact (sum16 (fun c => W r c * x c))
  · intro hx_canon i
    have horth := babybear_primitive_root16_and_orthogonality
    let y := babybearLoweredMatVec16 nttMatBB x
    have hntt_bal : ∀ r c : Fin 16, minBal8_11 ≤ nttMatBB r c ∧ nttMatBB r c ≤ maxBal8_11 := by
      intro r c; have h := horth.2.2.2.1 r c; unfold minBal8_11 maxBal8_11; unfold pBBInt at h; omega
    have hintt_bal : ∀ r c : Fin 16, minBal8_11 ≤ inttMatBB r c ∧ inttMatBB r c ≤ maxBal8_11 := by
      intro r c; have h := horth.2.2.2.1 r c; unfold minBal8_11 maxBal8_11; unfold pBBInt at h; omega
    have hy_exact : ∀ k : Fin 16,
        y k = (sum16 (fun j => nttMatBB k j * x j)) % pBBInt ∧ 0 ≤ y k ∧ y k < pBBInt := by
      intro k
      unfold y babybearLoweredMatVec16
      rw [loweredLimbMatVec16_eq_exact nttMatBB x hntt_bal hx_bal k]
      exact foldBBCanon_exact _
    have hy_bal : ∀ k : Fin 16, minBal8_11 ≤ y k ∧ y k ≤ maxBal8_11 := by
      intro k; have h := hy_exact k; unfold minBal8_11 maxBal8_11; unfold pBBInt at h; omega
    change foldBBCanon (loweredLimbMatVec16 guardSpec39_36 inttMatBB y i) = x i
    rw [loweredLimbMatVec16_eq_exact inttMatBB y hintt_bal hy_bal i]
    rw [(foldBBCanon_exact _).1]
    have hmod1 :
        (sum16 (fun k => inttMatBB i k * y k)) % pBBInt =
        (sum16 (fun k => inttMatBB i k * sum16 (fun j => nttMatBB k j * x j))) % pBBInt := by
      apply mod_mul_sum16_congr
      intro k
      rw [Int.mul_emod, (hy_exact k).1, Int.emod_emod, ← Int.mul_emod]
    rw [hmod1]
    have hswap :
        sum16 (fun k => inttMatBB i k * sum16 (fun j => nttMatBB k j * x j)) =
        sum16 (fun j => sum16 (fun k => inttMatBB i k * nttMatBB k j) * x j) := by
      have h1 :
          sum16 (fun k => inttMatBB i k * sum16 (fun j => nttMatBB k j * x j)) =
          sum16 (fun k => sum16 (fun j => (inttMatBB i k * nttMatBB k j) * x j)) := by
        apply sum16_congr; intro k
        rw [← sum16_mul_left]
        apply sum16_congr; intro j; ac_rfl
      rw [h1, sum16_sum16_swap]
      apply sum16_congr; intro j
      rw [sum16_mul_right]
    rw [hswap]
    have hmod2 :
        (sum16 (fun j => sum16 (fun k => inttMatBB i k * nttMatBB k j) * x j)) % pBBInt =
        (sum16 (fun j => (if i = j then (1 : Int) else 0) * x j)) % pBBInt := by
      apply mod_mul_sum16_congr
      intro j
      rw [Int.mul_emod, horth.2.2.2.2 i j, Int.emod_eq_of_lt (hx_canon j).1 (hx_canon j).2]
    rw [hmod2, sum16_delta_select i x]
    exact Int.emod_eq_of_lt (hx_canon i).1 (hx_canon i).2

/-! ### Explicit Mersenne-31 Circle Group `S^1(F_{p_M31}) ⊂ F_{p_M31}[i]` Radix-16 DFT -/

/-- Complex multiplication modulo `p_M31` in `F_{p_M31}[i] / (i^2 + 1)`. -/
def cMulM31 (a b : Int × Int) : Int × Int :=
  ((a.1 * b.1 - a.2 * b.2) % pM31Int, (a.1 * b.2 + a.2 * b.1) % pM31Int)

/-- Complex exponentiation modulo `p_M31`. -/
def cPowM31 (z : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => cMulM31 z (cPowM31 z n)

/-- Canonical primitive order-16 Circle-group root on `u^2 + v^2 ≡ 1 (mod p_M31)`. -/
def zetaM31 : Int × Int := (1556715293, 978592373)

/-- Multiplicative inverse of `16` modulo `p_M31`: `16 * 134217728 = 2^31 ≡ 1 (mod p_M31)`. -/
def inv16M31 : Int := 134217728

/-- Real and imaginary `16 x 16` Mersenne-31 Circle Radix-16 twiddle matrices. -/
def nttReM31 (r c : Fin 16) : Int := (cPowM31 zetaM31 ((r.val * c.val) % 16)).1
def nttImM31 (r c : Fin 16) : Int := (cPowM31 zetaM31 ((r.val * c.val) % 16)).2

/-- Lowered complex `16 x 16` Mersenne-31 Circle Radix-16 DFT via four balanced-`E2M1`
    `16 x 16` limb matmuls and bit-31 Mersenne folding. -/
def m31CircleRadix16Lowered (xRe xIm : Fin 16 → Int) (r : Fin 16) : Int × Int :=
  let re := foldM31Canon
    (m31LoweredMatVec16 nttReM31 xRe r - m31LoweredMatVec16 nttImM31 xIm r)
  let im := foldM31Canon
    (m31LoweredMatVec16 nttReM31 xIm r + m31LoweredMatVec16 nttImM31 xRe r)
  (re, im)

/-- Exact Mersenne-31 Circle Group order-16 primitivity (contrasted with scalar
    `gcd(16, p_M31 - 1) = 2`) and exact lowered balanced-`E2M1` complex Radix-16 DFT
    equivalence over `F_{p_M31}[i]` for all inputs `(xRe, xIm)` in `[-p_M31, p_M31]^16`. -/
theorem m31_circle_radix16_dft_exact
    (xRe xIm : Fin 16 → Int)
    (hRe : ∀ c : Fin 16, -pM31Int ≤ xRe c ∧ xRe c ≤ pM31Int)
    (hIm : ∀ c : Fin 16, -pM31Int ≤ xIm c ∧ xIm c ≤ pM31Int) :
    Nat.gcd 16 (pM31 - 1) = 2 ∧
    (pM31 + 1) % 16 = 0 ∧
    (zetaM31.1 * zetaM31.1 + zetaM31.2 * zetaM31.2) % pM31Int = 1 ∧
    cPowM31 zetaM31 8 = (pM31Int - 1, 0) ∧
    cPowM31 zetaM31 16 = (1, 0) ∧
    (16 * inv16M31) % pM31Int = 1 ∧
    (∀ r : Fin 16,
      (m31CircleRadix16Lowered xRe xIm r).1 =
        (sum16 (fun c => nttReM31 r c * xRe c - nttImM31 r c * xIm c)) % pM31Int ∧
      (m31CircleRadix16Lowered xRe xIm r).2 =
        (sum16 (fun c => nttReM31 r c * xIm c + nttImM31 r c * xRe c)) % pM31Int) := by
  have hWRe : ∀ r c : Fin 16, -pM31Int ≤ nttReM31 r c ∧ nttReM31 r c ≤ pM31Int := by
    intro r c; revert r c; decide
  have hWIm : ∀ r c : Fin 16, -pM31Int ≤ nttImM31 r c ∧ nttImM31 r c ≤ pM31Int := by
    intro r c; revert r c; decide
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro r
  have e1 := ((m31_radix16_ntt_exact nttReM31 xRe hWRe hRe).2.2.2 r).1
  have e2 := ((m31_radix16_ntt_exact nttImM31 xIm hWIm hIm).2.2.2 r).1
  have e3 := ((m31_radix16_ntt_exact nttReM31 xIm hWRe hIm).2.2.2 r).1
  have e4 := ((m31_radix16_ntt_exact nttImM31 xRe hWIm hRe).2.2.2 r).1
  unfold m31CircleRadix16Lowered
  dsimp only
  rw [(foldM31Canon_exact _).1, (foldM31Canon_exact _).1, e1, e2, e3, e4]
  rw [← Int.sub_emod, ← sum16_sub, ← Int.add_emod, ← sum16_add]
  exact ⟨rfl, rfl⟩

end ZKFieldOMMA
