/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init
import ZKFieldOMMA.PrimeFields

/-!
Exact OCP `E2M1` dyadic representation of signed balanced radix-8 digits
`{-4, -3, -2, -1, 0, 1, 2, 3, 4}` (zero `±5`, zero magnitude-nibble 7) and
unique 11-limb (`ceil(31 / 3) = 11`) decomposition and reconstruction over
`[-4908534052, 3681400539]`, covering `[0, p - 1]` and symmetric `[-p, p]`
residues for both Mersenne-31 and BabyBear.
-/

namespace ZKFieldOMMA

/-- Exact dyadic rational `num * 2^(-negExp)`. -/
structure Dyadic where
  num : Int
  negExp : Nat
  deriving Repr, DecidableEq

namespace Dyadic

/-- Exact rational equality `a.num * 2^b.negExp = b.num * 2^a.negExp`. -/
def equiv (a b : Dyadic) : Prop :=
  a.num * ((2 ^ b.negExp : Nat) : Int) = b.num * ((2 ^ a.negExp : Nat) : Int)

end Dyadic

/-- Exact dyadic rational value of a 4-bit OCP `E2M1` code `c : Fin 16`. -/
def e2m1FP (c : Fin 16) : Dyadic :=
  let s : Int := if c.val / 8 = 1 then -1 else 1
  let e : Nat := (c.val / 2) % 4
  let m : Nat := c.val % 2
  match e with
  | 0 => ⟨s * m, 1⟩
  | 1 => ⟨s * (2 + m), 1⟩
  | 2 => ⟨s * (2 + m), 0⟩
  | _ => ⟨s * (2 * (2 + m)), 0⟩

/-- Magnitude nibble 7 (`0x7 = +6.0` or `0xF = -6.0`). -/
def isNibble7 (c : Fin 16) : Prop :=
  c.val % 8 = 7

/-- Negative zero nibble (`0x8 = -0.0`). -/
def isNegZeroNib (c : Fin 16) : Prop :=
  c.val = 8

/-- Symmetric balanced radix-8 digit predicate `d ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}`. -/
def IsSymBal8 (d : Int) : Prop :=
  -4 ≤ d ∧ d ≤ 4

/-- Canonical non-redundant 8-element balanced radix-8 digit predicate
    `d ∈ {-4, -3, -2, -1, 0, 1, 2, 3}`. -/
def IsCanonBal8 (d : Int) : Prop :=
  -4 ≤ d ∧ d ≤ 3

theorem canonBal8_implies_symBal8 {d : Int} (h : IsCanonBal8 d) :
    IsSymBal8 d ∧ IsSymBal8 (-d) := by
  unfold IsCanonBal8 IsSymBal8 at *
  omega

/-- Closed-form encoder from integer values in `{-6, -4, -3, -2, -1, 0, 1, 2, 3, 4, 6}`
    to 4-bit OCP `E2M1` codes (`Fin 16`). -/
def encodeE2M1 (d : Int) : Fin 16 :=
  if d = 0 then ⟨0, by decide⟩
  else if d = 1 then ⟨2, by decide⟩
  else if d = 2 then ⟨4, by decide⟩
  else if d = 3 then ⟨5, by decide⟩
  else if d = 4 then ⟨6, by decide⟩
  else if d = 6 then ⟨7, by decide⟩
  else if d = -1 then ⟨10, by decide⟩
  else if d = -2 then ⟨12, by decide⟩
  else if d = -3 then ⟨13, by decide⟩
  else if d = -4 then ⟨14, by decide⟩
  else if d = -6 then ⟨15, by decide⟩
  else ⟨0, by decide⟩

/-- Every signed digit `d ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}` encodes losslessly
    to OCP `E2M1` with zero magnitude-nibble 7 and zero `-0` code. -/
theorem e2m1_bal8_exact_zero_nibble7 (d : Int) (hd : IsSymBal8 d) :
    Dyadic.equiv (e2m1FP (encodeE2M1 d)) ⟨d, 0⟩ ∧
    ¬ isNibble7 (encodeE2M1 d) ∧
    ¬ isNegZeroNib (encodeE2M1 d) := by
  unfold IsSymBal8 at hd
  have hcases :
      d = -4 ∨ d = -3 ∨ d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold Dyadic.equiv e2m1FP encodeE2M1 isNibble7 isNegZeroNib; decide)

/-- Neither `+5` nor `-5` is representable by any 4-bit OCP `E2M1` code. -/
theorem e2m1_no_five :
    ∀ c : Fin 16, ¬ Dyadic.equiv (e2m1FP c) ⟨5, 0⟩ ∧ ¬ Dyadic.equiv (e2m1FP c) ⟨-5, 0⟩ := by
  unfold Dyadic.equiv e2m1FP
  decide

/-! ### Exact 11-Limb (`ceil(31 / 3) = 11`) Balanced Radix-8 Bijection -/

/-- An 11-limb signed digit vector (`ceil(31 / 3) = 11`). -/
abbrev LimbVec11 := Fin 11 → Int

/-- Minimum integer uniquely representable by 11 canonical `[-4, 3]` radix-8 limbs:
    `-4 * (8^11 - 1) / 7 = -4908534052`. -/
def minBal8_11 : Int := -4908534052

/-- Maximum integer uniquely representable by 11 canonical `[-4, 3]` radix-8 limbs:
    `3 * (8^11 - 1) / 7 = 3681400539`. -/
def maxBal8_11 : Int := 3681400539

/-- Single-limb balanced radix-8 digit extraction in `[-4, 3]`. -/
def bal8StepDigit (r : Int) : Int :=
  ((r + 4) % 8) - 4

/-- Single-limb balanced radix-8 carry extraction. -/
def bal8StepCarry (r : Int) : Int :=
  (r + 4) / 8

theorem bal8Step_eq (r : Int) :
    bal8StepDigit r + 8 * bal8StepCarry r = r ∧ IsCanonBal8 (bal8StepDigit r) := by
  unfold bal8StepDigit bal8StepCarry IsCanonBal8
  omega

/-- Iterated carry after `l` balanced radix-8 steps. -/
def bal8CarryAt (x : Int) : Nat → Int
  | 0 => x
  | l + 1 => bal8StepCarry (bal8CarryAt x l)

/-- Explicit 11-limb canonical balanced radix-8 decomposition. -/
def decompBal8 (x : Int) (l : Fin 11) : Int :=
  bal8StepDigit (bal8CarryAt x l.val)

/-- Exact radix-8 positional reconstruction `∑_{l=0}^{10} d_l * 8^l`. -/
def reconstructBal8 (d : LimbVec11) : Int :=
  d ⟨0, by omega⟩ +
  8 * d ⟨1, by omega⟩ +
  64 * d ⟨2, by omega⟩ +
  512 * d ⟨3, by omega⟩ +
  4096 * d ⟨4, by omega⟩ +
  32768 * d ⟨5, by omega⟩ +
  262144 * d ⟨6, by omega⟩ +
  2097152 * d ⟨7, by omega⟩ +
  16777216 * d ⟨8, by omega⟩ +
  134217728 * d ⟨9, by omega⟩ +
  1073741824 * d ⟨10, by omega⟩

theorem reconstructBal8_add (d1 d2 : LimbVec11) :
    reconstructBal8 (fun l => d1 l + d2 l) = reconstructBal8 d1 + reconstructBal8 d2 := by
  unfold reconstructBal8
  dsimp only
  omega

theorem reconstructBal8_neg (d : LimbVec11) :
    reconstructBal8 (fun l => -d l) = -reconstructBal8 d := by
  unfold reconstructBal8
  dsimp only
  omega

theorem decompBal8_canon (x : Int) (l : Fin 11) :
    IsCanonBal8 (decompBal8 x l) :=
  (bal8Step_eq (bal8CarryAt x l.val)).2

theorem decompBal8_reconstruct_with_top_carry (x : Int) :
    reconstructBal8 (decompBal8 x) + 8589934592 * bal8CarryAt x 11 = x := by
  have s0 := (bal8Step_eq (bal8CarryAt x 0)).1
  have s1 := (bal8Step_eq (bal8CarryAt x 1)).1
  have s2 := (bal8Step_eq (bal8CarryAt x 2)).1
  have s3 := (bal8Step_eq (bal8CarryAt x 3)).1
  have s4 := (bal8Step_eq (bal8CarryAt x 4)).1
  have s5 := (bal8Step_eq (bal8CarryAt x 5)).1
  have s6 := (bal8Step_eq (bal8CarryAt x 6)).1
  have s7 := (bal8Step_eq (bal8CarryAt x 7)).1
  have s8 := (bal8Step_eq (bal8CarryAt x 8)).1
  have s9 := (bal8Step_eq (bal8CarryAt x 9)).1
  have s10 := (bal8Step_eq (bal8CarryAt x 10)).1
  unfold reconstructBal8 decompBal8
  dsimp only [bal8CarryAt] at s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 ⊢
  omega

theorem bal8CarryAt_11_eq_zero (x : Int) (hx : minBal8_11 ≤ x ∧ x ≤ maxBal8_11) :
    bal8CarryAt x 11 = 0 := by
  unfold minBal8_11 maxBal8_11 at hx
  dsimp only [bal8CarryAt, bal8StepCarry]
  omega

/-- Exact existence, range, OCP `E2M1` zero-nibble-7 validity, and strict uniqueness
    of 11-limb balanced radix-8 representations across `[minBal8_11, maxBal8_11]`. -/
theorem bal8_11limb_unique_bijection :
    (∀ d : LimbVec11, (∀ l : Fin 11, IsCanonBal8 (d l)) →
      minBal8_11 ≤ reconstructBal8 d ∧ reconstructBal8 d ≤ maxBal8_11 ∧
      (∀ l : Fin 11, Dyadic.equiv (e2m1FP (encodeE2M1 (d l))) ⟨d l, 0⟩ ∧
        ¬ isNibble7 (encodeE2M1 (d l)))) ∧
    (∀ x : Int, minBal8_11 ≤ x ∧ x ≤ maxBal8_11 →
      (∀ l : Fin 11, IsCanonBal8 (decompBal8 x l)) ∧
      reconstructBal8 (decompBal8 x) = x) ∧
    (∀ d1 d2 : LimbVec11,
      (∀ l : Fin 11, IsCanonBal8 (d1 l)) →
      (∀ l : Fin 11, IsCanonBal8 (d2 l)) →
      reconstructBal8 d1 = reconstructBal8 d2 →
      d1 = d2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd
    have h0 := hd ⟨0, by omega⟩; have h1 := hd ⟨1, by omega⟩
    have h2 := hd ⟨2, by omega⟩; have h3 := hd ⟨3, by omega⟩
    have h4 := hd ⟨4, by omega⟩; have h5 := hd ⟨5, by omega⟩
    have h6 := hd ⟨6, by omega⟩; have h7 := hd ⟨7, by omega⟩
    have h8 := hd ⟨8, by omega⟩; have h9 := hd ⟨9, by omega⟩
    have h10 := hd ⟨10, by omega⟩
    unfold IsCanonBal8 at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    refine ⟨?_, ?_, ?_⟩
    · unfold minBal8_11 reconstructBal8; omega
    · unfold maxBal8_11 reconstructBal8; omega
    · intro l
      have hsym := (canonBal8_implies_symBal8 (hd l)).1
      have he := e2m1_bal8_exact_zero_nibble7 (d l) hsym
      exact ⟨he.1, he.2.1⟩
  · intro x hx
    refine ⟨decompBal8_canon x, ?_⟩
    have htop := decompBal8_reconstruct_with_top_carry x
    have hc0 := bal8CarryAt_11_eq_zero x hx
    rw [hc0] at htop
    omega
  · intro d1 d2 hd1 hd2 heq
    funext l
    have a0 := hd1 ⟨0, by omega⟩; have b0 := hd2 ⟨0, by omega⟩
    have a1 := hd1 ⟨1, by omega⟩; have b1 := hd2 ⟨1, by omega⟩
    have a2 := hd1 ⟨2, by omega⟩; have b2 := hd2 ⟨2, by omega⟩
    have a3 := hd1 ⟨3, by omega⟩; have b3 := hd2 ⟨3, by omega⟩
    have a4 := hd1 ⟨4, by omega⟩; have b4 := hd2 ⟨4, by omega⟩
    have a5 := hd1 ⟨5, by omega⟩; have b5 := hd2 ⟨5, by omega⟩
    have a6 := hd1 ⟨6, by omega⟩; have b6 := hd2 ⟨6, by omega⟩
    have a7 := hd1 ⟨7, by omega⟩; have b7 := hd2 ⟨7, by omega⟩
    have a8 := hd1 ⟨8, by omega⟩; have b8 := hd2 ⟨8, by omega⟩
    have a9 := hd1 ⟨9, by omega⟩; have b9 := hd2 ⟨9, by omega⟩
    have a10 := hd1 ⟨10, by omega⟩; have b10 := hd2 ⟨10, by omega⟩
    unfold IsCanonBal8 at a0 b0 a1 b1 a2 b2 a3 b3 a4 b4 a5 b5 a6 b6 a7 b7 a8 b8 a9 b9 a10 b10
    unfold reconstructBal8 at heq
    rcases l with ⟨v, hv⟩
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => omega
    | _ + 11 => omega

/-- Every canonical `[0, p - 1]` and symmetric `[-p, p]` Mersenne-31 and BabyBear
    residue admits a unique 11-limb balanced radix-8 representation in `[-4, 3]^11`
    with exact zero-nibble-7 OCP `E2M1` encoding on every limb and negated limb. -/
theorem m31_and_babybear_bal8_unique_rep (x : Int)
    (hx : -pM31Int ≤ x ∧ x ≤ pM31Int) :
    (∀ l : Fin 11, IsCanonBal8 (decompBal8 x l)) ∧
    reconstructBal8 (decompBal8 x) = x ∧
    (∀ l : Fin 11,
      Dyadic.equiv (e2m1FP (encodeE2M1 (decompBal8 x l))) ⟨decompBal8 x l, 0⟩ ∧
      ¬ isNibble7 (encodeE2M1 (decompBal8 x l)) ∧
      Dyadic.equiv (e2m1FP (encodeE2M1 (-decompBal8 x l))) ⟨-decompBal8 x l, 0⟩ ∧
      ¬ isNibble7 (encodeE2M1 (-decompBal8 x l))) ∧
    (∀ d : LimbVec11, (∀ l : Fin 11, IsCanonBal8 (d l)) → reconstructBal8 d = x →
      d = decompBal8 x) := by
  have hrange : minBal8_11 ≤ x ∧ x ≤ maxBal8_11 := by
    unfold minBal8_11 maxBal8_11; unfold pM31Int at hx; omega
  have hbij := bal8_11limb_unique_bijection
  have hex := hbij.2.1 x hrange
  refine ⟨hex.1, hex.2, ?_, ?_⟩
  · intro l
    have hsym := canonBal8_implies_symBal8 (hex.1 l)
    have hp := e2m1_bal8_exact_zero_nibble7 (decompBal8 x l) hsym.1
    have hn := e2m1_bal8_exact_zero_nibble7 (-decompBal8 x l) hsym.2
    exact ⟨hp.1, hp.2.1, hn.1, hn.2.1⟩
  · intro d hd hrec
    exact hbij.2.2 d (decompBal8 x) hd hex.1 (Eq.trans hrec hex.2.symm)

theorem babybear_residue_in_m31_sym_range (x : Int)
    (hx : -pBBInt ≤ x ∧ x ≤ pBBInt) :
    -pM31Int ≤ x ∧ x ≤ pM31Int := by
  unfold pBBInt pM31Int at *
  omega

end ZKFieldOMMA
