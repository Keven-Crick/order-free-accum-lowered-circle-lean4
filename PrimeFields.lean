/-
Copyright (c) 2026 Keven Crick.
Licensed under the Apache-2.0 License.
-/
import Init

/-!
Exact Mersenne-31 (`p_M31 = 2^31 - 1 = 2147483647`) and BabyBear
(`p_BB = 2^31 - 2^27 + 1 = 2013265921`) primality proofs and modular bit-31
folding identities in pure `Init`.
-/

namespace ZKFieldOMMA

/-- Mersenne-31 prime modulus `2^31 - 1 = 2147483647` as `Nat`. -/
def pM31 : Nat := 2 ^ 31 - 1

/-- Mersenne-31 prime modulus `2^31 - 1 = 2147483647` as `Int`. -/
def pM31Int : Int := 2147483647

/-- BabyBear prime modulus `2^31 - 2^27 + 1 = 2013265921` as `Nat`. -/
def pBB : Nat := 2 ^ 31 - 2 ^ 27 + 1

/-- BabyBear prime modulus `2^31 - 2^27 + 1 = 2013265921` as `Int`. -/
def pBBInt : Int := 2013265921

theorem pM31_val : pM31 = 2147483647 := by decide
theorem pBB_val : pBB = 2013265921 := by decide
theorem pM31Int_eq : pM31Int = (pM31 : Int) := by decide
theorem pBBInt_eq : pBBInt = (pBB : Int) := by decide

/-- Exact elementary primality predicate on `Nat`. -/
def IsPrimeNat (p : Nat) : Prop :=
  1 < p ∧ ∀ d : Nat, 1 < d → d < p → p % d ≠ 0

/-- Depth-`d` binary check that `n` has no divisor of the form `6 * k + 5` or `6 * k + 7`
    for `k ∈ [k0 * 2^d, (k0 + 1) * 2^d)`. -/
def noWheel6Tree (n : Nat) : Nat → Nat → Bool
  | 0, k => (n % (6 * k + 5) != 0) && (n % (6 * k + 7) != 0)
  | d + 1, k => noWheel6Tree n d (2 * k) && noWheel6Tree n d (2 * k + 1)

private theorem noWheel6Tree_sound (n : Nat) :
    ∀ (d k0 : Nat), noWheel6Tree n d k0 = true →
      ∀ j : Nat, j < 2 ^ d →
        n % (6 * (k0 * 2 ^ d + j) + 5) ≠ 0 ∧ n % (6 * (k0 * 2 ^ d + j) + 7) ≠ 0
  | 0, k0, h, j, hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simp only [noWheel6Tree, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    have heq : k0 * 2 ^ 0 + 0 = k0 := by omega
    rw [heq]
    exact h
  | d + 1, k0, h, j, hj => by
    simp only [noWheel6Tree, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by
      rw [Nat.pow_succ]
      omega
    by_cases hlt : j < 2 ^ d
    · have ih := noWheel6Tree_sound n d (2 * k0) h.1 j hlt
      have heq : 2 * k0 * 2 ^ d + j = k0 * 2 ^ (d + 1) + j := by
        rw [hpow]
        ac_rfl
      rw [← heq]
      exact ih
    · have hj' : j - 2 ^ d < 2 ^ d := by omega
      have ih := noWheel6Tree_sound n d (2 * k0 + 1) h.2 (j - 2 ^ d) hj'
      have hm1 : (2 * k0 + 1) * 2 ^ d = 2 * (k0 * 2 ^ d) + 2 ^ d := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      have hm2 : k0 * 2 ^ (d + 1) = 2 * (k0 * 2 ^ d) := by
        rw [hpow]
        ac_rfl
      have heq : (2 * k0 + 1) * 2 ^ d + (j - 2 ^ d) = k0 * 2 ^ (d + 1) + j := by
        rw [hm1, hm2]
        omega
      rw [← heq]
      exact ih

private theorem dvd_trans_mod {n d q : Nat} (hd : n % d = 0) (hq : d % q = 0) :
    n % q = 0 := by
  have h1 : d ∣ n := Nat.dvd_of_mod_eq_zero hd
  have h2 : q ∣ d := Nat.dvd_of_mod_eq_zero hq
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h2 h1)

private theorem no_small_divisor_of_wheel13 {n : Nat}
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (hw : noWheel6Tree n 13 0 = true) :
    ∀ d : Nat, 2 ≤ d → d ≤ 46340 → n % d ≠ 0 := by
  have htree := noWheel6Tree_sound n 13 0 hw
  intro d hd2 hdmax hmod
  by_cases heven : d % 2 = 0
  · exact h2 (dvd_trans_mod hmod heven)
  · by_cases hdiv3 : d % 3 = 0
    · exact h3 (dvd_trans_mod hmod hdiv3)
    · have hd5 : 5 ≤ d := by omega
      have hrem6 : d % 6 = 5 ∨ d % 6 = 1 := by omega
      rcases hrem6 with hr5 | hr1
      · let j := (d - 5) / 6
        have hjlt : j < 2 ^ 13 := by
          have hp : 2 ^ 13 = 8192 := by decide
          omega
        have hd_eq : d = 6 * (0 * 2 ^ 13 + j) + 5 := by omega
        rw [hd_eq] at hmod
        exact (htree j hjlt).1 hmod
      · have hd7 : 7 ≤ d := by omega
        let j := (d - 7) / 6
        have hjlt : j < 2 ^ 13 := by
          have hp : 2 ^ 13 = 8192 := by decide
          omega
        have hd_eq : d = 6 * (0 * 2 ^ 13 + j) + 7 := by omega
        rw [hd_eq] at hmod
        exact (htree j hjlt).2 hmod

private theorem prime_of_wheel13 {n : Nat}
    (hn1 : 1 < n) (hn_bound : n < 46341 * 46341)
    (h2 : n % 2 ≠ 0) (h3 : n % 3 ≠ 0) (hw : noWheel6Tree n 13 0 = true) :
    IsPrimeNat n := by
  refine ⟨hn1, ?_⟩
  have hsmall := no_small_divisor_of_wheel13 h2 h3 hw
  intro d hd1 hdn hmod
  by_cases hdle : d ≤ 46340
  · exact hsmall d (by omega) hdle hmod
  · generalize hq_def : n / d = q
    have hprod : d * q = n := by
      rw [← hq_def]
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have hq_le : q ≤ 46340 := by
      by_cases hqgt : 46341 ≤ q
      · have hm : 46341 * 46341 ≤ d * q := Nat.mul_le_mul (by omega) hqgt
        omega
      · omega
    have hq2 : 2 ≤ q := by
      by_cases hq1 : q ≤ 1
      · have hq_cases : q = 0 ∨ q = 1 := by omega
        rcases hq_cases with hq0 | hq1'
        · rw [hq0, Nat.mul_zero] at hprod; omega
        · rw [hq1', Nat.mul_one] at hprod; omega
      · omega
    have hmod_q : n % q = 0 := by
      have hdvd : q ∣ n := ⟨d, by rw [Nat.mul_comm]; exact hprod.symm⟩
      exact Nat.mod_eq_zero_of_dvd hdvd
    exact hsmall q hq2 hq_le hmod_q

/-- Exact primality of Mersenne-31 (`p_M31 = 2^31 - 1 = 2147483647`). -/
theorem m31_is_prime : IsPrimeNat pM31 := by
  refine prime_of_wheel13 (by decide) (by decide) (by decide) (by decide) ?_
  decide

/-- Exact primality of BabyBear (`p_BB = 2^31 - 2^27 + 1 = 2013265921`). -/
theorem babybear_is_prime : IsPrimeNat pBB := by
  refine prime_of_wheel13 (by decide) (by decide) (by decide) (by decide) ?_
  decide

/-! ### Exact Mersenne-31 and BabyBear Bit-31 Folding Identities -/

/-- Exact Mersenne-31 folding constant: `2^31 % p_M31 = 1`. -/
theorem m31_two_pow_31_mod :
    (2 ^ 31) % pM31 = 1 ∧ ((2 ^ 31 : Int) % pM31Int) = 1 := by
  decide

/-- Exact BabyBear folding constant: `2^31 % p_BB = 2^27 - 1 = 134217727`. -/
theorem babybear_two_pow_31_mod :
    (2 ^ 31) % pBB = 2 ^ 27 - 1 ∧ ((2 ^ 31 : Int) % pBBInt) = 2 ^ 27 - 1 := by
  decide

/-- Exact Mersenne-31 bit-31 split folding over `Int`:
    `(lo + 2^31 * hi) % p_M31 = (lo + hi) % p_M31`. -/
theorem m31_fold_split_int (lo hi : Int) :
    (lo + (2 ^ 31 : Int) * hi) % pM31Int = (lo + hi) % pM31Int := by
  have hrel : lo + (2 ^ 31 : Int) * hi = (lo + hi) + pM31Int * hi := by
    unfold pM31Int
    have hpow : (2 ^ 31 : Int) = 2147483647 + 1 := by decide
    rw [hpow, Int.add_mul, Int.one_mul]
    omega
  rw [hrel, Int.add_mul_emod_self_left]

/-- Single Mersenne-31 signed folding step at bit 31 using Euclidean `ediv`/`emod`. -/
def foldM31Step (x : Int) : Int :=
  (x % (2 ^ 31 : Int)) + (x / (2 ^ 31 : Int))

theorem foldM31Step_mod (x : Int) :
    (foldM31Step x) % pM31Int = x % pM31Int := by
  unfold foldM31Step
  have hdiv : (x % (2 ^ 31 : Int)) + (2 ^ 31 : Int) * (x / (2 ^ 31 : Int)) = x := by
    have hp : (2 ^ 31 : Int) = 2147483648 := by decide
    rw [hp]
    omega
  rw [← m31_fold_split_int (x % (2 ^ 31 : Int)) (x / (2 ^ 31 : Int)), hdiv]

/-- Exact 2-step unsigned Mersenne-31 reduction on `[0, 2^62)`:
    folds bit 31 twice without division by `p_M31` and subtracts `p_M31` at most once. -/
def reduceM31U62 (x : Nat) : Nat :=
  let t1 := (x % (2 ^ 31)) + (x / (2 ^ 31))
  let t2 := (t1 % (2 ^ 31)) + (t1 / (2 ^ 31))
  if pM31 ≤ t2 then t2 - pM31 else t2

theorem reduceM31U62_exact (x : Nat) (hx : x < 2 ^ 62) :
    reduceM31U62 x = x % pM31 ∧ reduceM31U62 x < pM31 := by
  unfold reduceM31U62 pM31
  dsimp only
  have hmod_step : ∀ y : Nat, ((y % 2147483648) + (y / 2147483648)) % 2147483647 = y % 2147483647 := by
    intro y
    have hy : y = (y % 2147483648 + y / 2147483648) + 2147483647 * (y / 2147483648) := by omega
    conv => rhs; rw [hy]
    rw [Nat.add_mul_mod_self_left]
  have hp1 : 2 ^ 31 = 2147483648 := by decide
  have hp2 : 2 ^ 62 = 4611686018427387904 := by decide
  rw [hp1]
  let t1 := x % 2147483648 + x / 2147483648
  let t2 := t1 % 2147483648 + t1 / 2147483648
  have ht1_bound : t1 ≤ 2147483647 + 2147483647 := by omega
  have ht2_bound : t2 ≤ 2147483648 := by omega
  have hm1 : t1 % 2147483647 = x % 2147483647 := hmod_step x
  have hm2 : t2 % 2147483647 = t1 % 2147483647 := hmod_step t1
  have hm : t2 % 2147483647 = x % 2147483647 := Eq.trans hm2 hm1
  split
  · next hge =>
    have hlt : t2 - (2147483648 - 1) < 2147483648 - 1 := by omega
    have heq : t2 - (2147483648 - 1) = t2 % 2147483647 := by omega
    exact ⟨Eq.trans heq hm, hlt⟩
  · next hlt =>
    have hlt' : t2 < 2147483648 - 1 := by omega
    have heq : t2 = t2 % 2147483647 := by omega
    exact ⟨Eq.trans heq hm, hlt'⟩

/-- Exact BabyBear bit-31 split folding over `Int`:
    `(lo + 2^31 * hi) % p_BB = (lo + (2^27 - 1) * hi) % p_BB`. -/
theorem babybear_fold_split_int (lo hi : Int) :
    (lo + (2 ^ 31 : Int) * hi) % pBBInt = (lo + ((2 ^ 27 : Int) - 1) * hi) % pBBInt := by
  have hrel : lo + (2 ^ 31 : Int) * hi =
      (lo + ((2 ^ 27 : Int) - 1) * hi) + pBBInt * hi := by
    unfold pBBInt
    have hpow : (2 ^ 31 : Int) = 2013265921 + (134217728 - 1) := by decide
    have hp27 : (2 ^ 27 : Int) = 134217728 := by decide
    rw [hpow, hp27, Int.add_mul]
    omega
  rw [hrel, Int.add_mul_emod_self_left]

/-- Exact BabyBear cyclotomic-style identity `15 * 2^27 ≡ -1 (mod p_BB)`. -/
theorem babybear_15_mul_2pow27_mod (a b : Int) :
    (a + 15 * (2 ^ 27 : Int) * b) % pBBInt = (a - b) % pBBInt := by
  have hrel : a + 15 * (2 ^ 27 : Int) * b = (a - b) + pBBInt * b := by
    unfold pBBInt
    have hp : 15 * (2 ^ 27 : Int) = 2013265921 - 1 := by decide
    rw [hp, Int.sub_mul, Int.one_mul]
    omega
  rw [hrel, Int.add_mul_emod_self_left]

/-- Single BabyBear signed folding step at bit 31: `lo + (2^27 - 1) * hi`. -/
def foldBBStep (x : Int) : Int :=
  (x % (2 ^ 31 : Int)) + ((2 ^ 27 : Int) - 1) * (x / (2 ^ 31 : Int))

theorem foldBBStep_mod (x : Int) :
    (foldBBStep x) % pBBInt = x % pBBInt := by
  unfold foldBBStep
  have hdiv : (x % (2 ^ 31 : Int)) + (2 ^ 31 : Int) * (x / (2 ^ 31 : Int)) = x := by
    have hp : (2 ^ 31 : Int) = 2147483648 := by decide
    rw [hp]
    omega
  rw [← babybear_fold_split_int (x % (2 ^ 31 : Int)) (x / (2 ^ 31 : Int)), hdiv]

/-- Canonical normalization into `[0, p - 1]` after multi-step bit-31 folding. -/
def foldM31Canon (x : Int) : Int :=
  (foldM31Step (foldM31Step (foldM31Step x))) % pM31Int

def foldBBCanon (x : Int) : Int :=
  (foldBBStep (foldBBStep (foldBBStep x))) % pBBInt

theorem foldM31Canon_exact (x : Int) :
    foldM31Canon x = x % pM31Int ∧ 0 ≤ foldM31Canon x ∧ foldM31Canon x < pM31Int := by
  unfold foldM31Canon
  have h1 := foldM31Step_mod (foldM31Step (foldM31Step x))
  have h2 := foldM31Step_mod (foldM31Step x)
  have h3 := foldM31Step_mod x
  have hm : (foldM31Step (foldM31Step (foldM31Step x))) % pM31Int = x % pM31Int :=
    Eq.trans h1 (Eq.trans h2 h3)
  have hp : pM31Int ≠ 0 := by decide
  have hpos : 0 < pM31Int := by decide
  exact ⟨hm, Int.emod_nonneg _ hp, Int.emod_lt_of_pos _ hpos⟩

theorem foldBBCanon_exact (x : Int) :
    foldBBCanon x = x % pBBInt ∧ 0 ≤ foldBBCanon x ∧ foldBBCanon x < pBBInt := by
  unfold foldBBCanon
  have h1 := foldBBStep_mod (foldBBStep (foldBBStep x))
  have h2 := foldBBStep_mod (foldBBStep x)
  have h3 := foldBBStep_mod x
  have hm : (foldBBStep (foldBBStep (foldBBStep x))) % pBBInt = x % pBBInt :=
    Eq.trans h1 (Eq.trans h2 h3)
  have hp : pBBInt ≠ 0 := by decide
  have hpos : 0 < pBBInt := by decide
  exact ⟨hm, Int.emod_nonneg _ hp, Int.emod_lt_of_pos _ hpos⟩

end ZKFieldOMMA
