/-
ZKFieldOMMAM31CircleFermat — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGen5

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Primality in Int form, from the public base theorem -/

theorem fm_primeI (d : Int) (h1 : 1 < d) (h2 : d < pM31Int) : pM31Int % d ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = d := ⟨d.toNat, Int.toNat_of_nonneg (by omega)⟩
  subst hn
  have h2' : (n : Int) < 2147483647 := h2
  have hn2 : n < pM31 := by rw [pM31_val]; omega
  apply m31_is_prime.2 n (by omega) hn2
  rw [pM31Int_eq] at h
  exact Int.ofNat.inj (h : ((pM31 % n : Nat) : Int) = ((0 : Nat) : Int))

/-! ### Euclid's lemma mod p -/

theorem fm_euclid_step (P a b q r c : Int) (hd : a * q + r = P) (hc : a * b = P * c) : (r * b) % P = 0 := by
  have hr : r = P - a * q := by omega
  have e1 : a * q * b = P * (q * c) := by
    rw [Int.mul_comm a q, Int.mul_assoc, hc, Int.mul_left_comm]
  have e : r * b + P * (q * c) = P * b := by
    rw [hr, Int.sub_mul, e1, Int.sub_add_cancel]
  rw [← Int.add_mul_emod_self_left (r * b) P (q * c), e, Int.mul_emod_right]

/-- p = a * (p / a) + p % a for 0 < a, from Nat.div_add_mod through the definitional Int casts (no Int division-lemma name). -/
theorem fm_divmodP (a : Int) (ha : 0 < a) : a * (pM31Int / a) + pM31Int % a = pM31Int := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, (n : Int) = a := ⟨a.toNat, Int.toNat_of_nonneg (by omega)⟩
  rw [pM31Int_eq]
  exact congrArg (fun t : Nat => (t : Int)) (Nat.div_add_mod pM31 n)

theorem fm_eu_aux : ∀ n : Nat, ∀ a b : Int, a.toNat ≤ n → 0 < a → a < pM31Int →
    (a * b) % pM31Int = 0 → b % pM31Int = 0 := by
  intro n
  induction n with
  | zero => intro a b h0 ha _ _; omega
  | succ n ih =>
    intro a b hn ha hap hab
    by_cases h1 : a = 1
    · subst h1; rw [Int.one_mul] at hab; exact hab
    · have hr0 : pM31Int % a ≠ 0 := fm_primeI a (by omega) hap
      have hrn : 0 ≤ pM31Int % a := Int.emod_nonneg _ (by omega)
      have hrl : pM31Int % a < a := Int.emod_lt_of_pos _ ha
      have hd : a * (pM31Int / a) + pM31Int % a = pM31Int := fm_divmodP a ha
      have hc : a * b = pM31Int * ((a * b) / pM31Int) := by
        have hP : pM31Int = 2147483647 := rfl
        rw [hP] at hab ⊢
        omega
      have hs := fm_euclid_step pM31Int a b _ _ _ hd hc
      exact ih (pM31Int % a) b (by omega) (by omega) (by omega) hs

theorem fm_euclidI (a b : Int) (h : (a * b) % pM31Int = 0) : a % pM31Int = 0 ∨ b % pM31Int = 0 := by
  by_cases ha : a % pM31Int = 0
  · exact Or.inl ha
  · right
    have hP0 : (0 : Int) < pM31Int := by show (0 : Int) < 2147483647; omega
    have hP : pM31Int ≠ 0 := by show (2147483647 : Int) ≠ 0; omega
    have h1 := Int.emod_nonneg a hP
    have h2 := Int.emod_lt_of_pos a hP0
    have h3 : ((a % pM31Int) * b) % pM31Int = 0 := by rw [cm_emod_mul_left]; exact h
    have hpos : 0 < a % pM31Int := by omega
    exact fm_eu_aux _ (a % pM31Int) b (Nat.le_refl _) hpos h2 h3

theorem fm_sq_one (y : Int) (h : (y * y) % pM31Int = 1) : y % pM31Int = 1 ∨ y % pM31Int = pM31Int - 1 := by
  have e : (y - 1) * (y + 1) = y * y - 1 := by
    simp only [Int.sub_mul, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h2 : ((y - 1) * (y + 1)) % pM31Int = 0 := by
    rw [e]
    have hP : pM31Int = 2147483647 := rfl
    rw [hP] at h ⊢
    omega
  have hP : pM31Int = 2147483647 := rfl
  rcases fm_euclidI _ _ h2 with h3 | h3
  · left; rw [hP] at h3 ⊢; omega
  · right; rw [hP] at h3 ⊢; omega

/-! ### Binomial coefficients and the binomial theorem over Nat -/

def fmChs : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => fmChs n k + fmChs n (k + 1)

/-- Closed spot (kernel) placed directly after the definition it guards. -/
theorem fm_spot_chs : fmChs 6 3 = 20 := by decide +kernel

theorem fm_chs_zero (n : Nat) : fmChs n 0 = 1 := by cases n <;> rfl

theorem fm_chs_succ (n k : Nat) : fmChs (n + 1) (k + 1) = fmChs n k + fmChs n (k + 1) := rfl

theorem fm_chs_gt : ∀ n k : Nat, n < k → fmChs n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, k + 1, h => by
    rw [fm_chs_succ, fm_chs_gt n k (by omega), fm_chs_gt n (k + 1) (by omega)] <;> omega

theorem fm_chs_self : ∀ n : Nat, fmChs n n = 1
  | 0 => rfl
  | n + 1 => by
    rw [fm_chs_succ, fm_chs_self n, fm_chs_gt n (n + 1) (Nat.lt_succ_self n)] <;> omega

/-- Absorption: (n + 1) C(n, k) = C(n + 1, k + 1) (k + 1). -/
theorem fm_absorb : ∀ n k : Nat, (n + 1) * fmChs n k = fmChs (n + 1) (k + 1) * (k + 1)
  | 0, 0 => by decide +kernel
  | 0, k + 1 => by
    rw [fm_chs_succ, fm_chs_gt 0 (k + 1) (by omega), fm_chs_gt 0 (k + 1 + 1) (by omega)] <;> omega
  | n + 1, 0 => by
    have h := fm_absorb n 0
    simp only [fm_chs_zero, Nat.mul_one, Nat.zero_add] at h
    rw [show fmChs (n + 1 + 1) (0 + 1) = fmChs (n + 1) 0 + fmChs (n + 1) 1 from rfl]
    simp only [fm_chs_zero, Nat.mul_one, Nat.zero_add]
    omega
  | n + 1, k + 1 => by
    have h1 := fm_absorb n k
    have h2 := fm_absorb n (k + 1)
    rw [show fmChs (n + 1 + 1) (k + 1 + 1) = fmChs (n + 1) (k + 1) + fmChs (n + 1) (k + 1 + 1) from rfl]
    rw [show fmChs (n + 1) (k + 1) = fmChs n k + fmChs n (k + 1) from rfl] at h1 ⊢
    simp only [Nat.add_mul, Nat.mul_add] at h1 h2 ⊢
    omega

def fmBsum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => fmBsum f m + f m

theorem fm_bsum_succ (f : Nat → Nat) (m : Nat) : fmBsum f (m + 1) = fmBsum f m + f m := rfl

theorem fm_bsum_shift (f : Nat → Nat) : ∀ m : Nat, fmBsum f (m + 1) = f 0 + fmBsum (fun k => f (k + 1)) m
  | 0 => by show 0 + f 0 = f 0 + 0; omega
  | m + 1 => by
    show fmBsum f (m + 1) + f (m + 1) = f 0 + (fmBsum (fun k => f (k + 1)) m + f (m + 1))
    rw [fm_bsum_shift f m, Nat.add_assoc]

theorem fm_bsum_add (f g : Nat → Nat) : ∀ m : Nat, fmBsum (fun k => f k + g k) m = fmBsum f m + fmBsum g m
  | 0 => rfl
  | m + 1 => by
    show fmBsum (fun k => f k + g k) m + (f m + g m) = (fmBsum f m + f m) + (fmBsum g m + g m)
    rw [fm_bsum_add f g m]; omega

theorem fm_bsum_mul (c : Nat) (f : Nat → Nat) : ∀ m : Nat, fmBsum (fun k => c * f k) m = c * fmBsum f m
  | 0 => rfl
  | m + 1 => by
    show fmBsum (fun k => c * f k) m + c * f m = c * (fmBsum f m + f m)
    rw [fm_bsum_mul c f m, Nat.mul_add]

theorem fm_bsum_congr (f g : Nat → Nat) : ∀ m : Nat, (∀ k, k < m → f k = g k) → fmBsum f m = fmBsum g m
  | 0, _ => rfl
  | m + 1, h => by
    show fmBsum f m + f m = fmBsum g m + g m
    rw [fm_bsum_congr f g m (fun k hk => h k (by omega)), h m (by omega)]

theorem fm_bsum_mod0 (f : Nat → Nat) : ∀ m : Nat, (∀ k, k < m → f k % pM31 = 0) → fmBsum f m % pM31 = 0
  | 0, _ => Nat.zero_mod _
  | m + 1, h => by
    show (fmBsum f m + f m) % pM31 = 0
    rw [Nat.add_mod, fm_bsum_mod0 f m (fun k hk => h k (by omega)), h m (by omega), Nat.zero_add, Nat.zero_mod]

theorem fm_arith1 (S T x : Nat) (h : S = 1 + T) : S * (x + 1) = 1 + (x * S + T) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S x]; omega

theorem fm_binom (x : Nat) : ∀ n : Nat, (x + 1) ^ n = fmBsum (fun k => fmChs n k * x ^ k) (n + 1)
  | 0 => rfl
  | n + 1 => by
    have ih := fm_binom x n
    have hS : fmBsum (fun k => fmChs n k * x ^ k) (n + 1) =
        1 + fmBsum (fun k => fmChs n (k + 1) * x ^ (k + 1)) n := by
      rw [fm_bsum_shift]; simp only [fm_chs_zero, Nat.pow_zero, Nat.mul_one]
    have hT : fmBsum (fun k => fmChs n (k + 1) * x ^ (k + 1)) (n + 1) =
        fmBsum (fun k => fmChs n (k + 1) * x ^ (k + 1)) n := by
      rw [fm_bsum_succ, fm_chs_gt n (n + 1) (Nat.lt_succ_self n), Nat.zero_mul, Nat.add_zero]
    have hP : fmBsum (fun k => fmChs (n + 1) k * x ^ k) (n + 1 + 1) =
        1 + (x * fmBsum (fun k => fmChs n k * x ^ k) (n + 1) +
          fmBsum (fun k => fmChs n (k + 1) * x ^ (k + 1)) (n + 1)) := by
      rw [fm_bsum_shift]; simp only [fm_chs_zero, Nat.pow_zero, Nat.mul_one]
      rw [← fm_bsum_mul, ← fm_bsum_add]
      congr 1
      apply fm_bsum_congr
      intro k _
      show fmChs (n + 1) (k + 1) * x ^ (k + 1) = x * (fmChs n k * x ^ k) + fmChs n (k + 1) * x ^ (k + 1)
      rw [fm_chs_succ, Nat.add_mul, Nat.pow_succ x k, Nat.mul_comm x (fmChs n k * x ^ k),
        Nat.mul_assoc (fmChs n k) (x ^ k) x]
    rw [Nat.pow_succ, ih, hP, hT]
    exact fm_arith1 _ _ _ hS

/-! ### p divides C(p, k) for 0 < k < p; Fermat over Nat -/

theorem fm_chs_dvd (k : Nat) (h0 : 0 < k) (hk : k < pM31) : fmChs pM31 k % pM31 = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hp : pM31 = (pM31 - 1) + 1 := by have := m31_is_prime.1; omega
  have h := fm_absorb (pM31 - 1) j
  rw [← hp] at h
  have hnat : fmChs pM31 (j + 1) * (j + 1) % pM31 = 0 := by rw [← h, Nat.mul_mod_right]
  have h2 : ((fmChs pM31 (j + 1) : Int) * ((j + 1 : Nat) : Int)) % pM31Int = 0 := by
    rw [pM31Int_eq]
    exact congrArg (fun t : Nat => (t : Int)) hnat
  rcases fm_euclidI _ _ h2 with h3 | h3
  · rw [pM31Int_eq] at h3
    exact Int.ofNat.inj (h3 : ((fmChs pM31 (j + 1) % pM31 : Nat) : Int) = ((0 : Nat) : Int))
  · exfalso
    rw [pM31Int_eq] at h3
    have h5 : (j + 1) % pM31 = 0 := Int.ofNat.inj (h3 : (((j + 1) % pM31 : Nat) : Int) = ((0 : Nat) : Int))
    rw [Nat.mod_eq_of_lt hk] at h5
    omega

theorem fm_arith2 (B X : Nat) (hB : B % pM31 = 0) : (1 + B + X) % pM31 = (X + 1) % pM31 := by
  rw [pM31_val] at hB ⊢; omega

theorem fm_freshman (x : Nat) : (x + 1) ^ pM31 % pM31 = (x ^ pM31 + 1) % pM31 := by
  have hp1 := m31_is_prime.1
  have hm : pM31 = (pM31 - 1) + 1 := by omega
  have hs := fm_bsum_shift (fun k => fmChs pM31 k * x ^ k) (pM31 - 1)
  rw [← hm] at hs
  simp only [fm_chs_zero, Nat.pow_zero, Nat.mul_one] at hs
  have hB : fmBsum (fun k => fmChs pM31 (k + 1) * x ^ (k + 1)) (pM31 - 1) % pM31 = 0 := by
    apply fm_bsum_mod0
    intro k hk
    show fmChs pM31 (k + 1) * x ^ (k + 1) % pM31 = 0
    rw [Nat.mul_mod, fm_chs_dvd (k + 1) (by omega) (by omega), Nat.zero_mul, Nat.zero_mod]
  rw [fm_binom, fm_bsum_succ, fm_chs_self, Nat.one_mul, hs]
  exact fm_arith2 _ _ hB

theorem fm_flt_nat : ∀ a : Nat, a ^ pM31 % pM31 = a % pM31
  | 0 => by rw [Nat.zero_pow (by have := m31_is_prime.1; omega)]
  | a + 1 => by rw [fm_freshman, Nat.add_mod (a ^ pM31) 1 pM31, fm_flt_nat a, ← Nat.add_mod]

/-! ### Powers mod p over Int; Fermat over Int -/

theorem fm_pow_add (x : Int) (m : Nat) : ∀ n : Nat, x ^ (m + n) = x ^ m * x ^ n
  | 0 => by rw [Nat.add_zero, Int.pow_zero, Int.mul_one]
  | n + 1 => by
    rw [← Nat.add_assoc, Int.pow_succ x (m + n), Int.pow_succ x n, fm_pow_add x m n, Int.mul_assoc]

theorem fm_ac4 (u x : Int) : u * u * (x * x) = u * x * (u * x) := by ac_rfl

theorem fm_sqpow (x : Int) : ∀ k : Nat, (x * x) ^ k = x ^ k * x ^ k
  | 0 => by simp only [Int.pow_zero, Int.mul_one]
  | k + 1 => by rw [Int.pow_succ (x * x) k, fm_sqpow x k, Int.pow_succ x k]; exact fm_ac4 _ _

theorem fm_powmod (x : Int) : ∀ k : Nat, ((x % pM31Int) ^ k) % pM31Int = (x ^ k) % pM31Int
  | 0 => by simp only [Int.pow_zero]
  | k + 1 => by
    rw [Int.pow_succ (x % pM31Int) k, Int.pow_succ x k, Int.mul_emod ((x % pM31Int) ^ k) (x % pM31Int) pM31Int,
      fm_powmod x k, Int.emod_emod x pM31Int, ← Int.mul_emod]

theorem fm_cast_pow (n : Nat) : ∀ k : Nat, ((n ^ k : Nat) : Int) = (n : Int) ^ k
  | 0 => rfl
  | k + 1 => by
    have h := congrArg (fun t : Int => t * (n : Int)) (fm_cast_pow n k)
    exact h

theorem fm_flt_int (a : Int) : a ^ pM31 % pM31Int = a % pM31Int := by
  have hP : pM31Int ≠ 0 := by show (2147483647 : Int) ≠ 0; omega
  have hP0 : (0 : Int) < pM31Int := by show (0 : Int) < 2147483647; omega
  obtain ⟨n, hn⟩ : ∃ n : Nat, (n : Int) = a % pM31Int := ⟨_, Int.toNat_of_nonneg (Int.emod_nonneg a hP)⟩
  have hlt : n < pM31 := by
    have h1 := Int.emod_lt_of_pos a hP0
    rw [← hn] at h1
    have h2 : (n : Int) < 2147483647 := h1
    rw [pM31_val]; omega
  rw [← fm_powmod, ← hn, ← fm_cast_pow, pM31Int_eq]
  have h3 : ((n ^ pM31 % pM31 : Nat) : Int) = (n : Int) := by rw [fm_flt_nat, Nat.mod_eq_of_lt hlt]
  exact h3

theorem fm_arith3 (A : Int) (h : (A - 1) % pM31Int = 0) : A % pM31Int = 1 := by
  have hP : pM31Int = 2147483647 := rfl
  rw [hP] at h ⊢; omega

/-- **Fermat mod M31**: a^(p-1) = 1 mod p for a not divisible by p. -/
theorem fm_fermat (a : Int) (ha : a % pM31Int ≠ 0) : a ^ (pM31 - 1) % pM31Int = 1 := by
  have h := fm_flt_int a
  have hm : pM31 = (pM31 - 1) + 1 := by have := m31_is_prime.1; omega
  rw [hm, Int.pow_succ] at h
  have h2 : ((a ^ (pM31 - 1) - 1) * a) % pM31Int = 0 := by
    rw [Int.sub_mul, Int.one_mul, Int.sub_emod, h, Int.sub_self, Int.zero_emod]
  rcases fm_euclidI _ _ h2 with h3 | h3
  · exact fm_arith3 _ h3
  · exact absurd h3 ha

/-! ### The gated square-and-multiply inverse computes a^(p-2) -/

theorem fm_fpAux_spec : ∀ (fuel : Nat) (b : Int) (e : Nat) (acc : Int), e < 2 ^ fuel →
    fpAux fuel b e acc % pM31Int = (acc * b ^ e) % pM31Int
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by have : (2 : Nat) ^ 0 = 1 := rfl; omega
    subst h0
    show acc % pM31Int = (acc * b ^ 0) % pM31Int
    rw [Int.pow_zero, Int.mul_one]
  | fuel + 1, b, e, acc, he => by
    have hlt : e / 2 < 2 ^ fuel := by have := Nat.pow_succ 2 fuel; omega
    show (if e = 0 then acc else fpAux fuel ((b * b) % pM31Int) (e / 2)
        (if e % 2 = 1 then (acc * b) % pM31Int else acc)) % pM31Int = (acc * b ^ e) % pM31Int
    by_cases h0 : e = 0
    · rw [ite_eq_left h0, h0, Int.pow_zero, Int.mul_one]
    · rw [ite_eq_right h0,
        fm_fpAux_spec fuel ((b * b) % pM31Int) (e / 2) (if e % 2 = 1 then (acc * b) % pM31Int else acc) hlt,
        ← cm_mul_emod_inner _ (((b * b) % pM31Int) ^ (e / 2)), fm_powmod, cm_mul_emod_inner, fm_sqpow]
      by_cases h1 : e % 2 = 1
      · rw [ite_eq_left h1, cm_emod_mul_left]
        have hb : b ^ e = b ^ (e / 2 + e / 2) * b := by
          rw [← Int.pow_succ]; congr 1; omega
        rw [hb, fm_pow_add, Int.mul_comm (b ^ (e / 2) * b ^ (e / 2)) b,
          ← Int.mul_assoc acc b (b ^ (e / 2) * b ^ (e / 2))]
      · rw [ite_eq_right h1]
        have hb : b ^ e = b ^ (e / 2 + e / 2) := by congr 1; omega
        rw [hb, fm_pow_add]

/-- **fInv is the inverse mod M31** on every residue not divisible by p. -/
theorem fm_fInv_spec (a : Int) (ha : a % pM31Int ≠ 0) : (a * fInv a) % pM31Int = 1 := by
  have hf : fInv a % pM31Int = (a % pM31Int) ^ (2147483647 - 2) % pM31Int := by
    have h := fm_fpAux_spec 32 (a % pM31Int) (2147483647 - 2) 1 (by decide +kernel)
    rw [Int.one_mul] at h
    exact h
  rw [← cm_mul_emod_inner, hf, fm_powmod, cm_mul_emod_inner, Int.mul_comm, ← Int.pow_succ]
  show a ^ (pM31 - 1) % pM31Int = 1
  exact fm_fermat a ha

/-! ### Closed kernel spot checks (same module) -/

theorem fm_spot_inv7 : (7 * fInv 7) % pM31Int = 1 := by decide +kernel

end ZKFieldOMMAM31Circle
