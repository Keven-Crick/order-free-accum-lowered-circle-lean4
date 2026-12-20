/-
ZKFieldOMMAM31C256Geo — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

/-
Attribution: the `_c` helpers below re-prove PRIVATE lemmas (same names without `_c`) of ZKFieldOMMA/Radix16NTT.lean
(Copyright (c) 2026 Keven Crick, Apache-2.0); statements and proofs adapted from that file.
-/
import ZKFieldOMMAM31C256Pow

namespace ZKFieldOMMAM31C256

open ZKFieldOMMA

/-! ### sum16 helpers -/

theorem sum16_congr_c {f g : Fin 16 → Int} (h : ∀ i : Fin 16, f i = g i) :
    sum16 f = sum16 g := by
  unfold sum16
  simp only [h]

theorem sum16_add_c (f g : Fin 16 → Int) :
    sum16 (fun i => f i + g i) = sum16 f + sum16 g := by
  unfold sum16; dsimp only; omega

theorem sum16_sub_c (f g : Fin 16 → Int) :
    sum16 (fun i => f i - g i) = sum16 f - sum16 g := by
  unfold sum16; dsimp only; omega

theorem sum16_mul_left_c (c : Int) (f : Fin 16 → Int) :
    sum16 (fun i => c * f i) = c * sum16 f := by
  unfold sum16; dsimp only
  simp only [Int.mul_add]

theorem sum16_mul_right_c (f : Fin 16 → Int) (c : Int) :
    sum16 (fun i => f i * c) = sum16 f * c := by
  unfold sum16; dsimp only
  simp only [Int.add_mul]

theorem sum16_sum16_swap_c (F : Fin 16 → Fin 16 → Int) :
    sum16 (fun i => sum16 (fun j => F i j)) = sum16 (fun j => sum16 (fun i => F i j)) := by
  unfold sum16; dsimp only; omega

theorem sum16_delta_select_c (i : Fin 16) (x : Fin 16 → Int) :
    sum16 (fun j => (if i = j then (1 : Int) else 0) * x j) = x i := by
  unfold sum16
  rcases i with ⟨v, hv⟩
  match v with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp
  | _ + 16 => omega

theorem mod_sum16_congr_c (p : Int) (f g : Fin 16 → Int)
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

/-! ### Small expansion steps (from the M31 16-point inverse companion, kit r3) -/

theorem pull_in (a b : Int) (f g : Fin 16 → Int) :
    a * sum16 f - b * sum16 g = sum16 (fun j => a * f j - b * g j) := by
  unfold sum16; simp only [Int.mul_add]; omega

theorem pull_in_add (a b : Int) (f g : Fin 16 → Int) :
    a * sum16 f + b * sum16 g = sum16 (fun j => a * f j + b * g j) := by
  unfold sum16; simp only [Int.mul_add]; omega

theorem pull_out (f g : Fin 16 → Int) (x y : Int) :
    sum16 (fun k => f k * x - g k * y) = sum16 f * x - sum16 g * y := by
  unfold sum16; simp only [Int.add_mul]; omega

theorem pull_out_add (f g : Fin 16 → Int) (x y : Int) :
    sum16 (fun k => f k * x + g k * y) = sum16 f * x + sum16 g * y := by
  unfold sum16; simp only [Int.add_mul]; omega

/-! ### Product of two 16-point complex sums (exact integer identities) -/

theorem bilin_re (a1 a2 b1 b2 : Fin 16 → Int) :
    sum16 (fun n2 => sum16 (fun n1 => a1 n1 * b1 n2 - a2 n1 * b2 n2)) =
      sum16 a1 * sum16 b1 - sum16 a2 * sum16 b2 := by
  rw [pull_in (sum16 a1) (sum16 a2) b1 b2]
  exact sum16_congr_c (fun n2 => pull_out a1 a2 (b1 n2) (b2 n2))

theorem bilin_im (a1 a2 b1 b2 : Fin 16 → Int) :
    sum16 (fun n2 => sum16 (fun n1 => a1 n1 * b2 n2 + a2 n1 * b1 n2)) =
      sum16 a1 * sum16 b2 + sum16 a2 * sum16 b1 := by
  rw [pull_in_add (sum16 a1) (sum16 a2) b2 b1]
  exact sum16_congr_c (fun n2 => pull_out_add a1 a2 (b2 n2) (b1 n2))

theorem bil_zero {x1 x2 p : Int} (y1 y2 : Int) (h1 : x1 % p = 0) (h2 : x2 % p = 0) :
    (x1 * y1 - x2 * y2) % p = 0 ∧ (x1 * y2 + x2 * y1) % p = 0 := by
  have e1 : ∀ y : Int, (x1 * y) % p = 0 := fun y => by
    rw [Int.mul_emod, h1, Int.zero_mul, Int.zero_emod]
  have e2 : ∀ y : Int, (x2 * y) % p = 0 := fun y => by
    rw [Int.mul_emod, h2, Int.zero_mul, Int.zero_emod]
  constructor
  · rw [Int.sub_emod, e1, e2, Int.sub_zero, Int.zero_emod]
  · rw [Int.add_emod, e1, e2, Int.add_zero, Int.zero_emod]

theorem cmul_mod_eval {x1 x2 y1 y2 a1 a2 b1 b2 p : Int}
    (h1 : x1 % p = a1) (h2 : x2 % p = a2) (h3 : y1 % p = b1) (h4 : y2 % p = b2) :
    (x1 * y1 - x2 * y2) % p = (a1 * b1 - a2 * b2) % p ∧
      (x1 * y2 + x2 * y1) % p = (a1 * b2 + a2 * b1) % p := by
  constructor
  · rw [Int.sub_emod (x1 * y1) (x2 * y2) p, Int.mul_emod x1 y1 p, Int.mul_emod x2 y2 p, h1, h2, h3, h4,
      ← Int.sub_emod (a1 * b1) (a2 * b2) p]
  · rw [Int.add_emod (x1 * y2) (x2 * y1) p, Int.mul_emod x1 y2 p, Int.mul_emod x2 y1 p, h1, h2, h3, h4,
      ← Int.add_emod (a1 * b2) (a2 * b1) p]

/-! ### The 16-point geometric sum at the base root (the only kernel case check here: 16 x 16 terms) -/

theorem geo16 : ∀ e : Fin 16,
    (sum16 (fun n => (cPowM31 zetaM31 ((e.val * n.val) % 16)).1)) % pM31Int =
        (if e.val = 0 then 16 else 0) ∧
      (sum16 (fun n => (cPowM31 zetaM31 ((e.val * n.val) % 16)).2)) % pM31Int = 0 := by
  decide +kernel

/-! ### 256-point geometric sum, structurally -/

theorem hpt_re (d : Nat) (n1 n2 : Fin 16) :
    (cPowM31 zeta256M31 ((d * (idx n1 n2).val) % 256)).1 % pM31Int =
      ((cPowM31 zetaM31 ((d * n1.val) % 16)).1 * (cPowM31 zeta256M31 ((d * n2.val) % 256)).1 -
        (cPowM31 zetaM31 ((d * n1.val) % 16)).2 * (cPowM31 zeta256M31 ((d * n2.val) % 256)).2) % pM31Int := by
  rw [show (idx n1 n2).val = 16 * n1.val + n2.val from rfl, g_split d n1.val n2.val]
  first
    | exact Int.emod_emod _ _
    | (simp only [cMulM31]; exact Int.emod_emod _ _)

theorem hpt_im (d : Nat) (n1 n2 : Fin 16) :
    (cPowM31 zeta256M31 ((d * (idx n1 n2).val) % 256)).2 % pM31Int =
      ((cPowM31 zetaM31 ((d * n1.val) % 16)).1 * (cPowM31 zeta256M31 ((d * n2.val) % 256)).2 +
        (cPowM31 zetaM31 ((d * n1.val) % 16)).2 * (cPowM31 zeta256M31 ((d * n2.val) % 256)).1) % pM31Int := by
  rw [show (idx n1 n2).val = 16 * n1.val + n2.val from rfl, g_split d n1.val n2.val]
  first
    | exact Int.emod_emod _ _
    | (simp only [cMulM31]; exact Int.emod_emod _ _)

theorem geo_factor_re (d : Nat) :
    (sum256 (fun k => (cPowM31 zeta256M31 ((d * k.val) % 256)).1)) % pM31Int =
      (sum16 (fun n1 => (cPowM31 zetaM31 ((d * n1.val) % 16)).1) *
          sum16 (fun n2 => (cPowM31 zeta256M31 ((d * n2.val) % 256)).1) -
        sum16 (fun n1 => (cPowM31 zetaM31 ((d * n1.val) % 16)).2) *
          sum16 (fun n2 => (cPowM31 zeta256M31 ((d * n2.val) % 256)).2)) % pM31Int := by
  rw [← bilin_re]
  unfold sum256
  apply mod_sum16_congr_c; intro n2
  apply mod_sum16_congr_c; intro n1
  exact hpt_re d n1 n2

theorem geo_factor_im (d : Nat) :
    (sum256 (fun k => (cPowM31 zeta256M31 ((d * k.val) % 256)).2)) % pM31Int =
      (sum16 (fun n1 => (cPowM31 zetaM31 ((d * n1.val) % 16)).1) *
          sum16 (fun n2 => (cPowM31 zeta256M31 ((d * n2.val) % 256)).2) +
        sum16 (fun n1 => (cPowM31 zetaM31 ((d * n1.val) % 16)).2) *
          sum16 (fun n2 => (cPowM31 zeta256M31 ((d * n2.val) % 256)).1)) % pM31Int := by
  rw [← bilin_im]
  unfold sum256
  apply mod_sum16_congr_c; intro n2
  apply mod_sum16_congr_c; intro n1
  exact hpt_im d n1 n2

/-- **256-point geometric sum** over F_p[i]: `Σ_k ζ256^(d k) ≡ 256·[d = 0]` (real part) and `≡ 0` (imaginary part). -/
theorem geo256 (d : Nat) (hd : d < 256) :
    (sum256 (fun k => (cPowM31 zeta256M31 ((d * k.val) % 256)).1)) % pM31Int = (if d = 0 then 256 else 0) ∧
      (sum256 (fun k => (cPowM31 zeta256M31 ((d * k.val) % 256)).2)) % pM31Int = 0 := by
  rw [geo_factor_re d, geo_factor_im d]
  simp only [nat_mulmod16 d]
  have hA : (sum16 (fun n => (cPowM31 zetaM31 ((d % 16 * n.val) % 16)).1)) % pM31Int =
        (if d % 16 = 0 then 16 else 0) ∧
      (sum16 (fun n => (cPowM31 zetaM31 ((d % 16 * n.val) % 16)).2)) % pM31Int = 0 :=
    geo16 ⟨d % 16, Nat.mod_lt _ (by decide)⟩
  by_cases h16 : d % 16 = 0
  · rw [if_pos h16] at hA
    obtain ⟨e, rfl⟩ : ∃ e, d = 16 * e := ⟨d / 16, by omega⟩
    have he : e < 16 := by omega
    simp only [hBlem e]
    have hB : (sum16 (fun n => (cPowM31 zetaM31 ((e * n.val) % 16)).1)) % pM31Int =
          (if e = 0 then 16 else 0) ∧
        (sum16 (fun n => (cPowM31 zetaM31 ((e * n.val) % 16)).2)) % pM31Int = 0 :=
      geo16 ⟨e, he⟩
    have hc := cmul_mod_eval hA.1 hA.2 hB.1 hB.2
    rw [hc.1, hc.2]
    by_cases he0 : e = 0
    · subst he0
      exact ⟨by decide +kernel, by decide +kernel⟩
    · rw [if_neg he0, if_neg (show ¬ (16 * e = 0) by omega)]
      exact ⟨by decide +kernel, by decide +kernel⟩
  · rw [if_neg h16] at hA
    rw [if_neg (show ¬ (d = 0) by omega)]
    exact bil_zero _ _ hA.1 hA.2

end ZKFieldOMMAM31C256
