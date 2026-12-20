/-
ZKFieldOMMAM31C256Defs — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMA

namespace ZKFieldOMMAM31C256

open ZKFieldOMMA

/-- The J0-selected order-256 circle root (lexicographically smallest of the 16 lifts of zetaM31). -/
def zeta256M31 : Int × Int := (61740007, 812986380)

/-- `256⁻¹ mod p`: `256 * 2^23 = 2^31 ≡ 1 (mod p)`. -/
def inv256M31 : Int := 8388608

def idx (n1 n2 : Fin 16) : Fin 256 :=
  ⟨16 * n1.val + n2.val, by have := n1.isLt; have := n2.isLt; omega⟩
def hi (i : Fin 256) : Fin 16 := ⟨i.val / 16, by have := i.isLt; omega⟩
def lo (i : Fin 256) : Fin 16 := ⟨i.val % 16, by have := i.isLt; omega⟩

def sum256 (f : Fin 256 → Int) : Int := sum16 (fun n2 => sum16 (fun n1 => f (idx n1 n2)))

theorem zeta256_on_circle : (zeta256M31.1 * zeta256M31.1 + zeta256M31.2 * zeta256M31.2) % pM31Int = 1 := by
  decide +kernel

/-- The 256-point root restricts to the base package's 16-point root. -/
theorem zeta256_pow16 : cPowM31 zeta256M31 16 = zetaM31 := by
  decide +kernel

theorem zetaM31_pow16 : cPowM31 zetaM31 16 = (1, 0) := by
  decide +kernel

theorem zetaM31_pow8 : cPowM31 zetaM31 8 = (pM31Int - 1, 0) := by
  decide +kernel

theorem inv256_ok : (256 * inv256M31) % pM31Int = 1 := by
  decide +kernel

theorem idx_hi_lo : ∀ i : Fin 256, idx (hi i) (lo i) = i := by
  decide +kernel

end ZKFieldOMMAM31C256
