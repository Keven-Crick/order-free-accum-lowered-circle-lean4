/-
ZKFieldOMMAM31CircleBridge — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleDomain

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

theorem dstd_exp (a k : Nat) : 2 ^ a * (2 * k + 1) = 2 ^ a + 2 ^ a * 2 * k := by
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]; omega

/-- **Structural form**: Dstd n k = q_n * g_n^k with q_n, g_n successive squarings of gM31. -/
theorem Dstd_form (n : Nat) (hn : n ≤ 29) (k : Fin (2 ^ (n + 1))) :
    Dstd n k = cMulM31 (sqAux (29 - n) gM31) (cPowM31 (sqAux (30 - n) gM31) k.val) := by
  have h2 : 2 ^ (30 - n) = 2 ^ (29 - n) * 2 := by rw [show 30 - n = 29 - n + 1 by omega, Nat.pow_succ]
  show gP (2 ^ (29 - n) * (2 * k.val + 1)) = _
  rw [sq_to_gP, sq_to_gP, gP_pow, ← gP_add, h2, ← dstd_exp]

/-- **Bridge**: the gated N = 256 domain is the n = 7 standard coset. -/
theorem D256_eq_std (k : Fin (2 ^ (7 + 1))) : D256 k = Dstd 7 k := (Dstd_form 7 (by omega) k).symm

/-- The N = 256 hypotheses, now also from the every-size theorem (no decide); goodC256 is untouched. -/
theorem goodC256_std : goodC 7 D256 := by
  rw [show D256 = Dstd 7 from funext D256_eq_std]; exact goodC_std 7 (by omega)

theorem goodCU256_std : goodCU 7 D256 := by
  rw [show D256 = Dstd 7 from funext D256_eq_std]; exact goodCU_std 7 (by omega)

/-! ### Closed kernel spot checks (squaring form vs the gated domains) -/

theorem bridge_spot_d256 : cMulM31 (sqAux 22 gM31) (cPowM31 (sqAux 23 gM31) 255) = D256 ⟨255, by decide⟩ ∧
    D256 ⟨255, by decide⟩ = cConj (D256 ⟨0, by decide⟩) := by decide +kernel

theorem bridge_spot_d16 : cMulM31 (sqAux 26 gM31) (cPowM31 (sqAux 27 gM31) 3) = circDn 3 ∧
    circDn 15 = cConj (circDn 0) := by decide +kernel

end ZKFieldOMMAM31Circle
