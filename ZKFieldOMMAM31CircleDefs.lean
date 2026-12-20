/-
ZKFieldOMMAM31CircleDefs — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31ParamRoots

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Fermat inverse mod p by binary exponentiation (fuel 32 covers p - 2 < 2^31) -/

def fpAux : Nat → Int → Nat → Int → Int
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else fpAux fuel ((b * b) % pM31Int) (e / 2) (if e % 2 = 1 then (acc * b) % pM31Int else acc)

def fInv (a : Int) : Int := fpAux 32 (a % pM31Int) (2147483647 - 2) 1

def inv2 : Int := fInv 2

theorem inv2_ok : (2 * inv2) % pM31Int = 1 := by
  decide +kernel

/-! ### The standard-position coset D_4 (natural order) -/

/-- q = g^(2^26), of order 32. -/
def qC : Int × Int := sqAux 26 gM31

/-- Spot check (kernel): q has order exactly 32. -/
theorem q_spot : sqAux 5 qC = (1, 0) ∧ sqAux 4 qC ≠ (1, 0) := by
  decide +kernel

/-- g4 = g^(2^27), of order 16. -/
def g4C : Int × Int := sqAux 27 gM31

theorem g4_spot : sqAux 4 g4C = (1, 0) ∧ sqAux 3 g4C ≠ (1, 0) := by
  decide +kernel

def circDn (i : Nat) : Int × Int := cMulM31 qC (cPowM31 g4C i)

/-- The pairing partner inside a set of size s. -/
def partner (s i : Nat) : Nat := s - 1 - i

/-- Spot check (kernel): the J-partner of D_0 is D_15. -/
theorem pair_spot : circDn (partner 16 0) = ((circDn 0).1, (-(circDn 0).2) % pM31Int) := by
  decide +kernel

/-! ### The basis and the stated transform E16 -/

def v2M (x : Int) : Int := (2 * x * x - 1) % pM31Int

def b16 (j : Nat) (pt : Int × Int) : Int :=
  ((if j % 2 = 1 then pt.2 else 1) * (if (j / 2) % 2 = 1 then pt.1 else 1) *
    (if (j / 4) % 2 = 1 then v2M pt.1 else 1) * (if (j / 8) % 2 = 1 then v2M (v2M pt.1) else 1)) % pM31Int

def E16 (k j : Fin 16) : Int := b16 j.val (circDn k.val)

def evalE16 (c : Fin 16 → Int) (k : Fin 16) : Int := (sum16 (fun j => E16 k j * c j)) % pM31Int

def unitV (j : Fin 16) (i : Fin 16) : Int := if i = j then 1 else 0

/-! ### The circle FFT (values on D_4 -> coefficients), per-layer 1/2 -/

def idx16 (n : Nat) : Fin 16 := ⟨n % 16, Nat.mod_lt _ (by decide)⟩

/-- The x-set at layer t >= 1: X 1 = x-coordinates of D_0 .. D_7, then x -> 2x^2 - 1. -/
def Xs : Nat → Nat → Int
  | 0, _ => 0
  | 1, i => (circDn i).1
  | t + 2, i => v2M (Xs (t + 1) i)

/-- Twiddle of layer t at set-position i: 1/(2y) at layer 0, 1/(2x) at layers >= 1. -/
def tw (t i : Nat) : Int := if t = 0 then fInv (2 * (circDn i).2) else fInv (2 * Xs t i)

/-- Layer t: layout t holds branch b at set-position i in slot 2^t i + b; it writes layout t + 1. -/
def layer (t : Nat) (v : Fin 16 → Int) (k : Fin 16) : Int :=
  ((if (k.val % (2 * 2 ^ t)) / 2 ^ t = 0 then
      (v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) +
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * inv2
    else
      (v (idx16 (2 ^ t * (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t)) -
        v (idx16 (2 ^ t * partner (16 / 2 ^ t) (k.val / (2 * 2 ^ t)) + k.val % 2 ^ t))) * tw t (k.val / (2 * 2 ^ t))))
    % pM31Int

def circleFFT16 (v : Fin 16 → Int) : Fin 16 → Int := layer 3 (layer 2 (layer 1 (layer 0 v)))

/-- Spot check (kernel): the FFT returns the unit coefficient vector e_5 from the 5th column of E16. -/
theorem fft16_spot : ∀ i : Fin 16, circleFFT16 (fun k => E16 k ⟨5, by decide⟩) i = unitV ⟨5, by decide⟩ i := by
  decide +kernel

/-! ### Kernel facts: domain structure and both inverse relations on all unit vectors -/

theorem circ_on : ∀ k : Fin 16,
    ((circDn k.val).1 * (circDn k.val).1 + (circDn k.val).2 * (circDn k.val).2) % pM31Int = 1 := by
  decide +kernel

theorem circ_pair : ∀ k : Fin 16, circDn (partner 16 k.val) = ((circDn k.val).1, (-(circDn k.val).2) % pM31Int) := by
  decide +kernel

theorem xneg1 : ∀ i : Fin 8, Xs 1 (partner 8 i.val) = (-Xs 1 i.val) % pM31Int := by
  decide +kernel

theorem xneg2 : ∀ i : Fin 4, Xs 2 (partner 4 i.val) = (-Xs 2 i.val) % pM31Int := by
  decide +kernel

theorem xneg3 : ∀ i : Fin 2, Xs 3 (partner 2 i.val) = (-Xs 3 i.val) % pM31Int := by
  decide +kernel

/-- The FFT inverts E16 on every column: circleFFT16 (E16 e_j) = e_j for all j. -/
theorem fft_E_unit : ∀ j i : Fin 16, circleFFT16 (fun k => E16 k j) i = unitV j i := by
  decide +kernel

/-- E16 inverts the FFT on every unit vector: E16 (circleFFT16 e_j) = e_j for all j. -/
theorem E_fft_unit : ∀ j i : Fin 16, evalE16 (circleFFT16 (unitV j)) i = unitV j i := by
  decide +kernel

end ZKFieldOMMAM31Circle
