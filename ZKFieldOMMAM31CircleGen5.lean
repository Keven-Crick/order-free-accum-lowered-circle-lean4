/-
ZKFieldOMMAM31CircleGen5 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGen4

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Scalar linearity of the x-FFT (every size) -/

theorem evenP_smul (m : Nat) (s : Int) (g : Fin (2 ^ (m + 1)) → Int) :
    evenP m (fun i => (s * g i) % pM31Int) = fun i => (s * evenP m g i) % pM31Int := funext fun i => by
  show (((s * g (lo2 m i)) % pM31Int + (s * g (rev2 m i)) % pM31Int) * inv2) % pM31Int =
    (s * (((g (lo2 m i) + g (rev2 m i)) * inv2) % pM31Int)) % pM31Int
  rw [mod_addmul, cm_mul_emod_inner, ← Int.mul_add, Int.mul_assoc]

theorem oddP_smul (m : Nat) (s : Int) (xs g : Fin (2 ^ (m + 1)) → Int) :
    oddP m xs (fun i => (s * g i) % pM31Int) = fun i => (s * oddP m xs g i) % pM31Int := funext fun i => by
  show (((s * g (lo2 m i)) % pM31Int - (s * g (rev2 m i)) % pM31Int) * fInv (2 * xs (lo2 m i))) % pM31Int =
    (s * (((g (lo2 m i) - g (rev2 m i)) * fInv (2 * xs (lo2 m i))) % pM31Int)) % pM31Int
  rw [mod_submul, cm_mul_emod_inner, ← Int.mul_sub, Int.mul_assoc]

theorem xFFT_smul : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int) (s : Int) (g : Fin (2 ^ m) → Int) (k : Fin (2 ^ m)),
    xFFT m xs (fun i => (s * g i) % pM31Int) k = (s * xFFT m xs g k) % pM31Int := by
  intro m
  induction m with
  | zero =>
    intro xs s g k
    show ((s * g ⟨0, by decide⟩) % pM31Int) % pM31Int = (s * (g ⟨0, by decide⟩ % pM31Int)) % pM31Int
    rw [Int.emod_emod, cm_mul_emod_inner]
  | succ m ih =>
    intro xs s g k
    rw [xFFT_succ, xFFT_succ, evenP_smul, oddP_smul]
    by_cases hk : k.val % 2 = 0
    · rw [ite_eq_left hk, ite_eq_left hk, ih]
    · rw [ite_eq_right hk, ite_eq_right hk, ih]

/-! ### The unscaled x-FFT and circle FFT (no per-layer 1/2; twiddles 1/x, 1/y) -/

def evenPU (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) : Fin (2 ^ m) → Int :=
  fun i => (g (lo2 m i) + g (rev2 m i)) % pM31Int

def oddPU (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) : Fin (2 ^ m) → Int :=
  fun i => ((g (lo2 m i) - g (rev2 m i)) * fInv (xs (lo2 m i))) % pM31Int

def xFFTU : (m : Nat) → (Fin (2 ^ m) → Int) → (Fin (2 ^ m) → Int) → Fin (2 ^ m) → Int
  | 0, _, g, _ => g ⟨0, by decide⟩ % pM31Int
  | m + 1, xs, g, j =>
    if j.val % 2 = 0 then xFFTU m (foldX m xs) (evenPU m g) (hi2 m j)
    else xFFTU m (foldX m xs) (oddPU m xs g) (hi2 m j)

theorem xFFTU_succ (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) (j : Fin (2 ^ (m + 1))) :
    xFFTU (m + 1) xs g j =
      if j.val % 2 = 0 then xFFTU m (foldX m xs) (evenPU m g) (hi2 m j)
      else xFFTU m (foldX m xs) (oddPU m xs g) (hi2 m j) := rfl

def oddPCU (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int) : Fin (2 ^ n) → Int :=
  fun i => ((f (lo2 n i) - f (rev2 n i)) * fInv (D (lo2 n i)).2) % pM31Int

def cFFTU (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int) (j : Fin (2 ^ (n + 1))) : Int :=
  if j.val % 2 = 0 then xFFTU n (xsC n D) (evenPU n f) (hi2 n j) else xFFTU n (xsC n D) (oddPCU n D f) (hi2 n j)

/-! ### The twiddle relation (explicit hypothesis at every fold) -/

def goodXU : (m : Nat) → (Fin (2 ^ m) → Int) → Prop
  | 0, _ => True
  | m + 1, xs => (∀ i, (2 * fInv (2 * xs (lo2 m i))) % pM31Int = fInv (xs (lo2 m i))) ∧ goodXU m (foldX m xs)

def goodCU (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) : Prop :=
  (∀ i, (2 * fInv (2 * (D (lo2 n i)).2)) % pM31Int = fInv (D (lo2 n i)).2) ∧ goodXU n (xsC n D)

/-! ### One unscaled fold is twice the scaled one -/

theorem evenPU_eq (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) :
    evenPU m g = fun i => (2 * evenP m g i) % pM31Int := funext fun i => by
  show (g (lo2 m i) + g (rev2 m i)) % pM31Int = (2 * (((g (lo2 m i) + g (rev2 m i)) * inv2) % pM31Int)) % pM31Int
  rw [cm_mul_emod_inner, Int.mul_left_comm, Int.mul_emod, inv2_ok, Int.mul_one, Int.emod_emod]

theorem oddPU_eq (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int)
    (hrel : ∀ i, (2 * fInv (2 * xs (lo2 m i))) % pM31Int = fInv (xs (lo2 m i))) :
    oddPU m xs g = fun i => (2 * oddP m xs g i) % pM31Int := funext fun i => by
  show ((g (lo2 m i) - g (rev2 m i)) * fInv (xs (lo2 m i))) % pM31Int =
    (2 * (((g (lo2 m i) - g (rev2 m i)) * fInv (2 * xs (lo2 m i))) % pM31Int)) % pM31Int
  rw [cm_mul_emod_inner, Int.mul_left_comm, ← cm_mul_emod_inner _ (2 * fInv (2 * xs (lo2 m i))), hrel i]

theorem scale_step (m : Nat) (X : Int) :
    ((2 : Int) ^ m * ((2 * X) % pM31Int)) % pM31Int = ((2 : Int) ^ (m + 1) * X) % pM31Int := by
  rw [cm_mul_emod_inner, ← Int.mul_assoc, ← Int.pow_succ]

/-- **Scale lemma, x-FFT, every size**: unscaled = 2^m times scaled (mod p), under the twiddle relation. -/
theorem xFFTU_eq : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int), goodXU m xs →
    ∀ (g : Fin (2 ^ m) → Int) (k : Fin (2 ^ m)), xFFTU m xs g k = ((2 : Int) ^ m * xFFT m xs g k) % pM31Int := by
  intro m
  induction m with
  | zero =>
    intro xs _ g k
    show g ⟨0, by decide⟩ % pM31Int = ((2 : Int) ^ 0 * (g ⟨0, by decide⟩ % pM31Int)) % pM31Int
    rw [Int.pow_zero, Int.one_mul, Int.emod_emod]
  | succ m ih =>
    intro xs hg g k
    obtain ⟨hrel, hrest⟩ := hg
    rw [xFFTU_succ, xFFT_succ, evenPU_eq, oddPU_eq m xs g hrel]
    by_cases hk : k.val % 2 = 0
    · rw [ite_eq_left hk, ite_eq_left hk, ih (foldX m xs) hrest, xFFT_smul, scale_step]
    · rw [ite_eq_right hk, ite_eq_right hk, ih (foldX m xs) hrest, xFFT_smul, scale_step]

/-- **Scale lemma, circle FFT, every size**: unscaled = 2^(n+1) times scaled (mod p), for every input. -/
theorem cFFTU_eq (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (hD : goodCU n D) (f : Fin (2 ^ (n + 1)) → Int)
    (j : Fin (2 ^ (n + 1))) : cFFTU n D f j = ((2 : Int) ^ (n + 1) * cFFT n D f j) % pM31Int := by
  obtain ⟨hrel, hgx⟩ := hD
  have ho : oddPCU n D f = fun i => (2 * oddPC n D f i) % pM31Int := funext fun i => by
    show ((f (lo2 n i) - f (rev2 n i)) * fInv (D (lo2 n i)).2) % pM31Int =
      (2 * (((f (lo2 n i) - f (rev2 n i)) * fInv (2 * (D (lo2 n i)).2)) % pM31Int)) % pM31Int
    rw [cm_mul_emod_inner, Int.mul_left_comm, ← cm_mul_emod_inner _ (2 * fInv (2 * (D (lo2 n i)).2)), hrel i]
  unfold cFFTU cFFT
  rw [evenPU_eq, ho]
  by_cases hj : j.val % 2 = 0
  · rw [ite_eq_left hj, ite_eq_left hj, xFFTU_eq n (xsC n D) hgx, xFFT_smul, scale_step]
  · rw [ite_eq_right hj, ite_eq_right hj, xFFTU_eq n (xsC n D) hgx, xFFT_smul, scale_step]

/-! ### N = 256: the twiddle relation by kernel decide, and the factor 256 -/

def goodXUb : (m : Nat) → (Fin (2 ^ m) → Int) → Bool
  | 0, _ => true
  | m + 1, xs => decide (∀ i : Fin (2 ^ m), (2 * fInv (2 * xs (lo2 m i))) % pM31Int = fInv (xs (lo2 m i))) &&
      goodXUb m (foldX m xs)

theorem goodXU_of_b : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int), goodXUb m xs = true → goodXU m xs := by
  intro m
  induction m with
  | zero => intro _ _; trivial
  | succ m ih =>
    intro xs h
    simp only [goodXUb, Bool.and_eq_true, decide_eq_true_eq] at h
    unfold goodXU
    exact ⟨h.1, ih _ h.2⟩

def goodCUb (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) : Bool :=
  decide (∀ i : Fin (2 ^ n), (2 * fInv (2 * (D (lo2 n i)).2)) % pM31Int = fInv (D (lo2 n i)).2) && goodXUb n (xsC n D)

theorem goodCU_of_b (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (h : goodCUb n D = true) : goodCU n D := by
  simp only [goodCUb, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold goodCU
  exact ⟨h.1, goodXU_of_b n _ h.2⟩

theorem goodCU256 : goodCU 7 D256 := goodCU_of_b 7 D256 (by decide +kernel)

theorem two_pow_eight : (2 : Int) ^ (7 + 1) = 256 := by decide

/-- **N = 256 scale lemma**: the unscaled circle FFT is 256 times the per-layer-1/2 circle FFT (mod p), for every input. -/
theorem fftU256_eq (f : Fin (2 ^ (7 + 1)) → Int) (j : Fin (2 ^ (7 + 1))) :
    cFFTU 7 D256 f j = (256 * cFFT 7 D256 f j) % pM31Int := by
  rw [cFFTU_eq 7 D256 goodCU256 f j, two_pow_eight]

end ZKFieldOMMAM31Circle
