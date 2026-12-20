/-
ZKFieldOMMAM31CircleGen3 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleGen2

namespace ZKFieldOMMAM31Circle

open ZKFieldOMMA ZKFieldOMMAM31C256 ZKFieldOMMAM31Param

/-! ### Index maps for one fold of a set of size 2^(m+1) -/

def lo2 (m : Nat) (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) := ⟨i.val, by have := i.isLt; rw [Nat.pow_succ]; omega⟩

def rev2 (m : Nat) (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨2 ^ (m + 1) - 1 - i.val, by have := Nat.two_pow_pos (m + 1); omega⟩

def hi2 (m : Nat) (j : Fin (2 ^ (m + 1))) : Fin (2 ^ m) :=
  ⟨j.val / 2, by
    have hj := j.isLt
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    omega⟩

/-! ### One fold: the folded x-set and the even / odd parts -/

def foldX (m : Nat) (xs : Fin (2 ^ (m + 1)) → Int) : Fin (2 ^ m) → Int := fun i => v2M (xs (lo2 m i))

def evenP (m : Nat) (g : Fin (2 ^ (m + 1)) → Int) : Fin (2 ^ m) → Int :=
  fun i => ((g (lo2 m i) + g (rev2 m i)) * inv2) % pM31Int

def oddP (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) : Fin (2 ^ m) → Int :=
  fun i => ((g (lo2 m i) - g (rev2 m i)) * fInv (2 * xs (lo2 m i))) % pM31Int

/-! ### The recursive x-FFT and the circle FFT (n-generic) -/

def xFFT : (m : Nat) → (Fin (2 ^ m) → Int) → (Fin (2 ^ m) → Int) → Fin (2 ^ m) → Int
  | 0, _, g, _ => g ⟨0, by decide⟩ % pM31Int
  | m + 1, xs, g, j =>
    if j.val % 2 = 0 then xFFT m (foldX m xs) (evenP m g) (hi2 m j)
    else xFFT m (foldX m xs) (oddP m xs g) (hi2 m j)

theorem xFFT_succ (m : Nat) (xs g : Fin (2 ^ (m + 1)) → Int) (j : Fin (2 ^ (m + 1))) :
    xFFT (m + 1) xs g j =
      if j.val % 2 = 0 then xFFT m (foldX m xs) (evenP m g) (hi2 m j) else xFFT m (foldX m xs) (oddP m xs g) (hi2 m j) := rfl

def xsC (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) : Fin (2 ^ n) → Int := fun i => (D (lo2 n i)).1

def oddPC (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int) : Fin (2 ^ n) → Int :=
  fun i => ((f (lo2 n i) - f (rev2 n i)) * fInv (2 * (D (lo2 n i)).2)) % pM31Int

def cFFT (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (f : Fin (2 ^ (n + 1)) → Int) (j : Fin (2 ^ (n + 1))) : Int :=
  if j.val % 2 = 0 then xFFT n (xsC n D) (evenP n f) (hi2 n j) else xFFT n (xsC n D) (oddPC n D f) (hi2 n j)

/-! ### The domain hypotheses (note c: nonzero twiddle coordinates at every fold, as explicit hypotheses) -/

def goodX : (m : Nat) → (Fin (2 ^ m) → Int) → Prop
  | 0, _ => True
  | m + 1, xs => (∀ i, xs (rev2 m i) = (-xs (lo2 m i)) % pM31Int) ∧
      (∀ i, (2 * xs (lo2 m i) * fInv (2 * xs (lo2 m i))) % pM31Int = 1) ∧ goodX m (foldX m xs)

def goodC (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) : Prop :=
  (∀ i, D (rev2 n i) = ((D (lo2 n i)).1, (-(D (lo2 n i)).2) % pM31Int)) ∧
    (∀ i, (2 * (D (lo2 n i)).2 * fInv (2 * (D (lo2 n i)).2)) % pM31Int = 1) ∧ goodX n (xsC n D)

/-! ### Index facts -/

theorem idx2_hi2_even (m : Nat) (j : Fin (2 ^ (m + 1))) (h : j.val % 2 = 0) : idx2 m (hi2 m j) 0 = j :=
  Fin.ext (by rw [idx2_zero_val]; show 2 * (j.val / 2) = j.val; omega)

theorem idx2_hi2_odd (m : Nat) (j : Fin (2 ^ (m + 1))) (h : ¬ (j.val % 2 = 0)) : idx2 m (hi2 m j) 1 = j :=
  Fin.ext (by rw [idx2_one_val]; show 2 * (j.val / 2) + 1 = j.val; omega)

theorem hi2_idx2 (m : Nat) (a : Fin (2 ^ m)) (e : Fin 2) : hi2 m (idx2 m a e) = a :=
  Fin.ext (by show (2 * a.val + e.val) / 2 = a.val; have := e.isLt; omega)

theorem idx2_parity0 (m : Nat) (a : Fin (2 ^ m)) : (idx2 m a 0).val % 2 = 0 := by
  rw [idx2_zero_val]; omega

theorem idx2_parity1 (m : Nat) (a : Fin (2 ^ m)) : ¬ ((idx2 m a 1).val % 2 = 0) := by
  rw [idx2_one_val]; omega

/-- Every index of a set of size 2^(m+1) is lo2 or rev2 of an index of size 2^m. -/
theorem lo_or_rev (m : Nat) (k : Fin (2 ^ (m + 1))) : (∃ i, k = lo2 m i) ∨ (∃ i, k = rev2 m i) := by
  by_cases hk : k.val < 2 ^ m
  · exact Or.inl ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
  · have hK := k.isLt
    have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    have hi : 2 ^ (m + 1) - 1 - k.val < 2 ^ m := by omega
    refine Or.inr ⟨⟨2 ^ (m + 1) - 1 - k.val, hi⟩, Fin.ext ?_⟩
    show k.val = 2 ^ (m + 1) - 1 - (2 ^ (m + 1) - 1 - k.val)
    omega

/-! ### FFT ∘ E = identity (x-FFT, every size) -/

theorem xFFT_inv : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int), goodX m xs →
    ∀ (c : Fin (2 ^ m) → Int) (k : Fin (2 ^ m)), xFFT m xs (fun i => evalX m c (xs i)) k = c k % pM31Int := by
  intro m
  induction m with
  | zero =>
    intro xs _ c k
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; have h1 : (2 : Nat) ^ 0 = 1 := rfl; omega)
    subst hk
    show ((c ⟨0, by decide⟩ * 1) % pM31Int) % pM31Int = c ⟨0, by decide⟩ % pM31Int
    rw [Int.mul_one, Int.emod_emod]
  | succ m ih =>
    intro xs hg c j
    obtain ⟨hpair, hnz, hrest⟩ := hg
    have he : evenP m (fun i => evalX (m + 1) c (xs i)) = fun i => evalX m (fun a => c (idx2 m a 0)) (foldX m xs i) :=
      funext fun i => by
        show ((evalX (m + 1) c (xs (lo2 m i)) + evalX (m + 1) c (xs (rev2 m i))) * inv2) % pM31Int =
          evalX m (fun a => c (idx2 m a 0)) (v2M (xs (lo2 m i)))
        rw [hpair i]
        exact pair_evenX m c (xs (lo2 m i))
    have ho : oddP m xs (fun i => evalX (m + 1) c (xs i)) = fun i => evalX m (fun a => c (idx2 m a 1)) (foldX m xs i) :=
      funext fun i => by
        show ((evalX (m + 1) c (xs (lo2 m i)) - evalX (m + 1) c (xs (rev2 m i))) * fInv (2 * xs (lo2 m i))) % pM31Int =
          evalX m (fun a => c (idx2 m a 1)) (v2M (xs (lo2 m i)))
        rw [hpair i]
        exact pair_oddX m c (xs (lo2 m i)) _ (hnz i)
    rw [xFFT_succ, he, ho]
    by_cases hj : j.val % 2 = 0
    · rw [ite_eq_left hj, ih (foldX m xs) hrest (fun a => c (idx2 m a 0)) (hi2 m j), idx2_hi2_even m j hj]
    · rw [ite_eq_right hj, ih (foldX m xs) hrest (fun a => c (idx2 m a 1)) (hi2 m j), idx2_hi2_odd m j hj]

/-! ### E ∘ FFT = identity (x-FFT, every size) -/

theorem xFFT_left : ∀ (m : Nat) (xs : Fin (2 ^ m) → Int), goodX m xs →
    ∀ (g : Fin (2 ^ m) → Int) (k : Fin (2 ^ m)), evalX m (xFFT m xs g) (xs k) = g k % pM31Int := by
  intro m
  induction m with
  | zero =>
    intro xs _ g k
    have hk : k = ⟨0, by decide⟩ := Fin.ext (by have := k.isLt; have h1 : (2 : Nat) ^ 0 = 1 := rfl; omega)
    subst hk
    show ((g ⟨0, by decide⟩ % pM31Int * 1) % pM31Int) = g ⟨0, by decide⟩ % pM31Int
    rw [Int.mul_one, Int.emod_emod]
  | succ m ih =>
    intro xs hg g k
    obtain ⟨hpair, hnz, hrest⟩ := hg
    have he : (fun a => xFFT (m + 1) xs g (idx2 m a 0)) = xFFT m (foldX m xs) (evenP m g) := funext fun a => by
      show xFFT (m + 1) xs g (idx2 m a 0) = xFFT m (foldX m xs) (evenP m g) a
      rw [xFFT_succ, ite_eq_left (idx2_parity0 m a), hi2_idx2]
    have ho : (fun a => xFFT (m + 1) xs g (idx2 m a 1)) = xFFT m (foldX m xs) (oddP m xs g) := funext fun a => by
      show xFFT (m + 1) xs g (idx2 m a 1) = xFFT m (foldX m xs) (oddP m xs g) a
      rw [xFFT_succ, ite_eq_right (idx2_parity1 m a), hi2_idx2]
    have hE : ∀ i, evalX m (xFFT m (foldX m xs) (evenP m g)) (v2M (xs (lo2 m i))) = evenP m g i % pM31Int :=
      fun i => ih (foldX m xs) hrest (evenP m g) i
    have hO : ∀ i, evalX m (xFFT m (foldX m xs) (oddP m xs g)) (v2M (xs (lo2 m i))) = oddP m xs g i % pM31Int :=
      fun i => ih (foldX m xs) hrest (oddP m xs g) i
    rcases lo_or_rev m k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [evalX_split, he, ho, hE, hO, mod_lin]
      exact recomb_plus _ _ _ _ (hnz i)
    · rw [hpair i, evalX_split, v2M_neg, he, ho, hE, hO, alg_negpart, mod_lin_sub, ← alg_negpart]
      exact recomb_minus _ _ _ _ (hnz i)

/-! ### The circle FFT: both directions (every size) -/

theorem evalC_pair (n : Nat) (c : Fin (2 ^ (n + 1)) → Int) (x y : Int) :
    evalC n c (x, y) = (evalX n (fun a => c (idx2 n a 0)) x + y * evalX n (fun a => c (idx2 n a 1)) x) % pM31Int :=
  evalC_split n c (x, y)

/-- **FFT ∘ E = identity**, for every size 2^(n+1) and every coefficient vector, under the domain hypotheses. -/
theorem cFFT_inv (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (hD : goodC n D) (c : Fin (2 ^ (n + 1)) → Int)
    (j : Fin (2 ^ (n + 1))) : cFFT n D (fun k => evalC n c (D k)) j = c j % pM31Int := by
  obtain ⟨hpair, hnz, hgx⟩ := hD
  have he : evenP n (fun k => evalC n c (D k)) = fun i => evalX n (fun a => c (idx2 n a 0)) (xsC n D i) :=
    funext fun i => by
      show ((evalC n c (D (lo2 n i)) + evalC n c (D (rev2 n i))) * inv2) % pM31Int =
        evalX n (fun a => c (idx2 n a 0)) (D (lo2 n i)).1
      rw [hpair i]
      exact pair_evenC n c (D (lo2 n i))
  have ho : oddPC n D (fun k => evalC n c (D k)) = fun i => evalX n (fun a => c (idx2 n a 1)) (xsC n D i) :=
    funext fun i => by
      show ((evalC n c (D (lo2 n i)) - evalC n c (D (rev2 n i))) * fInv (2 * (D (lo2 n i)).2)) % pM31Int =
        evalX n (fun a => c (idx2 n a 1)) (D (lo2 n i)).1
      rw [hpair i]
      exact pair_oddC n c (D (lo2 n i)) _ (hnz i)
  unfold cFFT
  rw [he, ho]
  by_cases hj : j.val % 2 = 0
  · rw [ite_eq_left hj, xFFT_inv n (xsC n D) hgx (fun a => c (idx2 n a 0)) (hi2 n j), idx2_hi2_even n j hj]
  · rw [ite_eq_right hj, xFFT_inv n (xsC n D) hgx (fun a => c (idx2 n a 1)) (hi2 n j), idx2_hi2_odd n j hj]

/-- **E ∘ FFT = identity**, for every size 2^(n+1) and every value vector, under the domain hypotheses. -/
theorem cFFT_left (n : Nat) (D : Fin (2 ^ (n + 1)) → Int × Int) (hD : goodC n D) (f : Fin (2 ^ (n + 1)) → Int)
    (k : Fin (2 ^ (n + 1))) : evalC n (cFFT n D f) (D k) = f k % pM31Int := by
  obtain ⟨hpair, hnz, hgx⟩ := hD
  have he : (fun a => cFFT n D f (idx2 n a 0)) = xFFT n (xsC n D) (evenP n f) := funext fun a => by
    show cFFT n D f (idx2 n a 0) = xFFT n (xsC n D) (evenP n f) a
    unfold cFFT
    rw [ite_eq_left (idx2_parity0 n a), hi2_idx2]
  have ho : (fun a => cFFT n D f (idx2 n a 1)) = xFFT n (xsC n D) (oddPC n D f) := funext fun a => by
    show cFFT n D f (idx2 n a 1) = xFFT n (xsC n D) (oddPC n D f) a
    unfold cFFT
    rw [ite_eq_right (idx2_parity1 n a), hi2_idx2]
  have hE : ∀ i, evalX n (xFFT n (xsC n D) (evenP n f)) (D (lo2 n i)).1 = evenP n f i % pM31Int :=
    fun i => xFFT_left n (xsC n D) hgx (evenP n f) i
  have hO : ∀ i, evalX n (xFFT n (xsC n D) (oddPC n D f)) (D (lo2 n i)).1 = oddPC n D f i % pM31Int :=
    fun i => xFFT_left n (xsC n D) hgx (oddPC n D f) i
  rcases lo_or_rev n k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [evalC_split, he, ho, hE, hO, mod_lin]
    exact recomb_plus _ _ _ _ (hnz i)
  · rw [hpair i, evalC_pair, he, ho, hE, hO, alg_negpart, mod_lin_sub, ← alg_negpart]
    exact recomb_minus _ _ _ _ (hnz i)

end ZKFieldOMMAM31Circle
