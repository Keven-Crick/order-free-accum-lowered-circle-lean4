/-
ZKFieldOMMAAccOrder — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAM31CircleLow

namespace ZKFieldOMMAAcc

open ZKFieldOMMA

/-! ### The accumulator model -/

/-- A summation tree: leaves are terms; every internal node carries its own rounding function. -/
inductive AccTree where
  | leaf (v : Int)
  | node (rd : Int → Int) (l r : AccTree)

/-- What the hardware computes: each node rounds the sum of its children. -/
def treeEval : AccTree → Int
  | .leaf v => v
  | .node rd l r => rd (treeEval l + treeEval r)

/-- The exact sum of the leaves. -/
def leafSum : AccTree → Int
  | .leaf v => v
  | .node _ l r => leafSum l + leafSum r

def nLeaves : AccTree → Int
  | .leaf _ => 1
  | .node _ l r => nLeaves l + nLeaves r

def leavesBounded (M : Int) : AccTree → Prop
  | .leaf v => -M ≤ v ∧ v ≤ M
  | .node _ l r => leavesBounded M l ∧ leavesBounded M r

/-- The contract: every node's rounding is the identity on [-B, B]. -/
def RoundOK (B : Int) : AccTree → Prop
  | .leaf _ => True
  | .node rd l r => (∀ z, -B ≤ z ∧ z ≤ B → rd z = z) ∧ RoundOK B l ∧ RoundOK B r

/-- A pairwise (balanced) 16-leaf tree with one rounding rd at every node. -/
def pwShape (rd : Int → Int) (u : Fin 16 → Int) : AccTree :=
  .node rd
    (.node rd (.node rd (.node rd (.leaf (u 0)) (.leaf (u 1))) (.node rd (.leaf (u 2)) (.leaf (u 3))))
      (.node rd (.node rd (.leaf (u 4)) (.leaf (u 5))) (.node rd (.leaf (u 6)) (.leaf (u 7)))))
    (.node rd (.node rd (.node rd (.leaf (u 8)) (.leaf (u 9))) (.node rd (.leaf (u 10)) (.leaf (u 11))))
      (.node rd (.node rd (.leaf (u 12)) (.leaf (u 13))) (.node rd (.leaf (u 14)) (.leaf (u 15)))))

/-- Identity on [-256, 256], zero outside (a deliberately hostile rounding). -/
def rdGood (z : Int) : Int := if -256 ≤ z ∧ z ≤ 256 then z else 0

/-- Identity on [-128, 128] only: one bit short of the K = 16 requirement. -/
def rdBad (z : Int) : Int := if -128 ≤ z ∧ z ≤ 128 then z else 0

/-- Closed spot (kernel) directly after the model definitions: with sixteen products of 16 (sum 256), a rounding exact on
[-256, 256] gives 256, but one exact only on [-128, 128] does not (t - 1 = 7 bits fails); 16 leaves, exact leaf sum 256. -/
theorem acc_spot : treeEval (pwShape rdGood (fun _ => 16)) = 256 ∧ treeEval (pwShape rdBad (fun _ => 16)) ≠ 256 ∧
    leafSum (pwShape rdBad (fun _ => 16)) = 256 ∧ nLeaves (pwShape rdBad (fun _ => 16)) = 16 := by decide +kernel

/-! ### Exactness for every tree and every rounding meeting the contract -/

theorem nLeaves_pos : ∀ T : AccTree, 1 ≤ nLeaves T
  | .leaf _ => by show (1 : Int) ≤ 1; omega
  | .node _ l r => by
    have h1 := nLeaves_pos l
    have h2 := nLeaves_pos r
    show 1 ≤ nLeaves l + nLeaves r
    omega

theorem leafSum_bound (M : Int) (hM : 0 ≤ M) : ∀ T : AccTree, leavesBounded M T →
    -(M * nLeaves T) ≤ leafSum T ∧ leafSum T ≤ M * nLeaves T
  | .leaf v, h => by
    show -(M * 1) ≤ v ∧ v ≤ M * 1
    rw [Int.mul_one]; exact h
  | .node _ l r, h => by
    obtain ⟨hl, hr⟩ := h
    have a := leafSum_bound M hM l hl
    have b := leafSum_bound M hM r hr
    show -(M * (nLeaves l + nLeaves r)) ≤ leafSum l + leafSum r ∧ leafSum l + leafSum r ≤ M * (nLeaves l + nLeaves r)
    rw [Int.mul_add]
    omega

/-- **Order- and rounding-free exactness.** -/
theorem acc_exact (B M : Int) (hM : 0 ≤ M) : ∀ T : AccTree, leavesBounded M T → M * nLeaves T ≤ B → RoundOK B T →
    treeEval T = leafSum T
  | .leaf _, _, _, _ => rfl
  | .node rd l r, hLb, hB, hRo => by
    have bnd := leafSum_bound M hM (.node rd l r) hLb
    obtain ⟨hl, hr⟩ := hLb
    obtain ⟨hrd, hRl, hRr⟩ := hRo
    have hnl := nLeaves_pos l
    have hnr := nLeaves_pos r
    have h1 : M * nLeaves (.node rd l r) = M * nLeaves l + M * nLeaves r := Int.mul_add _ _ _
    have p1 := Int.mul_nonneg hM (by omega : (0 : Int) ≤ nLeaves l)
    have p2 := Int.mul_nonneg hM (by omega : (0 : Int) ≤ nLeaves r)
    have el := acc_exact B M hM l hl (by omega) hRl
    have er := acc_exact B M hM r hr (by omega) hRr
    have hs : leafSum (.node rd l r) = leafSum l + leafSum r := rfl
    show rd (treeEval l + treeEval r) = leafSum l + leafSum r
    rw [el, er]
    apply hrd
    omega

/-- K = 16 balanced-E2M1 limb dots: an 8-bit-exact accumulator (B = 2^8) suffices, any tree, any rounding. -/
theorem e2m1_tree_exact16 (T : AccTree) (hL : leavesBounded 16 T) (hn : nLeaves T ≤ 16) (hR : RoundOK 256 T) :
    treeEval T = leafSum T :=
  acc_exact 256 16 (by decide +kernel) T hL (by omega) hR

/-- K <= 128: an 11-bit-exact accumulator (B = 2^11, the significand precision of FP16) suffices. -/
theorem e2m1_tree_exact128 (T : AccTree) (hL : leavesBounded 16 T) (hn : nLeaves T ≤ 128) (hR : RoundOK 2048 T) :
    treeEval T = leafSum T :=
  acc_exact 2048 16 (by decide +kernel) T hL (by omega) hR

/-! ### Tree accumulators for the base's 16-term limb dot -/

theorem exact16_expand (a b : Fin 16 → Int) : exactDotK 16 a b =
    0 + a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 + a 4 * b 4 + a 5 * b 5 + a 6 * b 6 + a 7 * b 7 +
      a 8 * b 8 + a 9 * b 9 + a 10 * b 10 + a 11 * b 11 + a 12 * b 12 + a 13 * b 13 + a 14 * b 14 + a 15 * b 15 := rfl

/-- The accumulator a tree shape defines on a 16-term dot. -/
def shapeAcc (S : (Fin 16 → Int) → AccTree) (a b : Fin 16 → Int) : Int := treeEval (S (fun i => a i * b i))

/-- The contract an accumulator must meet on balanced-E2M1 limb vectors. -/
def AccOK (acc : (Fin 16 → Int) → (Fin 16 → Int) → Int) : Prop :=
  ∀ a b, (∀ i, IsSymBal8 (a i)) → (∀ i, IsSymBal8 (b i)) → acc a b = exactDotK 16 a b

theorem shapeAcc_ok (S : (Fin 16 → Int) → AccTree)
    (hcov : ∀ a b, leafSum (S (fun i => a i * b i)) = exactDotK 16 a b)
    (hn : ∀ u, nLeaves (S u) ≤ 16)
    (hbd : ∀ u, (∀ i, -16 ≤ u i ∧ u i ≤ 16) → leavesBounded 16 (S u))
    (hR : ∀ u, RoundOK 256 (S u)) : AccOK (shapeAcc S) := by
  intro a b ha hb
  have hu : ∀ i, -16 ≤ a i * b i ∧ a i * b i ≤ 16 := fun i => symBal8_mul_bound (ha i) (hb i)
  show treeEval (S (fun i => a i * b i)) = exactDotK 16 a b
  rw [e2m1_tree_exact16 _ (hbd _ hu) (hn _) (hR _), hcov]

theorem pw_covers (rd : Int → Int) (a b : Fin 16 → Int) :
    leafSum (pwShape rd (fun i => a i * b i)) = exactDotK 16 a b := by
  rw [exact16_expand]
  simp only [pwShape, leafSum]
  omega

theorem pw_n (rd : Int → Int) (u : Fin 16 → Int) : nLeaves (pwShape rd u) = 16 := rfl

theorem pw_bounded (rd : Int → Int) (u : Fin 16 → Int) (M : Int) (h : ∀ i, -M ≤ u i ∧ u i ≤ M) :
    leavesBounded M (pwShape rd u) := by
  simp only [pwShape, leavesBounded]
  exact ⟨⟨⟨⟨h 0, h 1⟩, ⟨h 2, h 3⟩⟩, ⟨⟨h 4, h 5⟩, ⟨h 6, h 7⟩⟩⟩,
    ⟨⟨⟨h 8, h 9⟩, ⟨h 10, h 11⟩⟩, ⟨⟨h 12, h 13⟩, ⟨h 14, h 15⟩⟩⟩⟩

theorem pw_round (rd : Int → Int) (hrd : ∀ z, -256 ≤ z ∧ z ≤ 256 → rd z = z) (u : Fin 16 → Int) :
    RoundOK 256 (pwShape rd u) := by
  simp only [pwShape, RoundOK]
  repeat' constructor
  all_goals exact hrd

/-- Non-vacuity: the pairwise tree with ANY rounding meeting the 8-bit contract is a valid accumulator. -/
theorem pw_acc_ok (rd : Int → Int) (hrd : ∀ z, -256 ≤ z ∧ z ≤ 256 → rd z = z) : AccOK (shapeAcc (pwShape rd)) :=
  shapeAcc_ok _ (pw_covers rd) (fun u => by have := pw_n rd u; omega) (fun u h => pw_bounded rd u 16 h) (pw_round rd hrd)

/-! ### The base's lowered kernel with a pluggable accumulator -/

/-- The base's lowered 16-point kernel, with its 121 limb dots computed by an arbitrary accumulator acc. -/
def loweredAcc (acc : (Fin 16 → Int) → (Fin 16 → Int) → Int) (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int)
    (r : Fin 16) : Int :=
  sum11 (fun la =>
    sum11 (fun lb =>
      (8 ^ (la.val + lb.val) : Int) * acc (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb)))

/-- **Any accumulator meeting the contract gives the base kernel's exact output.** -/
theorem lowered_acc_eq_base (acc : (Fin 16 → Int) → (Fin 16 → Int) → Int) (h : AccOK acc)
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int) (r : Fin 16) :
    loweredAcc acc W x r = loweredLimbMatVec16 guardSpec39_36 W x r := by
  have key : ∀ la lb : Fin 11,
      acc (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb) =
        evalGuardDotAcc guardSpec39_36 16 (fun c => decompBal8 (W r c) la) (fun c => decompBal8 (x c) lb) 0 := by
    intro la lb
    have ha : ∀ c : Fin 16, IsSymBal8 (decompBal8 (W r c) la) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (W r c) la)).1
    have hb : ∀ c : Fin 16, IsSymBal8 (decompBal8 (x c) lb) :=
      fun c => (canonBal8_implies_symBal8 (decompBal8_canon (x c) lb)).1
    rw [h _ _ ha hb, (k16_and_k64_limb_accumulator_exact.1 _ _ ha hb).2.2.2.2.2]
  unfold loweredAcc loweredLimbMatVec16
  simp only [key]

/-- Hence the exact 16x16 integer matrix-vector product, for every accumulator meeting the contract. -/
theorem lowered_acc_exact (acc : (Fin 16 → Int) → (Fin 16 → Int) → Int) (h : AccOK acc)
    (W : Fin 16 → Fin 16 → Int) (x : Fin 16 → Int)
    (hW : ∀ r c : Fin 16, minBal8_11 ≤ W r c ∧ W r c ≤ maxBal8_11)
    (hx : ∀ c : Fin 16, minBal8_11 ≤ x c ∧ x c ≤ maxBal8_11) (r : Fin 16) :
    loweredAcc acc W x r = sum16 (fun c => W r c * x c) := by
  rw [lowered_acc_eq_base acc h]
  exact loweredLimbMatVec16_eq_exact W x hW hx r

end ZKFieldOMMAAcc
