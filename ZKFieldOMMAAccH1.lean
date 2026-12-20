/-
ZKFieldOMMAAccH1 — Pure-Init Lean 4.37.0 formalization.
Copyright (c) 2026 Keven Crick. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

import ZKFieldOMMAAccOrder
import Field

namespace ZKFieldOMMAAccH1

open ZKFieldOMMAAcc

/-! ### (3) Closed control: one count below the r13 window fails; a balanced tree at the window succeeds -/

/-- A balanced tree of 2^k leaves, all equal to v, one rounding rd at every node. -/
def balT (rd : Int → Int) (v : Int) : Nat → AccTree
  | 0 => .leaf v
  | k + 1 => .node rd (balT rd v k) (balT rd v k)

/-- 9 balanced blocks of 2048 leaves (18432 leaves), joined by a chain of nodes. -/
def chain9 (rd : Int → Int) : Nat → AccTree
  | 0 => balT rd 64 11
  | n + 1 => .node rd (balT rd 64 11) (chain9 rd n)

def rd13good (z : Int) : Int := if -1179648 ≤ z ∧ z ≤ 1179648 then z else 0

def rd13bad (z : Int) : Int := if -1179647 ≤ z ∧ z ≤ 1179647 then z else 0

/-- Closed spot (kernel) directly after the definitions: 18432 atoms of 64 (sum 1179648 = the r13 window). The tree is NOT
sequential. A rounding exact on [-1179648, 1179648] gives the exact sum; one exact only on [-1179647, 1179647] does not. -/
theorem r13_spot : treeEval (chain9 rd13good 8) = 1179648 ∧ treeEval (chain9 rd13bad 8) ≠ 1179648 ∧
    leafSum (chain9 rd13bad 8) = 1179648 ∧ nLeaves (chain9 rd13bad 8) = 18432 := by decide +kernel

/-! ### (1) Instantiation corollaries (the bucket bound as the identity window) -/

theorem r13_exact (T : AccTree) (hL : leavesBounded 64 T) (hn : nLeaves T ≤ 18432) (hR : RoundOK 1179648 T) :
    treeEval T = leafSum T :=
  acc_exact 1179648 64 (by decide +kernel) T hL (by omega) hR

theorem r256_exact_4 (T : AccTree) (hL : leavesBounded 16384 T) (hn : nLeaves T ≤ 4 * 32767)
    (hR : RoundOK 2147483647 T) : treeEval T = leafSum T :=
  acc_exact 2147483647 16384 (by decide +kernel) T hL (by omega) hR

theorem r256_exact_3 (T : AccTree) (hL : leavesBounded 16384 T) (hn : nLeaves T ≤ 3 * 43690)
    (hR : RoundOK 2147483647 T) : treeEval T = leafSum T :=
  acc_exact 2147483647 16384 (by decide +kernel) T hL (by omega) hR

theorem r256_exact_1 (T : AccTree) (hL : leavesBounded 16384 T) (hn : nLeaves T ≤ 1 * 131071)
    (hR : RoundOK 2147483647 T) : treeEval T = leafSum T :=
  acc_exact 2147483647 16384 (by decide +kernel) T hL (by omega) hR

theorem crt_exact (T : AccTree) (hL : leavesBounded 16384 T) (hn : nLeaves T ≤ 131071)
    (hR : RoundOK 2147483647 T) : treeEval T = leafSum T :=
  acc_exact 2147483647 16384 (by decide +kernel) T hL (by omega) hR

/-! ### (2) The bridge to Exact -/

def leafList : AccTree → List Int
  | .leaf v => [v]
  | .node _ l r => leafList l ++ leafList r

theorem leafSum_list : ∀ T : AccTree, leafSum T = (leafList T).sum
  | .leaf v => by simp [leafSum, leafList]
  | .node _ l r => by
    show leafSum l + leafSum r = (leafList l ++ leafList r).sum
    rw [List.sum_append, leafSum_list l, leafSum_list r]

theorem nLeaves_list : ∀ T : AccTree, nLeaves T = ((leafList T).length : Int)
  | .leaf _ => by simp [nLeaves, leafList]
  | .node _ l r => by
    show nLeaves l + nLeaves r = (((leafList l ++ leafList r).length : Nat) : Int)
    rw [List.length_append, nLeaves_list l, nLeaves_list r]
    omega

theorem leaves_mem_bounded (M : Int) : ∀ T : AccTree, (∀ v ∈ leafList T, -M ≤ v ∧ v ≤ M) → leavesBounded M T
  | .leaf v, h => h v (by simp [leafList])
  | .node _ l r, h => by
    show leavesBounded M l ∧ leavesBounded M r
    exact ⟨leaves_mem_bounded M l (fun v hv => h v (List.mem_append_left _ hv)),
      leaves_mem_bounded M r (fun v hv => h v (List.mem_append_right _ hv))⟩

theorem perm_sum_int {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.sum_cons, ih]
  | swap x y l => simp only [List.sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- Exact.Exact24 implies the bridge's contract window. -/
theorem exact24_contract (wb : Int → Int) (hw : Exact.Exact24 wb) :
    ∀ z, -10616832 ≤ z ∧ z ≤ 10616832 → wb z = z :=
  fun z hz => hw z (by omega) (by omega)

/-- **Any contract-meeting tree over a bucket's items computes Exact.raw.** -/
theorem tree_raw (ts : List Exact.Term) (h : ∀ t ∈ ts, Exact.limited t) (len : ts.length ≤ 165888) (T : AccTree)
    (hT : (leafList T).Perm (ts.map Prod.snd)) (hR : RoundOK 10616832 T) : treeEval T = Exact.raw ts := by
  have hlen := hT.length_eq
  rw [List.length_map] at hlen
  have hb : leavesBounded 64 T := leaves_mem_bounded 64 T (fun v hv => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (hT.mem_iff.mp hv)
    exact h t ht)
  have hn : nLeaves T ≤ 165888 := by rw [nLeaves_list]; omega
  calc treeEval T = leafSum T := acc_exact 10616832 64 (by decide +kernel) T hb (by omega) hR
    _ = (leafList T).sum := leafSum_list T
    _ = (ts.map Prod.snd).sum := perm_sum_int hT
    _ = Exact.raw ts := rfl

/-- A bucket's write with its accumulation given by a tree. -/
def treeWrite (p : Int) (Tb : Exact.Bucket → AccTree) (b : Exact.Bucket) : Int := (13 ^ b.exponent % p) * treeEval (Tb b)

/-- The tree for bucket b sums exactly its items (as a multiset) and meets the contract. -/
def TreeFor (Tb : Exact.Bucket → AccTree) (b : Exact.Bucket) : Prop :=
  (leafList (Tb b)).Perm (b.items.map Prod.snd) ∧ RoundOK 10616832 (Tb b)

theorem collectT (p : Int) (Tb : Exact.Bucket → AccTree) (bs : List Exact.Bucket)
    (align : ∀ b ∈ bs, Exact.aligned b)
    (len : (bs.flatMap Exact.Bucket.items).length ≤ 165888)
    (bound : ∀ t ∈ bs.flatMap Exact.Bucket.items, Exact.limited t)
    (hT : ∀ b ∈ bs, TreeFor Tb b) :
    (bs.map (treeWrite p Tb)).sum % p = Exact.eval (bs.flatMap Exact.Bucket.items) % p := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons, List.length_append] at len
    rw [List.flatMap_cons] at bound
    have tail := ih (fun z hz => align z (by simp [hz])) (by omega)
        (fun t ht => bound t (List.mem_append_right _ ht)) (fun z hz => hT z (by simp [hz]))
    have hb := hT b (by simp)
    rw [List.flatMap_cons, Exact.cat, List.map_cons, List.sum_cons, Int.add_emod, tail]
    rw [treeWrite, tree_raw b.items (fun t ht => bound t (List.mem_append_left _ ht)) (by omega) (Tb b) hb.1 hb.2]
    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod, ← Int.add_emod, Exact.group_value _ _ (align b (by simp))]

/-- **Exact.exact_mod with the order-free contract in place of Exact.Exact24.** -/
theorem exact_modT (p : Int) (hp : 1 < p ∧ p ≤ 2147483647) (ls : List Exact.Lane)
    (inputs : ∀ l ∈ ls, Exact.ok p l) (k : ls.length ≤ 2048)
    (bs : List Exact.Bucket) (align : ∀ b ∈ bs, Exact.aligned b)
    (plan : (bs.flatMap Exact.Bucket.items).Perm (ls.flatMap (Exact.atoms p)))
    (Tb : Exact.Bucket → AccTree) (hT : ∀ b ∈ bs, TreeFor Tb b) :
    (bs.map (treeWrite p Tb)).sum % p = Exact.dot ls % p := by
  have len := plan.length_eq
  rw [Exact.count] at len
  rw [collectT p Tb bs align (by omega) (fun t ht => Exact.limits _ _ t (plan.mem_iff.mp ht)) hT,
    Exact.ordered plan, Exact.expand p ls hp inputs]

/-- **Exact.execute with the order-free contract in place of Exact.Exact24.** -/
theorem executeT (p : Int) (hp : p = 2147483647 ∨ p = 2013265921) (ls : List Exact.Lane)
    (inputs : ∀ l ∈ ls, Exact.ok p l) (k : ls.length ≤ 2048)
    (Tb : Exact.Bucket → AccTree) (hT : ∀ b ∈ Exact.bins (ls.flatMap (Exact.atoms p)), TreeFor Tb b) :
    ((Exact.bins (ls.flatMap (Exact.atoms p))).map (treeWrite p Tb)).sum % p = Exact.dot ls % p := by
  obtain ⟨a, b⟩ := Exact.bins_ok (ls.flatMap (Exact.atoms p))
  exact exact_modT p (by omega) ls inputs k _ a b Tb hT

end ZKFieldOMMAAccH1
