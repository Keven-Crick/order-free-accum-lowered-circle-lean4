/-
Copyright (c) 2026 Keven Crick
SPDX-License-Identifier: Apache-2.0
-/
import Init
namespace Exact
abbrev Term := Nat × Int
def value (t : Term) : Int := 13^t.1*t.2
def eval (xs : List Term) := (xs.map value).sum
theorem cat (a b : List Term) : eval (a++b) = eval a + eval b := by
  simp [eval, List.sum_append]
theorem cons (x : Term) (xs : List Term) : eval (x::xs) = value x + eval xs := rfl

-- The missing +/-5 is represented by -/+8 with a compensating carry.
def valid (x : Int) := -8 ≤ x ∧ x ≤ 8 ∧ x ≠ 5 ∧ x ≠ -5 ∧ x ≠ 7 ∧ x ≠ -7
def base (x : Int) := (x+6)%13-6
def carry (x : Int) := if base x=5 then (1:Int) else if base x= -5 then -1 else 0
def low (x : Int) := base x-13*carry x
def high (x : Int) := (x+6)/13+carry x
def digits : Nat → Nat → Int → List Term
  | 0, _, _ => []
  | n+1, i, x => (i,low x) :: digits n (i+1) (high x)

theorem split (x : Int) : low x+13*high x=x ∧ valid (low x) := by
  unfold low high valid carry base
  split
  · omega
  · split <;> omega
theorem residue (n : Nat) : (13:Int)^n % 3 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ,Int.mul_emod,ih]; decide
theorem reconstruct (n i : Nat) (x : Int) (h : -(13^n)<3*x ∧ 3*x<13^n) :
    eval (digits n i x) = 13^i*x := by
  induction n generalizing i x with
  | zero =>
    simp at h
    have : x = 0 := by omega
    simp [this,digits,eval]
  | succ n ih =>
    rw [Int.pow_succ] at h
    obtain ⟨a,b,c,_⟩ := split x
    have odd := residue n
    rw [digits,cons,ih _ _ (by omega)]
    simp only [value,Int.pow_succ,Int.mul_assoc]
    rw [← Int.mul_add,a]

theorem lengthD (n i : Nat) (x : Int) : (digits n i x).length = n := by
  induction n generalizing i x with
  | zero => rfl
  | succ n ih => simp [digits,ih]

def small (t : Term) := valid t.2
theorem validD (n i : Nat) (x : Int) : ∀ t ∈ digits n i x, small t := by
  induction n generalizing i x with
  | zero => simp [digits]
  | succ n ih =>
    intro t ht
    rw [digits,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact (split x).2
    · exact ih _ _ t ht

-- Twice the signed E2M1 number. Codes 1 and 3 are half-integers.
def enc (d : Int) : Nat :=
  let u := d.natAbs
  (if d<0 then 8 else 0) + (if u≤4 then u else if u=6 then 5 else 6)
def twice (c : Nat) : Int :=
  let mag : Int := match c%8 with
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 8 | _ => 12
  if c≥8 then -mag else mag

inductive Scale where | half | unit | double
-- Each operand stores d/2. The nominal factors 2^(1+e) and 2^(1-e)
-- cancel the two halves. UE4M3 zero-fraction bytes for 1, 2, 4.
def byte : Scale → Nat | .half => 56 | .unit => 64 | .double => 72
def inv : Scale → Scale | .half => .double | .unit => .unit | .double => .half
def factor (s : Scale) : Int := 2^((byte s)/8-7)
theorem reciprocal (s : Scale) : factor s * factor (inv s) = 4 := by
  cases s <;> decide
theorem integer_code (x : Int) (h : valid x) : twice (enc x) = x := by
  unfold valid at h
  have u : x = -8 ∨ x = -6 ∨ x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨
      x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8 := by omega
  rcases u with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def prod (s : Scale) (a b : Term) : Term :=
  (a.1+b.1, (twice (enc a.2)*factor s * (twice (enc b.2)*factor (inv s))) / 4)
theorem scaled (s : Scale) (a b : Term) (ha : small a) (hb : small b) :
    (prod s a b).2 = a.2*b.2 := by
  simp only [prod,integer_code a.2 ha,integer_code b.2 hb]
  have key : a.2*factor s*(b.2*factor (inv s)) =
       (factor s*factor (inv s))*(a.2*b.2) := by ac_rfl
  rw [key,reciprocal]
  omega

def cross (s : Scale) (a b : List Term) := a.flatMap (fun x => b.map (prod s x))
theorem row (s : Scale) (a : Term) (b : List Term) (ha : small a) (hb : ∀ y ∈ b, small y) :
    eval (b.map (prod s a)) = value a * eval b := by
  induction b with
  | nil => simp [eval]
  | cons x xs ih =>
    rw [List.map_cons,cons,cons,Int.mul_add,ih (fun y hy => hb y (by simp [hy]))]
    have hz := scaled s a x ha (hb x (by simp))
    unfold value
    rw [hz]
    simp only [prod,Int.pow_add]
    ac_rfl

theorem multiply (s : Scale) (a b : List Term)
    (ha : ∀ y ∈ a, small y) (hb : ∀ y ∈ b, small y) :
    eval (cross s a b) = eval a * eval b := by
  induction a with
  | nil => simp [cross,eval]
  | cons x xs ih =>
    change eval ((b.map (prod s x)) ++ cross s xs b) = _
    rw [cat,row _ _ _ (ha x (by simp)) hb,ih (fun y hy => ha y (by simp [hy])),cons,Int.add_mul]

structure Lane where
  x : Int
  y : Int
  scale : Scale

def center (p x : Int) := if x>p/2 then x-p else x
def ok (p : Int) (l : Lane) := 0≤l.x ∧ l.x<p ∧ 0≤l.y ∧ l.y<p
def atoms (p : Int) (l : Lane) :=
  cross l.scale (digits 9 0 (center p l.x)) (digits 9 0 (center p l.y))
theorem centered (p x : Int) (hp : 1<p ∧ p≤2147483647) (hx : 0≤x ∧ x<p) :
    eval (digits 9 0 (center p x)) = center p x ∧ center p x % p = x%p := by
  have e : (13:Int)^9 = 10604499373 := by decide
  have q : -(13^9)<3*center p x ∧ 3*center p x<13^9 := by
    rw [e]; unfold center; split <;> omega
  constructor
  · rw [reconstruct _ _ _ q]; simp
  · unfold center; split
    · rw [Int.sub_emod,Int.emod_self,Int.sub_zero,Int.emod_emod]
    · rfl

theorem lane (p : Int) (l : Lane) (hp : 1<p ∧ p≤2147483647) (h : ok p l) :
    eval (atoms p l) % p = (l.x*l.y)%p := by
  obtain ⟨hx,hy,hz,hu⟩ := h
  obtain ⟨a,b⟩ := centered p l.x hp ⟨hx,hy⟩
  obtain ⟨c,d⟩ := centered p l.y hp ⟨hz,hu⟩
  unfold atoms
  rw [multiply _ _ _ (validD _ _ _) (validD _ _ _),a,c,Int.mul_emod,b,d,← Int.mul_emod]

def dot (ls : List Lane) := (ls.map (fun l => l.x*l.y)).sum
theorem expand (p : Int) (ls : List Lane) (hp : 1<p ∧ p≤2147483647) (h : ∀ l ∈ ls, ok p l) :
    eval (ls.flatMap (atoms p)) % p = dot ls % p := by
  induction ls with
  | nil => rfl
  | cons l tl ih =>
    rw [List.flatMap_cons,cat,Int.add_emod,lane p l hp (h l (by simp)),ih (fun x m => h x (by simp [m])),
        ← Int.add_emod]
    rfl

-- Model the actual grouping condition. Every elementary product appears
-- exactly once and each bucket uses a single modular reconstruction weight.
def limited (t : Term) := -64 ≤ t.2 ∧ t.2 ≤ 64
theorem limits (p : Int) (ls : List Lane) : ∀ t ∈ ls.flatMap (atoms p), limited t := by
  intro t ht
  obtain ⟨l,_,hl⟩ := List.mem_flatMap.mp ht
  obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp hl
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
  have a := validD _ _ _ x hx
  have b := validD _ _ _ y hy
  unfold limited
  rw [scaled _ _ _ a b]
  unfold small valid at a b
  have a := And.intro a.1 a.2.1
  have b := And.intro b.1 b.2.1
  have nn : ∀ v w : Int, 0 ≤ v → v ≤ 8 → 0 ≤ w → w ≤ 8 → v*w ≤ 64 := by
    intro v w hv hV hw hW
    have := Int.mul_le_mul_of_nonneg_left hW hv
    omega
  by_cases l1 : 0 ≤ x.2
  · by_cases l2 : 0 ≤ y.2
    · exact ⟨by have := Int.mul_nonneg l1 l2; omega,nn _ _ l1 a.2 l2 b.2⟩
    · have u := nn x.2 (-y.2) l1 a.2 (by omega) (by omega)
      have v := Int.mul_nonneg l1 (show 0≤ -y.2 by omega)
      rw [Int.mul_neg] at u v
      omega
  · by_cases l2 : 0 ≤ y.2
    · have u := nn (-x.2) y.2 (by omega) (by omega) l2 b.2
      have v := Int.mul_nonneg (show 0≤ -x.2 by omega) l2
      rw [Int.neg_mul] at u v
      omega
    · have u := nn (-x.2) (-y.2) (by omega) (by omega) (by omega) (by omega)
      have v := Int.mul_nonneg (show 0≤ -x.2 by omega) (show 0≤ -y.2 by omega)
      rw [Int.neg_mul_neg] at u v
      omega

theorem cross_length (s : Scale) (a b : List Term) :
    (cross s a b).length = a.length*b.length := by
  induction a with
  | nil => simp [cross]
  | cons x xs ih =>
    unfold cross at *
    simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
theorem count (p : Int) (ls : List Lane) :
    (ls.flatMap (atoms p)).length = ls.length * 81 := by
  induction ls with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,atoms,cross_length,lengthD,lengthD,List.length_cons]
    omega

def raw (ts : List Term) := (ts.map Prod.snd).sum
theorem safe (ts : List Term) (h : ∀ t ∈ ts, limited t) :
    -(ts.length:Int)*64 ≤ raw ts ∧ raw ts ≤ (ts.length:Int)*64 := by
  induction ts with
  | nil => simp [raw]
  | cons a ts ih =>
    have ht := ih (fun y hy => h y (by simp [hy]))
    have ha := h a (by simp)
    unfold limited at ha
    change _ ≤ a.2 + raw ts ∧ a.2 + raw ts ≤ _
    rw [List.length_cons,Int.natCast_add_one]
    omega

-- Any arithmetic realization exact on this contiguous integer interval.
def Exact24 (wb : Int → Int) := ∀ x, -16777216 ≤ x → x ≤ 16777216 → wb x = x
def rounded (wb : Int → Int) : List Term → Int
  | [] => 0
  | t::ts => wb (t.2+rounded wb ts)
theorem before_store (wb : Int → Int) (hw : Exact24 wb) (ts : List Term)
    (h : ∀ t ∈ ts, limited t) (len : ts.length ≤ 165888) :
    rounded wb ts = raw ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have e := safe (a::ts) h
    rw [rounded,ih (fun t ht => h t (by simp [ht])) (by simp at len;omega)]
    change wb (raw (a::ts)) = _
    apply hw <;> omega

structure Bucket where
  exponent : Nat
  items : List Term
def aligned (b : Bucket) := ∀ t ∈ b.items, t.1=b.exponent
def write (p : Int) (wb : Int → Int) (b : Bucket) :=
  (13^b.exponent % p)*rounded wb b.items

theorem group_value (d : Nat) (ts : List Term) (h : ∀ t ∈ ts, t.1=d) :
    eval ts = 13^d * raw ts := by
  induction ts with
  | nil => simp [raw,eval]
  | cons a ts ih =>
    rw [cons,ih (fun t ht => h t (by simp [ht]))]
    change 13^a.1 * a.2 + _ = _ * (a.2+raw ts)
    rw [h a (by simp),Int.mul_add]

theorem ordered {a b : List Term} (h : a.Perm b) : eval a = eval b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [cons,cons,ih]
  | swap a b l => rw [cons,cons,cons,cons];omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem collect (p : Int) (wb : Int → Int) (hw : Exact24 wb) (bs : List Bucket)
    (align : ∀ b ∈ bs, aligned b)
    (len : (bs.flatMap Bucket.items).length ≤ 165888)
    (bound : ∀ t ∈ bs.flatMap Bucket.items, limited t) :
    (bs.map (write p wb)).sum % p = eval (bs.flatMap Bucket.items) % p := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append] at len
    rw [List.flatMap_cons] at bound
    have tail := ih (fun z hz => align z (by simp [hz])) (by omega)
        (fun t ht => bound t (List.mem_append_right _ ht))
    rw [List.flatMap_cons,cat,List.map_cons,List.sum_cons,Int.add_emod,tail]
    rw [write,before_store _ hw _ (fun t ht => bound t (List.mem_append_left _ ht)) (by omega)]
    rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod,← Int.add_emod,group_value _ _ (align b (by simp))]

theorem exact_mod (p : Int) (hp : 1<p ∧ p≤2147483647) (ls : List Lane)
    (inputs : ∀ l ∈ ls, ok p l) (k : ls.length ≤ 2048)
    (bs : List Bucket) (align : ∀ b ∈ bs, aligned b)
    (plan : (bs.flatMap Bucket.items).Perm (ls.flatMap (atoms p)))
    (wb : Int → Int) (hw : Exact24 wb) :
    (bs.map (write p wb)).sum % p = dot ls % p := by
  have len := plan.length_eq
  rw [count] at len
  rw [collect _ _ hw bs align (by omega) (fun t ht => limits _ _ t (plan.mem_iff.mp ht)),
      ordered plan, expand p ls hp inputs]

theorem anchors : 9*2048*64 < (2:Nat)^24 ∧
    81*2048*64*2147483647 < (2:Nat)^63 ∧
    (2147483647-1)%4 = (2:Nat) ∧ (2013265921-1)%256 = (0:Nat) := by decide
end Exact
#print axioms Exact.exact_mod

namespace Exact
def place (t : Term) : List Bucket → List Bucket
  | [] => [⟨t.1,[t]⟩]
  | b::bs => if t.1=b.exponent then ⟨b.exponent,t::b.items⟩::bs else b::place t bs
def bins (ts : List Term) := ts.foldr place []
def good (bs : List Bucket) := ∀ b ∈ bs, aligned b
theorem insert_ok (t : Term) (bs : List Bucket) (h : good bs) :
    good (place t bs) ∧ ((place t bs).flatMap Bucket.items).Perm (t::bs.flatMap Bucket.items) := by
  induction bs with
  | nil => cases t; simp [place,good,aligned]
  | cons b bs ih =>
    have a := h b (by simp)
    have r : good bs := fun x m => h x (by simp [m])
    rw [place]
    split
    next eq =>
      constructor
      · intro y hy
        rw [List.mem_cons] at hy
        rcases hy with rfl | hy
        · change ∀ z ∈ t::b.items, z.1=b.exponent
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact eq
          · exact a z hz
        · exact r y hy
      · simp
    next =>
      obtain ⟨u,v⟩ := ih r
      constructor
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact a
        · exact u y hy
      · rw [List.flatMap_cons,List.flatMap_cons]
        exact (v.append_left b.items).trans List.perm_middle
theorem bins_ok (ts : List Term) :
    good (bins ts) ∧ ((bins ts).flatMap Bucket.items).Perm ts := by
  induction ts with
  | nil => simp [bins,good]
  | cons t ts ih =>
    obtain ⟨a,b⟩ := insert_ok t (bins ts) ih.1
    exact ⟨a,b.trans (List.Perm.cons t ih.2)⟩

theorem execute (p : Int) (hp : p=2147483647 ∨ p=2013265921) (ls : List Lane)
    (inputs : ∀ l ∈ ls, ok p l) (k : ls.length ≤ 2048)
    (wb : Int → Int) (hw : Exact24 wb) :
    ((bins (ls.flatMap (atoms p))).map (write p wb)).sum % p = dot ls % p := by
  obtain ⟨a,b⟩ := bins_ok (ls.flatMap (atoms p))
  exact exact_mod p (by omega) ls inputs k _ a b wb hw

-- Bounds for every signed partial addition of the final modular weights.
theorem one_weight (p : Int) (hp : 1<p ∧ p≤2147483647) (b : Bucket)
    (h : ∀ t ∈ b.items, limited t) :
    -(b.items.length:Int)*137438953408 ≤ (13^b.exponent%p)*raw b.items ∧
    (13^b.exponent%p)*raw b.items ≤ (b.items.length:Int)*137438953408 := by
  have x := safe b.items h
  have l := Int.emod_nonneg ((13:Int)^b.exponent) (show p ≠ 0 by omega)
  have r := Int.emod_lt_of_pos ((13:Int)^b.exponent) (show 0<p by omega)
  by_cases pos : 0≤raw b.items
  · have a := Int.mul_le_mul_of_nonneg_right (show 13^b.exponent%p≤2147483647 by omega) pos
    have z := Int.mul_nonneg l pos
    omega
  · have a := Int.mul_le_mul_of_nonneg_right (show 13^b.exponent%p≤2147483647 by omega)
        (show 0≤ -raw b.items by omega)
    have z := Int.mul_nonneg l (show 0≤ -raw b.items by omega)
    rw [Int.mul_neg,Int.mul_neg] at a
    rw [Int.mul_neg] at z
    omega
end Exact
#print axioms Exact.execute

namespace Exact
-- At effective scale two, every finite E2M1 code gives an integer
-- in this set. Only single-digit completeness for one uniform radix
-- is at issue here. Nonpositional encoders are outside the statement.
def grid (x : Int) := valid x ∨ x=12 ∨ x= -12
def complete (b : Int) := ∀ x : Int, ∃ d k : Int, grid d ∧ x=d+b*k
theorem grid_decode (i : Nat) (h : i<16) : grid (twice i) := by
  have c : (List.range 16).all (fun j => decide (
      -(8:Int) ≤ twice j ∧ twice j ≤ 8 ∧ twice j ≠ 5 ∧ twice j ≠ -5 ∧
      twice j ≠ 7 ∧ twice j ≠ -7 ∨ twice j=12 ∨ twice j= -12)) = true := by decide
  unfold grid valid
  exact of_decide_eq_true (List.all_eq_true.mp c i (List.mem_range.mpr h))

theorem max_uniform : complete 13 ∧ ∀ b : Int, 13<b → ¬complete b := by
  constructor
  · intro x
    exact ⟨low x,high x,Or.inl (split x).2,(split x).1.symm⟩
  · intro b hb h
    by_cases bound : b<18
    · have : b=14 ∨ b=15 ∨ b=16 ∨ b=17 := by omega
      rcases this with rfl|rfl|rfl|rfl
      · obtain ⟨d,k,g,e⟩ := h 7
        unfold grid valid at g; omega
      · obtain ⟨d,k,g,e⟩ := h 5
        unfold grid valid at g; omega
      · obtain ⟨d,k,g,e⟩ := h 5
        unfold grid valid at g; omega
      · obtain ⟨d,k,g,e⟩ := h 7
        unfold grid valid at g; omega
    obtain ⟨d,k,g,e⟩ := h 5
    unfold grid valid at g
    by_cases p : 0<k
    · have t := Int.mul_le_mul_of_nonneg_left (show 1≤k by omega) (show 0≤b by omega)
      rw [Int.mul_one] at t
      omega
    by_cases m : k<0
    · have t := Int.mul_le_mul_of_nonneg_left (show k≤ -1 by omega) (show 0≤b by omega)
      rw [Int.mul_neg,Int.mul_one] at t
      omega
    have : k=0 := by omega
    rw [this,Int.mul_zero] at e
    omega

theorem weighted (p : Int) (hp : 1<p ∧ p≤2147483647)
    (wb : Int → Int) (hw : Exact24 wb) (bs : List Bucket)
    (len : (bs.flatMap Bucket.items).length ≤ 165888)
    (bound : ∀ t ∈ bs.flatMap Bucket.items, limited t) :
    let n := ((bs.flatMap Bucket.items).length:Int);
    -n*137438953408 ≤ (bs.map (write p wb)).sum ∧
    (bs.map (write p wb)).sum ≤ n*137438953408 := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append] at len
    rw [List.flatMap_cons] at bound
    have e := one_weight p hp b (fun t ht => bound t (List.mem_append_left _ ht))
    have r := ih (by omega) (fun t ht => bound t (List.mem_append_right _ ht))
    simp only [List.flatMap_cons,List.length_append,Int.natCast_add,List.map_cons,
        List.sum_cons]
    rw [write,before_store _ hw _ (fun t ht => bound t (List.mem_append_left _ ht)) (by omega)]
    omega

theorem fits64 (p : Int) (hp : 1<p ∧ p≤2147483647) (wb : Int → Int) (hw : Exact24 wb)
    (bs : List Bucket) (len : (bs.flatMap Bucket.items).length ≤ 165888)
    (bound : ∀ t ∈ bs.flatMap Bucket.items, limited t) :
    -(2^63)<(bs.map (write p wb)).sum ∧ (bs.map (write p wb)).sum<2^63 := by
  have := weighted p hp wb hw bs len bound
  omega
end Exact
#print axioms Exact.max_uniform
#print axioms Exact.fits64

namespace Roots
abbrev E := Nat × Nat
def square (p : Nat) (z : E) : E :=
  ((z.1*z.1+p-(z.2*z.2)%p)%p,(2*z.1*z.2)%p)
def sqpow (p : Nat) (z : E) : Nat → E
  | 0 => z
  | k+1 => square p (sqpow p z k)
def check (p k : Nat) (z : E) : Bool :=
  sqpow p z k == (p-1,0) && square p (p-1,0) == (1,0)
-- k is log2(length)-1. The last squaring is the full length power.
theorem certificates :
    check 2147483647 5 (26164677,505542828) = true ∧
    check 2147483647 7 (1977033713,141956360) = true ∧
    check 2013265921 5 (1721589904,0) = true ∧
    check 2013265921 7 (1732600167,0) = true := by decide
theorem obstruction (order : Nat) (h : order ∣ 2147483647-1) :
    order ≠ 64 ∧ order ≠ 256 := by
  obtain ⟨k,e⟩ := h
  constructor <;> intro a <;> rw [a] at e <;> omega
end Roots
#print axioms Roots.certificates
