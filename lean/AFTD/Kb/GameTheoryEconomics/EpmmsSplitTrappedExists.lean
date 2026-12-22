import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.F
import AFTD.Kb.GameTheoryEconomics.Strict
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# epmms_split_trapped_exists

Topic: fair_division   Node: 84f37432b4da

Provenance: helper lemma. Bottleneck for the OP-3130 insertion route. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3.

There is a nonnegative additive four-voter instance with a single voter trapped at some pair of disjoint split pieces, in the sense of epmms_split_three_two_traps. The conditions include a hard partition, simultaneous failure of all pair redraws with either piece across every approved division of the remaining goods, and the universal intersection condition on every approved triple outside the lower piece.
-/

set_option maxHeartbeats 7000000
set_option maxRecDepth 4000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Nine
def weighted (x n c : ℕ) : ℕ := if x &&& (1 <<< n) = 0 then 0 else c
def mass (x : ℕ) := weighted x 0 3941 + weighted x 1 22502 + weighted x 2 30332 +
    weighted x 3 40205 + weighted x 4 22450 + weighted x 5 11277 +
    weighted x 6 63201 + weighted x 7 44666 + weighted x 8 51950
def points (x : ℕ) := weighted x 1 2 + weighted x 2 2 + weighted x 3 3 +
    weighted x 4 2 + weighted x 5 1 + weighted x 6 6 + weighted x 7 4 + weighted x 8 5
def bonus (d x : ℕ) :=
  if d = 292 ∨ d = 147 then weighted x 3 9846 else
  if d = 265 then weighted x 5 883 else
  if d = 168 then weighted x 0 1325 else
  if d = 146 then weighted x 2 3940 + weighted x 3 13787 else
  if d = 68 then weighted x 1 286 + weighted x 8 305 else
  if d = 65 ∨ d = 64 then weighted x 7 177 else
  if d = 58 then weighted x 7 181 else 0

def cap (d : ℕ) :=
  if d = 1 then 96610 else if d = 64 ∨ d = 65 then 96438 else if d = 68 then 96310 else
  if d &&& 69 = d ∨ d &&& 274 = d then 96468 else max (mass d) 76000
def ceiling (d : ℕ) := (385943 - cap d - bonus d 511) / 3

def allBits (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, t => f t
  | k+1, r, t => allBits f k r t &&
      (r &&& (1 <<< k) == 0 || allBits f k r (t ||| (1 <<< k)))

lemma allBits_ok {f : ℕ → Bool} {k r t x : ℕ} (h : allBits f k r t)
    (eq : x &&& r = x) (lt : x < 2^k) : f (t ||| x) := by
  induction k generalizing t x with
  | zero =>
    have : x = 0 := by simp at lt; omega
    simpa [allBits,this] using h
  | succ k ih =>
    rw [allBits, Bool.and_eq_true] at h
    by_cases m : x < 2^k
    · exact ih h.1 eq m
    let z := x - 2^k
    have hlt : z < 2^k := by unfold z; rw [pow_succ] at lt; omega
    have xeq : x = (1 <<< k) ||| z := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt hlt, Nat.shiftLeft_eq,one_mul]
      unfold z
      omega
    rw [xeq,Nat.and_or_distrib_right] at eq
    have rk : r &&& (1 <<< k) ≠ 0 := by
      intro no
      rw [Nat.and_comm _ r,no,Nat.zero_or] at eq
      have low := Nat.and_le_left (n:=z) (m:=r)
      have high : 1 <<< k ≤ (1 <<< k) ||| z := Nat.left_le_or
      have high2 : 2^k ≤ 1 <<< k := by rw [Nat.shiftLeft_eq,one_mul]
      omega
    have zr : z &&& r = z := by
      apply Nat.eq_of_testBit_eq
      intro j
      have a := congrArg (fun n : ℕ => n.testBit j) eq
      by_cases jk : j = k
      · simp [jk,Nat.testBit_lt_two_pow hlt]
      simpa [Nat.shiftLeft_eq,Nat.testBit_two_pow,Ne.symm jk] using a
    rw [xeq,← Nat.or_assoc]
    apply ih _ zr hlt
    simpa [rk] using h.2

def cert (d g z : ℕ) : Bool :=
  decide (z &&& (d ||| g) = z ∧ mass d < mass z ∧ mass z < mass g)

def guard (d g : ℕ) : Bool :=
  if d = 1 then decide (points g ≤ 8) else decide (mass g ≤ ceiling d + bonus d g)
def trials : ℕ → List ℕ
  | 0 => [14, 28, 44, 56, 58, 64, 68, 80, 96, 128, 132, 136, 144, 168, 176, 256, 260, 264, 272, 288, 292]
  | 1 => [29, 65, 69, 81, 97, 129, 137, 145, 149, 165, 177, 257, 261, 265, 273, 289]
  | 2 => [28, 58, 66, 68, 82, 96, 98, 130, 138, 146, 168, 258, 266, 274, 290, 292]
  | 3 => [59, 67, 83, 99, 131, 139, 147, 179, 259, 267, 275, 291, 385, 387]
  | 4 => [58, 68, 80, 96, 132, 136, 148, 168, 176, 260, 264, 272, 276, 292]
  | 5 => [69, 81, 97, 133, 137, 149, 177, 261, 265, 273, 277, 293]
  | 6 => [68, 134, 148, 262, 276, 292, 384, 388]
  | 7 => [69, 135, 149, 263, 277, 293, 385, 389]
  | 8 => [72, 80, 96, 136, 152, 168, 176, 178, 264, 272, 304, 384]
  | 9 => [73, 81, 97, 137, 153, 169, 177, 265, 273, 305, 385]
  | 10 => [82, 98, 138, 178, 266, 274, 384, 386]
  | 11 => [83, 99, 138, 179, 266, 275, 385, 387]
  | 12 => [80, 136, 178, 264, 304, 384]
  | 13 => [81, 137, 265, 305, 385]
  | 14 => [112, 138, 266, 384]
  | 16 => [29, 60, 80, 81, 84, 112, 144, 148, 152, 177, 272, 276, 280, 304, 305]
  | 17 => [60, 81, 84, 113, 145, 152, 153, 180, 273, 276, 280, 281, 305, 385, 400, 401]
  | 18 => [80, 81, 112, 146, 152, 177, 272, 274, 280, 304, 305]
  | 19 => [81, 113, 147, 153, 275, 281, 305, 385, 401]
  | 20 => [80, 148, 152, 276, 280, 304, 384, 400]
  | 21 => [81, 149, 152, 277, 280, 305, 385, 400, 401]
  | 22 => [80, 148, 276, 304, 384, 400]
  | 23 => [81, 149, 277, 305, 385, 401]
  | 24 => [84, 112, 152, 180, 276, 280, 384, 400]
  | 25 => [84, 113, 152, 180, 276, 280, 385, 400, 401]
  | 26 => [112, 152, 280, 384, 400]
  | 27 => [113, 152, 280, 385, 401]
  | 28 => [113, 152, 280, 384, 400]
  | 32 => [60, 96, 100, 112, 160, 168, 176, 180, 288, 292, 296, 304, 416]
  | 33 => [61, 97, 101, 113, 161, 169, 177, 181, 289, 293, 297, 305, 417]
  | 34 => [98, 112, 162, 168, 178, 290, 296, 304, 306, 416, 418]
  | 35 => [99, 113, 163, 169, 179, 291, 297, 305, 307, 417, 419]
  | 36 => [96, 112, 164, 168, 176, 292, 296, 304, 416]
  | 37 => [97, 113, 165, 169, 177, 293, 297, 305, 417]
  | 38 => [98, 164, 178, 292, 306, 416, 418]
  | 39 => [99, 165, 179, 293, 307, 417, 419]
  | 40 => [104, 112, 168, 184, 296, 304, 416]
  | 41 => [104, 113, 169, 184, 296, 297, 305, 417]
  | 42 => [112, 168, 296, 304, 416]
  | 43 => [113, 169, 297, 305, 417]
  | 44 => [112, 168, 296, 416]
  | 45 => [113, 169, 297, 417]
  | 48 => [112, 176, 178, 180, 304, 306, 308, 416, 432]
  | 49 => [113, 177, 179, 181, 305, 307, 309, 417, 433]
  | 50 => [112, 178, 180, 306, 308, 416, 432]
  | 51 => [113, 179, 181, 307, 309, 417, 433]
  | 52 => [112, 176, 178, 304, 306, 416, 432]
  | 53 => [113, 177, 179, 305, 307, 417, 433]
  | 54 => [112, 178, 306, 384, 432]
  | 55 => [113, 179, 307, 433]
  | 56 => [112, 176, 304, 416]
  | 57 => [113, 177, 305, 417]
  | 58 => [112, 178, 306, 384, 416]
  | 64 => [68, 81, 82, 98, 112, 132, 136, 144, 168, 176, 192, 260, 264, 272, 288, 292, 320, 384]
  | 65 => [83, 99, 113, 133, 137, 145, 177, 193, 261, 265, 273, 289, 321, 385]
  | 66 => [112, 146, 148, 168, 192, 274, 290, 320, 384, 386]
  | 67 => [113, 147, 192, 193, 275, 291, 321, 385, 387]
  | 68 => [112, 134, 148, 168, 262, 274, 276, 292, 384, 388]
  | 80 => [112, 149, 152, 192, 276, 280, 304, 320, 384, 400]
  | 81 => [113, 152, 192, 193, 276, 280, 305, 321, 385, 400, 401]
  | 96 => [112, 168, 176, 192, 224, 292, 296, 304, 320, 416]
  | 97 => [113, 169, 177, 193, 224, 293, 297, 305, 321, 417]
  | 128 => [136, 152, 164, 168, 176, 192, 384, 416]
  | 129 => [137, 153, 165, 169, 177, 192, 193, 385, 416]
  | 130 => [136, 164, 178, 192, 384, 386]
  | 131 => [137, 165, 178, 193, 385, 386]
  | 132 => [136, 192, 384, 416]
  | 133 => [137, 192, 385, 416]
  | 136 => [168, 169, 192, 384, 385, 416]
  | 137 => [169, 192, 193, 385, 416]
  | 144 => [136, 176, 178, 192, 384, 400]
  | 145 => [137, 177, 178, 193, 385, 400]
  | 146 => [148, 152, 178, 192, 208, 384, 385, 400]
  | 147 => [178, 193, 208, 385, 400]
  | 160 => [168, 180, 192, 384, 416]
  | 161 => [169, 181, 192, 193, 385, 417]
  | 162 => [168, 192, 384, 416]
  | 163 => [169, 193, 385, 417]
  | 164 => [168, 192, 385, 416]
  | 165 => [169, 192, 417]
  | 168 => [192, 384, 416]
  | 176 => [168, 192, 384, 416]
  | 177 => [169, 193, 385, 417]
  | 256 => [261, 264, 265, 273, 274, 280, 290, 292, 296, 304, 305, 320, 384]
  | 257 => [265, 275, 280, 293, 296, 305, 320, 385, 400, 416]
  | 258 => [261, 264, 274, 292, 304, 320, 384]
  | 259 => [265, 293, 305, 320, 385, 416]
  | 260 => [264, 276, 384, 385]
  | 261 => [265, 276, 385]
  | 264 => [265, 274, 296, 320, 384, 385, 400, 416]
  | 265 => [275, 296, 320, 384, 385]
  | 272 => [264, 273, 274, 304, 320, 384]
  | 273 => [265, 305, 320, 385, 416]
  | 288 => [264, 304, 306, 320, 384, 416]
  | 289 => [265, 305, 307, 320, 385, 417]
  | 290 => [264, 320, 384, 385, 416]
  | 291 => [265, 320, 385, 417]
  | 292 => [276, 296, 320, 384]
  | 304 => [264, 320, 384, 385, 416]
  | 305 => [265, 320, 385, 417]
  | _ => []
def test (d g : ℕ) : Bool :=
  guard d g || (decide (cap d + 1 < mass g) &&
    (trials d).any (cert d g))
def checkRow (d : ℕ) : Bool :=
  decide (96616 ≤ mass d) ||
    (decide (mass d ≤ cap d ∧ (d = 1 ∨ cap d + 1 ≤ ceiling d) ∧
      cap d + 3 * ceiling d + bonus d 511 < 385944) &&
     allBits (test d) 9 (511 ^^^ d) 0)

set_option maxHeartbeats 10000000 in
lemma fullTest : allBits checkRow 9 511 0 = true := by decide +kernel

lemma lowMask {x : ℕ} (lt : x < 512) : x &&& 511 = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& (2^9-1)).testBit i = _
  by_cases h : i < 9
  · rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]; simp [h]
  have l : x < 2^i := lt.trans_le (show 2^9 ≤ 2^i by
    exact Nat.pow_le_pow_right (by decide) (by omega))
  simp [Nat.testBit_lt_two_pow l]

lemma boundNot {x y : ℕ} (lt : x < 512) (dj : x &&& y = 0) :
    x &&& (511 ^^^ y) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a := congrArg (fun k : ℕ => k.testBit i) (lowMask lt)
  have b := congrArg (fun k : ℕ => k.testBit i) dj
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at a b ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

end E3130.Nine
open E3130.Nine
theorem epmms_nine_guard (d g : ℕ) (ld : d < 512) (lg : g < 512)
    (dj : g &&& d = 0) (lo : mass d < 96616) :
    (mass d ≤ cap d ∧ (d = 1 ∨ cap d + 1 ≤ ceiling d) ∧
      cap d + 3 * ceiling d + bonus d 511 < 385944) ∧
    (guard d g = true ∨ (cap d + 1 < mass g ∧
      ∃ z, z &&& (d ||| g) = z ∧ mass d < mass z ∧ mass z < mass g)) := by
  have h := allBits_ok fullTest (lowMask ld) ld
  rw [Nat.zero_or,checkRow,Bool.or_eq_true,Bool.and_eq_true] at h
  obtain ⟨m,a⟩ := h.resolve_left (fun t => lo.not_ge (of_decide_eq_true t))
  refine ⟨of_decide_eq_true m,?_⟩
  have b := allBits_ok a (boundNot lg dj) lg
  rw [Nat.zero_or,test,Bool.or_eq_true,Bool.and_eq_true] at b
  rcases b with b|⟨x,y⟩
  · exact .inl b
  obtain ⟨z,_,t⟩ := List.any_eq_true.mp y
  exact .inr ⟨of_decide_eq_true x,z,by simpa [cert] using t⟩
set_option maxHeartbeats 4000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Nine
abbrev N := 95429
abbrev Bag := Goods N
def big : Bag := {0,1,2,3,4,5,6,7,8}
def headSet (k : ℕ) : Bag := big.filter fun j => k.testBit j.val
def small : Bag := univ \ big
def label (A : Bag) (i : ℕ) := if t : i < N then decide ((⟨i,t⟩ : Fin N) ∈ A) else false
def build (A : Bag) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if label A n then 2^n else 0) ||| build A n
def key (A : Bag) := build A 9
def val9 (i : Fin N) : ℕ :=
  match i.val with
  | 0 => 3941
  | 1 => 22502
  | 2 => 30332
  | 3 => 40205
  | 4 => 22450
  | 5 => 11277
  | 6 => 63201
  | 7 => 44666
  | 8 => 51950
  | _ => 1
noncomputable def rate (i : Fin N) : ℝ := val9 i
noncomputable def profile (_ : Fin 4) := rate
lemma nn (i : Fin N) : 0 ≤ rate i := Nat.cast_nonneg _
lemma nonneg (j i) : 0 ≤ profile j i := nn i
variable {D A B C Y : Bag} {x y i : ℕ}

lemma big_mem (j : Fin N) : j ∈ big ↔ j.val < 9 := by
  simp only [big,mem_insert,mem_singleton,Fin.ext_iff,
    show (0 : Fin N).val = 0 by rfl,
    show (1 : Fin N).val = 1 by rfl,
    show (2 : Fin N).val = 2 by rfl,
    show (3 : Fin N).val = 3 by rfl,
    show (4 : Fin N).val = 4 by rfl,
    show (5 : Fin N).val = 5 by rfl,
    show (6 : Fin N).val = 6 by rfl,
    show (7 : Fin N).val = 7 by rfl,
    show (8 : Fin N).val = 8 by rfl]
  omega

lemma bound (A : Bag) : key A < 512 := by
  have aux (n : ℕ) : build A n < 2^n := by
    induction n with
    | zero => simp [build]
    | succ n ih =>
      rw [build]
      apply Nat.or_lt_two_pow
      · split <;> have := Nat.two_pow_pos n <;> rw [pow_succ] <;> omega
      exact ih.trans_le (by rw [pow_succ]; omega)
  exact aux 9

lemma bits (A : Bag) (i : ℕ) : (key A).testBit i = true ↔ i < 9 ∧ label A i := by
  have aux (n : ℕ) : (build A n).testBit i = true ↔ i < n ∧ label A i := by
    induction n with
    | zero => simp [build]
    | succ n ih =>
      rw [build,Nat.testBit_or,Bool.or_eq_true,ih]
      by_cases e : n = i
      · subst n
        cases a : label A i <;> simp
      simp [apply_ite (fun k : ℕ => k.testBit i),e]
      omega
  exact aux 9

lemma encode (A : Bag) (j : Fin N) :
    (key A).testBit j.val = true ↔ j ∈ A ∧ j ∈ big := by
  rw [bits,big_mem]
  simp [label,and_comm]

lemma key_ext {z w : ℕ} (hz : z < 512) (hw : w < 512)
    (f : ∀ j : Fin N, z.testBit j.val = true ↔ w.testBit j.val = true) : z = w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < N
  · exact Bool.eq_iff_iff.mpr (f ⟨j,lt⟩)
  have lo : 512 ≤ 2^j := show 2^9 ≤ 2^j from Nat.pow_le_pow_right (by decide)
    (show 9 ≤ j by unfold N at lt; omega)
  rw [Nat.testBit_lt_two_pow (hz.trans_le lo),Nat.testBit_lt_two_pow (hw.trans_le lo)]

lemma head_mem (j : Fin N) : j ∈ headSet x ↔ j ∈ big ∧ x.testBit j.val := mem_filter
lemma head_key (A : Bag) : headSet (key A) = A ∩ big := by
  ext j
  simp [head_mem,encode]

lemma key_head (hx : x < 512) : key (headSet x) = x := by
  apply key_ext (bound _) hx
  intro j
  rw [encode,head_mem]
  by_cases b : j ∈ big
  · simp [b]
  have l : 9 ≤ j.val := le_of_not_gt (mt (big_mem j).mpr b)
  have e : x < 2^j.val := hx.trans_le (show 2^9 ≤ 2^j.val from Nat.pow_le_pow_right (by decide) l)
  simp [Nat.testBit_lt_two_pow e]

lemma key_union (A B : Bag) : key (A ∪ B) = key A ||| key B := by
  apply key_ext (bound _) (Nat.or_lt_two_pow (n:=9) (bound A) (bound B))
  intro j
  simp [encode,or_and_right]

lemma key_dj (h : Disjoint A B) : key A &&& key B = 0 := by
  apply key_ext (Nat.and_le_left.trans_lt (bound A)) (by decide)
  intro j
  simp [encode]
  grind [Finset.disjoint_left]

lemma key_small : key small = 0 := by
  apply key_ext (bound _) (by decide)
  intro j
  simp [small,encode]

lemma key_whole : key (univ : Bag) = 511 := by
  apply key_ext (bound _) (by decide)
  intro j
  change _ ↔ (2^9-1 : ℕ).testBit j.val = true
  rw [Nat.testBit_two_pow_sub_one]; simp [encode,big_mem]

lemma bit_weight (x n c : ℕ) : weighted x n c = if x.testBit n then c else 0 := by
  have e : x &&& (1 <<< n) = 0 ↔ x.testBit n = false := by
    constructor
    · intro eq
      have f := congrArg (fun z : ℕ => z.testBit n) eq
      simpa [Nat.shiftLeft_eq] using f
    intro hx
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases t : n = i
    · subst i
      simp [hx]
    simp [Nat.shiftLeft_eq,t]
  unfold weighted
  simp only [e]
  cases x.testBit n <;> rfl

lemma mass_of (x : ℕ) : worth rate (headSet x) = (mass x : ℝ) := by
  change ∑ j ∈ big.filter (fun j => x.testBit j.val), rate j = _
  rw [sum_filter]
  simp [big,rate,val9,mass,bit_weight,apply_ite (Nat.cast : ℕ → ℝ),add_assoc,
    show 2 % N = 2 by rfl, show 3 % N = 3 by rfl, show 4 % N = 4 by rfl, show 5 % N = 5 by rfl, show 6 % N = 6 by rfl, show 7 % N = 7 by rfl, show 8 % N = 8 by rfl]

lemma unit (j : Fin N) (h : j ∉ big) : rate j = 1 := by
  have : 9 ≤ j.val := le_of_not_gt (mt (big_mem j).mpr h)
  unfold rate val9
  split <;> first | omega | norm_num

lemma sum_small : worth rate small = 95420 := by
  have card : big.card = 9 := by decide
  calc
    _ = ∑ _j ∈ small, (1 : ℝ) := sum_congr rfl fun j hj => unit j (mem_sdiff.mp hj).2
    _ = 95420 := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      unfold small
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card]
      norm_num [N]

lemma mass_key (A : Bag) :
    worth rate A = (mass (key A) : ℝ) + worth rate (A \ big) := by
  rw [← mass_of,head_key]
  exact (sum_inter_add_sum_sdiff A big rate).symm

lemma all_mass : worth rate (univ : Bag) = 385944 := by
  rw [mass_key,key_whole,show mass 511 = 290524 by decide]
  change _ + worth rate small = _
  rw [sum_small]
  norm_num
end E3130.Nine

open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Nine
variable {D G A B C : Bag} {x y : ℕ}

lemma gap (s : ok rate D G) {T : Bag} (t : T ⊆ D ∪ G)
    (lo : worth rate D < worth rate T) (hi : worth rate T < worth rate G)
    (dj : Disjoint D G) : False := by
  have r := worth_diff rate t
  rw [worth_add _ dj] at r
  let b := fun K : {K : Bag // K ⊆ D ∪ G} =>
    min (worth rate K.val) (worth rate ((D ∪ G) \ K.val))
  have q := le_ciSup (Finite.bddAbove_range b) (⟨T,t⟩ : {K : Bag // K ⊆ D ∪ G})
  have g : min (worth rate T) (worth rate ((D ∪ G) \ T)) ≤ worth rate D := q.trans s
  exact (lt_min lo (by linarith)).not_ge g

lemma pad (S R : Bag) (dj : Disjoint S R) (v : ℝ)
    (lo : v < worth rate S + worth rate R)
    (sm : ∀ j ∈ R, rate j = 1) :
    ∃ W ⊆ R, v < worth rate (S ∪ W) ∧
      (worth rate (S ∪ W) = worth rate S ∨ worth rate (S ∪ W) ≤ v+1) := by
  classical
  let F := R.powerset.filter (fun W => v < worth rate (S ∪ W))
  have rf : R ∈ F := mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl,by rw [worth_add _ dj]; exact lo⟩
  obtain ⟨W,w,mn⟩ := exists_min_image F card ⟨R,rf⟩
  obtain ⟨q,l⟩ := mem_filter.mp w
  have sub := mem_powerset.mp q
  refine ⟨W,sub,l,?_⟩
  rcases eq_empty_or_nonempty W with we|⟨j,jw⟩
  · exact .inl (by rw [we,union_empty])
  have h : worth rate (S ∪ W.erase j) ≤ v := by
    by_contra! z
    have r := mn (W.erase j) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),z⟩)
    exact (card_erase_lt_of_mem jw).not_ge r
  have eq : worth rate (W.erase j) + rate j = worth rate W := sum_erase_add _ _ jw
  rw [worth_add _ (dj.mono_right ((erase_subset _ _).trans sub))] at h
  rw [worth_add _ (dj.mono_right sub)]
  exact .inr (by linarith [sm j (sub jw)])

lemma fromGuard (s : ok rate D G) (dj : Disjoint D G)
    (lo : mass (key D) < 96616) (p : worth rate D ≤ cap (key D)) :
    guard (key D) (key G) = true := by
  rcases (epmms_nine_guard _ _ (bound D) (bound G) (key_dj dj.symm) lo).2 with h|⟨a,z,sub,u,w⟩
  · exact h
  exfalso
  have zs : headSet z ⊆ D ∪ G := by
    intro j hj
    have b := (head_mem j).mp hj
    have h := congrArg (fun r : ℕ => r.testBit j.val) sub
    rw [← key_union] at h
    have z1 : (key (D ∪ G)).testBit j.val = true := by simpa [b.2] using h
    exact ((encode _ _).mp z1).1
  have dl : Disjoint (headSet z) (D \ big) := by
    apply disjoint_left.mpr
    intro j hj hd
    exact (mem_sdiff.mp hd).2 ((head_mem j).mp hj).1
  have l : worth rate D < worth rate (headSet z) + worth rate (D \ big) := by
    rw [mass_key D,mass_of]
    gcongr
  obtain ⟨W,su,lower,upper⟩ := pad _ _ dl _ l (fun j h => unit j (mem_sdiff.mp h).2)
  have gm : (mass (key G) : ℝ) ≤ worth rate G := by
    rw [← mass_of,head_key]
    exact worth_mon _ nn inter_subset_left
  apply gap s (union_subset zs (su.trans (sdiff_subset.trans subset_union_left))) lower _ dj
  rcases upper with eq|le
  · rw [eq,mass_of]
    exact lt_of_lt_of_le (by exact_mod_cast w) gm
  have a' : (cap (key D) : ℝ)+1 < mass (key G) := by exact_mod_cast a
  linarith

lemma companion (s : ok rate D G) (dj : Disjoint D G) :
    worth rate G ≤ worth rate D + 1 ∨ worth rate G = mass (key G) := by
  by_cases l : worth rate G ≤ worth rate D + 1
  · exact .inl l
  right
  have sub : G ⊆ big := by
    by_contra bad
    obtain ⟨j,jg,nb⟩ := not_subset.mp bad
    have eq : worth rate (insert j D) = 1 + worth rate D := by
      have jd : j ∉ D := fun k => disjoint_left.mp dj k jg
      change ∑ z ∈ insert j D, rate z = _
      rw [sum_insert jd,unit j nb]
      rfl
    exact gap s (insert_subset_iff.mpr ⟨mem_union_right _ jg,subset_union_left⟩)
      (by rw [eq]; linarith) (by rw [eq]; linarith) dj
  rw [← mass_of, head_key,inter_eq_left.mpr sub]

end E3130.Nine
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Nine
variable {D A B C G : Bag} {d x y : ℕ}

lemma wadd (dj : x &&& y = 0) (k r : ℕ) :
    weighted (x ||| y) k r = weighted x k r + weighted y k r := by
  have h := congrArg (fun n : ℕ => n.testBit k) dj
  simp only [Nat.testBit_and,Nat.zero_testBit] at h
  simp only [bit_weight,Nat.testBit_or]
  cases a : x.testBit k <;> cases b : y.testBit k <;> simp_all

lemma pointsAdd (dj : x &&& y = 0) : points (x ||| y) = points x + points y := by
  simp only [points,wadd dj]
  omega

lemma bonusAdd (dj : x &&& y = 0) (d : ℕ) :
    bonus d (x ||| y) = bonus d x + bonus d y := by
  unfold bonus
  simp only [wadd dj]
  split_ifs <;> omega

lemma unionFour (p : four D A B C) : D ∪ A ∪ B ∪ C = univ := by
  apply eq_univ_of_forall
  intro j
  have := p j
  simp only [mem_union]
  grind

lemma totalFour (p : four D A B C) :
    worth rate D + worth rate A + worth rate B + worth rate C = 385944 := by
  have dc : Disjoint (D ∪ A ∪ B) C := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨p.cd.bc.dj,p.ab.cd.bc.dj⟩,p.bc.ab.cd.bc.dj⟩
  have e := all_mass
  rw [← unionFour p,worth_add _ dc,sum3 p] at e
  exact e

lemma sumCode (p : four D A B C) (f : ℕ → ℕ)
    (add : ∀ {x y : ℕ}, x &&& y = 0 → f (x ||| y) = f x + f y) :
    f 511 = f (key D) + f (key A) + f (key B) + f (key C) := by
  have dc : Disjoint (D ∪ A ∪ B) C := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨p.cd.bc.dj,p.ab.cd.bc.dj⟩,p.bc.ab.cd.bc.dj⟩
  have db : Disjoint (D ∪ A) B := disjoint_union_left.mpr ⟨p.bc.dj,p.ab.bc.dj⟩
  rw [← key_whole,← unionFour p,key_union,add (key_dj dc),key_union,add (key_dj db),
    key_union,add (key_dj p.dj)]

lemma fourWitness (h : takes profile 0 D) :
    ∃ A B C, four D A B C ∧ ok rate D A ∧ ok rate D B ∧ ok rate D C := by
  obtain ⟨t,pt,i,rfl,good⟩ := h
  have go (a b c : Fin 4) (e : indexed i a b c) :
      ∃ A B C, four (t i) A B C ∧ ok rate (t i) A ∧ ok rate (t i) B ∧ ok rate (t i) C := by
    refine ⟨_,_,_,fourOfTab pt e ?_,good a,good b,good c⟩
    intro j h1 h2 h3 h4
    unfold indexed at e
    obtain ⟨_,_,_,_,_,_⟩ := e
    omega
  fin_cases i
  · exact go 1 2 3 (by unfold indexed; decide)
  · exact go 0 2 3 (by unfold indexed; decide)
  · exact go 0 1 3 (by unfold indexed; decide)
  exact go 0 1 2 (by unfold indexed; decide)

lemma reject (t : takes profile 0 D) (lo : mass (key D) < 96616) :
    (cap (key D) : ℝ) < worth rate D := by
  by_contra! p
  obtain ⟨A,B,C,f,sa,sb,sc⟩ := fourWitness t
  have h := (epmms_nine_guard _ _ (bound D) (bound A) (key_dj f.dj.symm) lo).1
  have ga := fromGuard sa f.dj lo p
  have gb := fromGuard sb f.bc.dj lo p
  have gc := fromGuard sc f.cd.bc.dj lo p
  by_cases one : key D = 1
  · have m := sumCode f points pointsAdd
    rw [one,show points 511 = 25 by decide,show points 1 = 0 by decide] at m
    simp only [guard,one,if_true,decide_eq_true_eq] at ga gb gc
    omega
  have le := h.2.1.resolve_left one
  have co {G : Bag} (ok' : ok rate D G) (dj : Disjoint D G) (g : guard (key D) (key G)) :
      worth rate G ≤ (ceiling (key D) : ℝ) + bonus (key D) (key G) := by
    rcases companion ok' dj with z|z
    · have le' : (cap (key D) : ℝ) + 1 ≤ ceiling (key D) := by exact_mod_cast le
      linarith [Nat.cast_nonneg (α:=ℝ) (bonus (key D) (key G))]
    rw [z]
    simp only [guard,if_neg one,decide_eq_true_eq] at g
    exact_mod_cast g
  have m := sumCode f (bonus (key D)) (fun e => bonusAdd e _)
  have strict := h.2.2
  rw [m] at strict
  have vr : (cap (key D) : ℝ) + 3 * ceiling (key D) +
      (bonus (key D) (key A) : ℝ) + bonus (key D) (key B) + bonus (key D) (key C) < 385944 := by
    exact_mod_cast (show cap (key D) + 3*ceiling (key D) + bonus (key D) (key A) +
      bonus (key D) (key B) + bonus (key D) (key C) < 385944 by omega)
  linarith [co sa f.dj ga,co sb f.bc.dj gb,co sc f.cd.bc.dj gc,totalFour f]
end E3130.Nine

namespace E3130.Nine
def floor9 (x : ℕ) := if mass x < 96616 then cap x else mass x
def hit9 (x : ℕ) := x &&& 69 ≠ 0 ∧ x &&& 274 ≠ 0 ∧ x &&& 168 ≠ 0


def pairs9 (x y : ℕ) : Bool :=
  ((x ||| y != 69 && x ||| y != 274) ||
    decide (mass (x ||| y) + 95420 < floor9 x + floor9 y)) &&
  (decide (mass x < 96616) || decide (mass y < 96616) ||
    ((x ||| y != 343 || x == 69 || x == 274) &&
    (x ||| y != 237 && x ||| y != 442 && x ||| y != 219 && x ||| y != 364) &&
    (decide (mass (511 ^^^ (x ||| y)) < 96616) ||
      (x &&& 69 != 0 && x &&& 274 != 0 && x &&& 168 != 0) ||
      (y &&& 69 != 0 && y &&& 274 != 0 && y &&& 168 != 0))))

lemma pairsAll : allBits (fun x => allBits (pairs9 x) 9 (511 ^^^ x) 0) 9 511 0 = true := by
  decide +kernel

lemma pairFact {D E : Bag} (dj : Disjoint D E) :
    ((key D ||| key E = 69 ∨ key D ||| key E = 274) →
      mass (key D ||| key E) + 95420 < floor9 (key D) + floor9 (key E)) ∧
    (96616 ≤ mass (key D) → 96616 ≤ mass (key E) →
      ((key D ||| key E = 343 → key D = 69 ∨ key D = 274) ∧
       (key D ||| key E ≠ 237 ∧ key D ||| key E ≠ 442 ∧ key D ||| key E ≠ 219 ∧
         key D ||| key E ≠ 364) ∧
       (96616 ≤ mass (511 ^^^ (key D ||| key E)) → hit9 (key D) ∨ hit9 (key E)))) := by
  have h := allBits_ok pairsAll (lowMask (bound D)) (bound D)
  rw [Nat.zero_or] at h
  have g := allBits_ok h (boundNot (bound E) (key_dj dj.symm)) (bound E)
  rw [Nat.zero_or,pairs9] at g
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq] at g
  unfold hit9
  grind

variable {D E A B P Q R : Bag} {x y z : ℕ}

lemma high (s : takes profile 0 D) (d : D ⊆ big) : 96616 ≤ mass (key D) := by
  by_contra! lo
  have b := reject s lo
  have h := mass_key D
  rw [sdiff_eq_empty_iff_subset.mpr d] at h
  have q := (epmms_nine_guard _ 0 (bound D) (by decide) (by simp) lo).1.1
  have w : worth rate (∅ : Bag) = 0 := by simp [worth,additive_valuation]
  have r : (mass (key D) : ℝ) ≤ cap (key D) := by exact_mod_cast q
  linarith

lemma minPayment (s : takes profile 0 D) : (floor9 (key D) : ℝ) ≤ worth rate D := by
  unfold floor9
  split
  · exact (reject s (by assumption)).le
  rw [← mass_of,head_key]
  exact worth_mon _ nn inter_subset_left

lemma noMixed (hyp : x = 69 ∨ x = 274) : ¬double profile 0 (headSet x ∪ small) := by
  rintro ⟨D,E,dj,h,a,b⟩
  have lt : x < 512 := by omega
  have k := congrArg key h
  rw [key_union,key_union,key_head lt,key_small,Nat.or_zero] at k
  have t := (pairFact dj).1 (k.symm ▸ hyp)
  rw [k] at t
  have t' : (mass x : ℝ) + 95420 < (floor9 (key D) : ℝ) + floor9 (key E) := by exact_mod_cast t
  have m := congrArg (worth rate) h
  have d : Disjoint (headSet x) small := by
    exact disjoint_left.mpr fun j hj sm => (mem_sdiff.mp sm).2 ((head_mem _).mp hj).1
  rw [worth_add _ dj,worth_add _ d,mass_of,sum_small] at m
  linarith [minPayment a,minPayment b]

lemma noPure (hyp : x ||| y = 237 ∨ x ||| y = 442 ∨ x ||| y = 219 ∨ x ||| y = 364)
    (lx : x < 512) (ly : y < 512) : ¬double profile 0 (headSet x ∪ headSet y) := by
  rintro ⟨D,E,dj,h,a,b⟩
  have sub : D ∪ E ⊆ big := by
    rw [h]
    exact union_subset (filter_subset _ _) (filter_subset _ _)
  have k := congrArg key h
  rw [key_union,key_union,key_head lx,key_head ly] at k
  have q := ((pairFact dj).2 (high a (subset_union_left.trans sub))
    (high b (subset_union_right.trans sub))).2.1
  rw [k] at q
  tauto

lemma baseFour
    (xy : x &&& y = 0) (xz : x &&& z = 0) (yz : y &&& z = 0)
    (all : x ||| y ||| z = 511) :
    four (headSet x) (headSet y) (headSet z) small := by
  intro j
  have tab (n : ℕ) := fun (e : n = 0) => congrArg (fun t : ℕ => t.testBit j.val) e
  have u := tab _ xy
  have v := tab _ xz
  have w := tab _ yz
  have f := congrArg (fun t : ℕ => t.testBit j.val) all
  rw [← key_whole] at f
  have g := encode univ j
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at u v w f
  simp only [head_mem,small,mem_sdiff,mem_univ,true_and] at g ⊢
  grind

lemma inside (p : four P Q R small) : P ⊆ big := by
  intro j jp
  by_contra bad
  exact disjoint_left.mp p.cd.bc.dj jp (mem_sdiff.mpr ⟨mem_univ _,bad⟩)

lemma complete (p : four P Q R small) : key P ||| key Q ||| key R = 511 := by
  have t := congrArg key (unionFour p)
  rwa [key_union,key_union,key_union,key_small,Nat.or_zero,key_whole] at t

lemma rest (p : four P Q R small) : 511 ^^^ (key P ||| key Q) = key R := by
  have d : Disjoint (P ∪ Q) R := disjoint_union_left.mpr ⟨p.bc.dj,p.ab.bc.dj⟩
  have dd := key_dj d
  rw [key_union] at dd
  rw [← complete p]
  generalize key P ||| key Q = t at *
  apply Nat.eq_of_testBit_eq
  intro j
  have f := congrArg (fun x : ℕ => x.testBit j) dd
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit] at f ⊢
  cases a : t.testBit j <;> cases b : (key R).testBit j <;> simp_all

lemma hitOf (p : four P Q R small) (a : takes profile 0 P) (b : takes profile 0 Q)
    (c : takes profile 0 R) : hit9 (key P) ∨ hit9 (key Q) :=
  ((pairFact p.dj).2 (high a (inside p)) (high b (inside p.ab))).2.2
    (by rw [rest p]; exact high c (inside p.bc.ab))

lemma unique (r : drawn profile 0 (headSet 168) small A B) :
    A = headSet 69 ∨ A = headSet 274 := by
  have f := (pairFact r.1.dj).2 (high r.2.1 (inside r.1)) (high r.2.2 (inside r.1.ab))
  have c := rest r.1
  rw [key_head (by decide)] at c
  have t : key A ||| key B = 343 := by
    have m := congrArg (fun i : ℕ => 511 ^^^ i) c
    simpa using m
  have e := head_key A
  rw [inter_eq_left.mpr (inside r.1)] at e
  rcases f.1 t with h|h <;> rw [h] at e
  · exact .inl e.symm
  exact .inr e.symm

lemma meet (h : hit9 (key P)) : E3130.Obstacle.hits profile 0 (headSet 168) small P := by
  intro A B r
  have f {G : Bag} (e : G = headSet 69 ∨ G = headSet 274) : ¬ Disjoint P G := by
    intro d
    have k := key_dj d
    rcases e with rfl|rfl <;> rw [key_head (by decide)] at k
    · exact h.1 k
    exact h.2.1 k
  refine ⟨f (unique r),f (unique ⟨r.1.ab,r.2.2,r.2.1⟩),?_⟩
  intro d
  have k := key_dj d
  rw [key_head (by decide)] at k
  exact h.2.2 k
end E3130.Nine

open E3130 E3130.Spare E3130.Obstacle E3130.Nine Finset
namespace E3130.Nine
lemma crossesOld {P : Bag} (h : hit9 (key P)) : across P (headSet 69) (headSet 274) (headSet 168) := by
  refine ⟨fun t => h.1 ?_,fun t => h.2.1 ?_,fun t => h.2.2 ?_⟩
  all_goals
    have q := key_dj t
    rwa [key_head (by decide)] at q

lemma rejectHead {x : ℕ} (hx : x < 512) (q : mass x < 96616) : ¬takes profile 0 (headSet x) := by
  intro t
  have h := high t (filter_subset _ _)
  rw [key_head hx] at h
  exact q.not_ge h
end E3130.Nine

theorem epmms_split_trapped_exists : (∃ (m : ℕ) (u : Fin 4 → Fin m → ℝ), (∀ k g, 0 ≤ u k g) ∧
    ∃ (a : Fin 4) (X Y : E3130.Goods m), E3130.Obstacle.trapped u a X Y) := by
  refine ⟨N,profile,nonneg,0,headSet 168,small,?_⟩
  have p : four (headSet 69) (headSet 274) (headSet 168) small := by
    apply baseFour <;> decide
  have q : four (headSet 147) (headSet 292) (headSet 72) small := by
    apply baseFour <;> decide
  have ax : worth (profile 0) (headSet 168) < worth (profile 0) (headSet 69) := by
    unfold profile
    rw [mass_of,mass_of]
    exact_mod_cast (show mass 168 < mass 69 by decide)
  have bx : worth (profile 0) (headSet 168) < worth (profile 0) (headSet 274) := by
    unfold profile
    rw [mass_of,mass_of]
    exact_mod_cast (show mass 168 < mass 274 by decide)
  have yx : worth (profile 0) small ≤ worth (profile 0) (headSet 168) := by
    unfold profile
    rw [sum_small,mass_of]
    exact_mod_cast (show 95420 ≤ mass 168 by decide)
  have ny : ¬takes profile 0 small := by
    intro t
    have b := minPayment t
    rw [key_small,sum_small,show floor9 0 = 96468 by decide] at b
    norm_num at b
  have hard : hardAt profile 0 (headSet 147) (headSet 292) (headSet 72) small := by
    refine ⟨q,rejectHead (by decide) (by decide),rejectHead (by decide) (by decide),ny,
      noPure (by decide) (by decide) (by decide),noPure (by decide) (by decide) (by decide)⟩
  have noA : ¬double profile 0 (headSet 69 ∪ headSet 168) := noPure (by decide) (by decide) (by decide)
  have noB : ¬double profile 0 (headSet 274 ∪ headSet 168) := noPure (by decide) (by decide) (by decide)
  refine ⟨⟨_,_,p,rejectHead (by decide) (by decide),ny,yx,ax.le,bx.le,⟨_,_,_,hard⟩,noA,noB,?_⟩,?_,?_,?_⟩
  · intro P Q R f l m n
    exact (hitOf f l m n).imp crossesOld crossesOld
  · have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
    obtain ⟨A,B,dj,eq,aa,bb⟩ := upperPair nonneg e 0 p ax.le bx.le (yx.trans ax.le) (yx.trans bx.le)
    exact ⟨A,B,p.replace dj eq,aa,bb⟩
  · intro A B r
    rcases E3130.Nine.unique r with rfl|rfl
    · exact ⟨ax,noA,noMixed (.inl rfl)⟩
    exact ⟨bx,noB,noMixed (.inr rfl)⟩
  intro P Q R f l m n
  exact (hitOf f l m n).imp E3130.Nine.meet E3130.Nine.meet
