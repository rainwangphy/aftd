import AFTD.Prelude
import AFTD.Kb.Tcs.Wt
import AFTD.Kb.Tcs.C

/-!
# lu_cyclic_count_residue_obstruction

Topic: graphs   Node: a9575979df78

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Testing a characteristic-p count of cyclic matching sums as a sufficient condition in the trace method of lu_weighted_word. Experiments 64908, 64912 and 64939.

In the binary mask census for 13 cyclic sites over residues modulo 5 with last weight 1, impose vanishing of all six nonconstant independent-set coefficients. For the last three free weight choices encoded by the block number and the first nine encoded by the bit position, track each coefficient by its five masks. The packed count at products 1,2,3,4 in successive base-10000 positions is 270026002000180. Every digit is divisible by five. This rules out a nonzero residue of this census as a general certificate.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace LUThirteen

-- Each of the 4^k lanes chooses weights at the first k sites.
-- Five masks indexed by the residue encode a vector over F5.
def ones (n : ℕ) := (1 <<< n) - 1
def full (k : ℕ) := ones (4^k)
def digit (k i a : ℕ) :=
  let d := 4^i
  ((full k / ones (4*d)) * ones d) <<< (d*(a-1))
def wt (k b i a : ℕ) :=
  if i < k then digit k i a
  else if (b / 4^(i-k))%4 + 1 == a then full k else 0

structure Masks where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ

def unitV (k : ℕ) : Masks := ⟨0,full k,0,0,0⟩
def zeroV (k : ℕ) : Masks := ⟨full k,0,0,0,0⟩

def add (u v : Masks) : Masks :=
  ⟨(u.a &&& v.a) ||| (u.b &&& v.e) ||| (u.c &&& v.d) ||| (u.d &&& v.c) ||| (u.e &&& v.b),
   (u.a &&& v.b) ||| (u.b &&& v.a) ||| (u.c &&& v.e) ||| (u.d &&& v.d) ||| (u.e &&& v.c),
   (u.a &&& v.c) ||| (u.b &&& v.b) ||| (u.c &&& v.a) ||| (u.d &&& v.e) ||| (u.e &&& v.d),
   (u.a &&& v.d) ||| (u.b &&& v.c) ||| (u.c &&& v.b) ||| (u.d &&& v.a) ||| (u.e &&& v.e),
   (u.a &&& v.e) ||| (u.b &&& v.d) ||| (u.c &&& v.c) ||| (u.d &&& v.b) ||| (u.e &&& v.a)⟩
def scale (k b i : ℕ) (u : Masks) : Masks :=
  ⟨u.a,
   (wt k b i 1 &&& u.b) ||| (wt k b i 2 &&& u.d) ||| (wt k b i 3 &&& u.c) ||| (wt k b i 4 &&& u.e),
   (wt k b i 1 &&& u.c) ||| (wt k b i 2 &&& u.b) ||| (wt k b i 3 &&& u.e) ||| (wt k b i 4 &&& u.d),
   (wt k b i 1 &&& u.d) ||| (wt k b i 2 &&& u.e) ||| (wt k b i 3 &&& u.b) ||| (wt k b i 4 &&& u.c),
   (wt k b i 1 &&& u.e) ||| (wt k b i 2 &&& u.c) ||| (wt k b i 3 &&& u.d) ||| (wt k b i 4 &&& u.b)⟩

-- path k b s m l encodes the order-l weighted independent-set sum
-- on m consecutive sites beginning at s.
def path (k b s : ℕ) : ℕ → ℕ → Masks
  | 0, 0 => unitV k
  | 0, _+1 => zeroV k
  | 1, 0 => unitV k
  | 1, 1 => scale k b s (unitV k)
  | 1, _+2 => zeroV k
  | _+2, 0 => unitV k
  | m+2, l+1 => add (path k b s (m+1) (l+1)) (scale k b (s+(m+1)) (path k b s m l))

def cycle (k b l : ℕ) := (add (path k b 0 12 (l+1)) (path k b 1 10 l)).a
def accept (k b : ℕ) := cycle k b 0 &&& cycle k b 1 &&& cycle k b 2 &&&
  cycle k b 3 &&& cycle k b 4 &&& cycle k b 5
def prod (k b : ℕ) : ℕ → Masks
  | 0 => unitV k
  | m+1 => scale k b m (prod k b m)

-- Combine counts in adjacent binary fields of equal width, doubling the width.
def pop (k : ℕ) : ℕ → ℕ → ℕ
  | 0, t => t
  | i+1, t =>
    let d := 2^i
    let u := pop k i t
    let m := full k / ((1 <<< d) + 1)
    (u &&& m) + ((u >>> d) &&& m)
def row (k b : ℕ) :=
  let c := fun j => pop k (2*k) (accept k b &&& j)
  let u := prod k b 12
  c u.b + 10000*c u.c + 100000000*c u.d + 1000000000000*c u.e
def census (k : ℕ) := ((List.range (4^(12-k))).map (row k)).sum
lemma count0 : row 9 0 = 6000400000000 := by decide +kernel
lemma count1 : row 9 1 = 8000500020001 := by decide +kernel
lemma count2 : row 9 2 = 1000400020001 := by decide +kernel
lemma count3 : row 9 3 = 3000100020002 := by decide +kernel
lemma count4 : row 9 4 = 9001000000002 := by decide +kernel
lemma count5 : row 9 5 = 4000400020002 := by decide +kernel
lemma count6 : row 9 6 = 6000600030002 := by decide +kernel
lemma count7 : row 9 7 = 6000400050004 := by decide +kernel
lemma count8 : row 9 8 = 7000100030002 := by decide +kernel
lemma count9 : row 9 9 = 4000500020002 := by decide +kernel
lemma count10 : row 9 10 = 4000200040002 := by decide +kernel
lemma count11 : row 9 11 = 6000400030000 := by decide +kernel
lemma count12 : row 9 12 = 300010000 := by decide +kernel
lemma count13 : row 9 13 = 3000700010006 := by decide +kernel
lemma count14 : row 9 14 = 4000000020001 := by decide +kernel
lemma count15 : row 9 15 = 7000400040007 := by decide +kernel
lemma count16 : row 9 16 = 9001000000002 := by decide +kernel
lemma count17 : row 9 17 = 6000700010006 := by decide +kernel
lemma count18 : row 9 18 = 5000600040004 := by decide +kernel
lemma count19 : row 9 19 = 4000300030002 := by decide +kernel
lemma count20 : row 9 20 = 4001000000002 := by decide +kernel
lemma count21 : row 9 21 = 2000100010004 := by decide +kernel
lemma count22 : row 9 22 = 2000400040002 := by decide +kernel
lemma count23 : row 9 23 = 4000600010004 := by decide +kernel
lemma count24 : row 9 24 = 3000200020005 := by decide +kernel
lemma count25 : row 9 25 = 3000100030004 := by decide +kernel
lemma count26 : row 9 26 = 7000600030001 := by decide +kernel
lemma count27 : row 9 27 = 6000500050006 := by decide +kernel
lemma count28 : row 9 28 = 4001000040002 := by decide +kernel
lemma count29 : row 9 29 = 4000500040006 := by decide +kernel
lemma count30 : row 9 30 = 4000200030004 := by decide +kernel
lemma count31 : row 9 31 = 300040006 := by decide +kernel
lemma count32 : row 9 32 = 7000100030002 := by decide +kernel
lemma count33 : row 9 33 = 7000800010003 := by decide +kernel
lemma count34 : row 9 34 = 7000600060001 := by decide +kernel
lemma count35 : row 9 35 = 3000700020002 := by decide +kernel
lemma count36 : row 9 36 = 3000200020005 := by decide +kernel
lemma count37 : row 9 37 = 2000400010000 := by decide +kernel
lemma count38 : row 9 38 = 7000100010004 := by decide +kernel
lemma count39 : row 9 39 = 3000600060003 := by decide +kernel
lemma count40 : row 9 40 = 6000200040002 := by decide +kernel
lemma count41 : row 9 41 = 9000600070002 := by decide +kernel
lemma count42 : row 9 42 = 5000100080002 := by decide +kernel
lemma count43 : row 9 43 = 4000100060004 := by decide +kernel
lemma count44 : row 9 44 = 3000300050003 := by decide +kernel
lemma count45 : row 9 45 = 3000400040002 := by decide +kernel
lemma count46 : row 9 46 = 8000300070001 := by decide +kernel
lemma count47 : row 9 47 = 4000500040006 := by decide +kernel
lemma count48 : row 9 48 = 300010000 := by decide +kernel
lemma count49 : row 9 49 = 1000700040001 := by decide +kernel
lemma count50 : row 9 50 = 1000400030003 := by decide +kernel
lemma count51 : row 9 51 = 2000200020002 := by decide +kernel
lemma count52 : row 9 52 = 4001000040002 := by decide +kernel
lemma count53 : row 9 53 = 3000600020006 := by decide +kernel
lemma count54 : row 9 54 = 4000100030003 := by decide +kernel
lemma count55 : row 9 55 = 2000200070003 := by decide +kernel
lemma count56 : row 9 56 = 3000300050003 := by decide +kernel
lemma count57 : row 9 57 = 3000400030001 := by decide +kernel
lemma count58 : row 9 58 = 5000200040002 := by decide +kernel
lemma count59 : row 9 59 = 2000300030004 := by decide +kernel
lemma count60 : row 9 60 = 2000200020000 := by decide +kernel
lemma count61 : row 9 61 = 4000200020004 := by decide +kernel
lemma count62 : row 9 62 = 6000200090007 := by decide +kernel
lemma count63 : row 9 63 = 2000200010003 := by decide +kernel
end LUThirteen

open LUThirteen in
theorem lu_cyclic_count_residue_obstruction :
    census 9 = 270026002000180 ∧ census 9 % 5 = 0 ∧
    ∀ j : ℕ, j<4 → (census 9 / 10000^j % 10000) % 5 = 0 := by
  have h : census 9 = 270026002000180 := by
    have e : List.range (4^(12-9)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] := by decide
    simp only [census,e,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      count0,count1,count2,count3,count4,count5,count6,count7,
      count8,count9,count10,count11,count12,count13,count14,count15,
      count16,count17,count18,count19,count20,count21,count22,count23,
      count24,count25,count26,count27,count28,count29,count30,count31,
      count32,count33,count34,count35,count36,count37,count38,count39,
      count40,count41,count42,count43,count44,count45,count46,count47,
      count48,count49,count50,count51,count52,count53,count54,count55,
      count56,count57,count58,count59,count60,count61,count62,count63]
    decide
  rw [h]
  refine ⟨rfl, by decide, ?_⟩
  intro j hj
  interval_cases j <;> decide
