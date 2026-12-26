import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitTrappedExists
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsTakesOfSubset
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.EpmmsMinimumSquaresDivider
import AFTD.Kb.GameTheoryEconomics.EpmmsMixedFavorite
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy

/-!
# epmms_single_missing_trap

Topic: fair_division   Node: 31420d085333

Provenance: helper lemma. OP-3130, IN-2742. Step in the paired turn route in state/campaigns/exact_epmms_all_additive_goods.md. AFTD experiments 79306–79456. Compare arXiv:2612.06515 Section 6 on pairwise acceptance and arXiv:2612.28336 on the four-agent case.

One voter in a four-voter instance with nonnegative additive prices can be trapped at X,Y while no partition of the goods outside X has all three parts priced at least at X for that voter. Thus the second voter in the proposed paired turn step cannot simply be omitted.
-/

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Twelve
abbrev weighted := E3130.Nine.weighted
def mass (x : ℕ) := weighted x 0 18280 + weighted x 1 17560 + weighted x 2 6544 +
    weighted x 3 14928 + weighted x 4 13728 + weighted x 5 10536 +
    weighted x 6 2952 + weighted x 7 10856 + weighted x 8 10696 +
    weighted x 9 13765 + weighted x 10 10569 + weighted x 11 10538
def front (e : Bool) : List ℕ := if e then [513,532,1036,3584] else [9,81,134,204,304,480]

-- Each row contains the companion bound, additive charges, and a short list
-- of improving cuts for all companions that exceed this bound.
def rowData (d : ℕ) : ℕ × List (ℕ × ℕ) × List ℕ :=
  if d = 9 then (38656,[(1,1252),(2,1979),(5,627),(6,2215),(7,307),(8,467),(10,594),(11,624)],[3,73,13,41,392,3080,25,37]) else
  if d = 81 then (36971,[(1,1005),(2,234),(5,40),(7,771),(8,771),(9,1005),(10,468),(11,468)],[3,73,577,37,400,3152]) else
  if d = 134 then (37008,[(0,1006),(4,1041),(5,504),(8,344),(9,1005),(10,471),(11,502)],[3,14,22,518,102,1094,162]) else
  if d = 204 then (35317,[(0,24),(1,24),(4,12),(5,12),(8,12),(9,12),(10,12),(11,12)],[74,73,92,168,596,392]) else
  if d = 304 then (36176,[(1,336),(2,405),(3,16),(7,405),(9,405),(10,405),(11,405)],[289,800,1296,176,290,368,102]) else
  if d = 480 then (35840,[(2,200),(3,399),(4,399),(9,51),(10,200),(11,200)],[176,672,161,1472,74]) else
  if d = 513 then (36302,[],[3,9,517,577,545,3584,37,145]) else
  if d = 532 then (35840,[(6,606)],[28,21,22,560,400]) else
  if d = 1036 then (36303,[],[9,10,28,524,140]) else
  if d = 3584 then (49279,[(0,7123),(1,4564),(2,1666),(3,7123),(4,5217),(5,3638),(6,1819),(7,5304),(8,5304)],[3074,3080,1792,1664,1552,37]) else
  (0,[],[])

def charge (d g : ℕ) := ((rowData d).2.1.map (fun r => weighted g r.1 r.2)).sum
def ceiling (d : ℕ) := (rowData d).1
def cap (e : Bool) (d : ℕ) := mass d + if e then 160 else 0

def cert (d g z : ℕ) : Bool :=
  decide (z &&& (d ||| g) = z ∧ mass d < mass z ∧ mass z < mass g)

def guard (e : Bool) (d g : ℕ) : Bool :=
  decide (max (cap e d + 1) (mass g) + charge d g ≤ ceiling d)

def test (e : Bool) (d g : ℕ) : Bool :=
  guard e d g || (decide (cap e d + 1 < mass g) && (rowData d).2.2.any (cert d g))

def checkRow (e : Bool) (d : ℕ) : Bool :=
  decide (d < 4096 ∧ cap e d + 3 * ceiling d + charge d d < 141112 + charge d 4095) &&
    E3130.Nine.allBits (test e d) 12 (4095 ^^^ d) 0

set_option maxHeartbeats 16000000 in
lemma fullTest (e : Bool) : (front e).all (checkRow e) = true := by
  cases e <;> decide +kernel

lemma lowMask {x : ℕ} (lt : x < 4096) : x &&& 4095 = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& (2^12-1)).testBit i = _
  by_cases h : i < 12
  · rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]; simp [h]
  have l : x < 2^i := lt.trans_le (show 2^12 ≤ 2^i by
    exact Nat.pow_le_pow_right (by decide) (by omega))
  simp [Nat.testBit_lt_two_pow l]

lemma boundNot {x y : ℕ} (lt : x < 4096) (dj : x &&& y = 0) :
    x &&& (4095 ^^^ y) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a := congrArg (fun k : ℕ => k.testBit i) (lowMask lt)
  have b := congrArg (fun k : ℕ => k.testBit i) dj
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at a b ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all


lemma checked {e : Bool} {d : ℕ} (h : d ∈ front e) :
    (d < 4096 ∧ cap e d + 3 * ceiling d + charge d d < 141112 + charge d 4095) ∧
    ∀ g < 4096, g &&& d = 0 →
    max (cap e d + 1) (mass g) + charge d g ≤ ceiling d ∨
      (cap e d + 1 < mass g ∧ ∃ z, z &&& (d ||| g) = z ∧ mass d < mass z ∧ mass z < mass g) := by
  have t := List.all_eq_true.mp (fullTest e) d h
  rw [checkRow,Bool.and_eq_true] at t
  refine ⟨of_decide_eq_true t.1,?_⟩
  intro g lt dj
  have b := E3130.Nine.allBits_ok t.2 (boundNot lt dj) lt
  rw [Nat.zero_or,test,Bool.or_eq_true,Bool.and_eq_true] at b
  rcases b with b|⟨x,y⟩
  · exact .inl (of_decide_eq_true b)
  obtain ⟨z,_,q⟩ := List.any_eq_true.mp y
  exact .inr ⟨of_decide_eq_true x,z,by simpa [cert] using q⟩
end E3130.Twelve

set_option maxHeartbeats 4000000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Twelve
abbrev N := 172
abbrev Bag := Goods N
def big : Bag := {0,1,2,3,4,5,6,7,8,9,10,11}
def headSet (k : ℕ) : Bag := big.filter fun j => k.testBit j.val
def small : Bag := univ \ big
def label (A : Bag) (i : ℕ) := if t : i < N then decide ((⟨i,t⟩ : Fin N) ∈ A) else false
def build (A : Bag) : ℕ → ℕ
  | 0 => 0
  | n+1 => (if label A n then 2^n else 0) ||| build A n
def key (A : Bag) := build A 12
def val12 (i : Fin N) : ℕ :=
  match i.val with
  | 0 => 18280
  | 1 => 17560
  | 2 => 6544
  | 3 => 14928
  | 4 => 13728
  | 5 => 10536
  | 6 => 2952
  | 7 => 10856
  | 8 => 10696
  | 9 => 13765
  | 10 => 10569
  | 11 => 10538
  | _ => 1
noncomputable def rate (i : Fin N) : ℝ := val12 i
noncomputable def profile (_ : Fin 4) := rate
lemma nn (i : Fin N) : 0 ≤ rate i := Nat.cast_nonneg _
lemma nonneg (j i) : 0 ≤ profile j i := nn i
variable {D A B C Y : Bag} {x y i : ℕ}

lemma big_mem (j : Fin N) : j ∈ big ↔ j.val < 12 := by
  simp only [big,mem_insert,mem_singleton,Fin.ext_iff,
    show (0 : Fin N).val = 0 by rfl,
    show (1 : Fin N).val = 1 by rfl,
    show (2 : Fin N).val = 2 by rfl,
    show (3 : Fin N).val = 3 by rfl,
    show (4 : Fin N).val = 4 by rfl,
    show (5 : Fin N).val = 5 by rfl,
    show (6 : Fin N).val = 6 by rfl,
    show (7 : Fin N).val = 7 by rfl,
    show (8 : Fin N).val = 8 by rfl,
    show (9 : Fin N).val = 9 by rfl,
    show (10 : Fin N).val = 10 by rfl,
    show (11 : Fin N).val = 11 by rfl]
  omega

lemma bound (A : Bag) : key A < 4096 := by
  have aux (n : ℕ) : build A n < 2^n := by
    induction n with
    | zero => simp [build]
    | succ n ih =>
      rw [build]
      apply Nat.or_lt_two_pow
      · split <;> have := Nat.two_pow_pos n <;> rw [pow_succ] <;> omega
      exact ih.trans_le (by rw [pow_succ]; omega)
  exact aux 12

lemma bits (A : Bag) (i : ℕ) : (key A).testBit i = true ↔ i < 12 ∧ label A i := by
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
  exact aux 12

lemma encode (A : Bag) (j : Fin N) :
    (key A).testBit j.val = true ↔ j ∈ A ∧ j ∈ big := by
  rw [bits,big_mem]
  simp [label,and_comm]

lemma key_ext {z w : ℕ} (hz : z < 4096) (hw : w < 4096)
    (f : ∀ j : Fin N, z.testBit j.val = true ↔ w.testBit j.val = true) : z = w := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases lt : j < N
  · exact Bool.eq_iff_iff.mpr (f ⟨j,lt⟩)
  have lo : 4096 ≤ 2^j := show 2^12 ≤ 2^j from Nat.pow_le_pow_right (by decide)
    (show 12 ≤ j by unfold N at lt; omega)
  rw [Nat.testBit_lt_two_pow (hz.trans_le lo),Nat.testBit_lt_two_pow (hw.trans_le lo)]

lemma head_mem (j : Fin N) : j ∈ headSet x ↔ j ∈ big ∧ x.testBit j.val := mem_filter
lemma head_key (A : Bag) : headSet (key A) = A ∩ big := by
  ext j
  simp [head_mem,encode]

lemma key_head (hx : x < 4096) : key (headSet x) = x := by
  apply key_ext (bound _) hx
  intro j
  rw [encode,head_mem]
  by_cases b : j ∈ big
  · simp [b]
  have l : 12 ≤ j.val := le_of_not_gt (mt (big_mem j).mpr b)
  have e : x < 2^j.val := hx.trans_le (show 2^12 ≤ 2^j.val from Nat.pow_le_pow_right (by decide) l)
  simp [Nat.testBit_lt_two_pow e]

lemma key_union (A B : Bag) : key (A ∪ B) = key A ||| key B := by
  apply key_ext (bound _) (Nat.or_lt_two_pow (n:=12) (bound A) (bound B))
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

lemma key_whole : key (univ : Bag) = 4095 := by
  apply key_ext (bound _) (by decide)
  intro j
  change _ ↔ (2^12-1 : ℕ).testBit j.val = true
  rw [Nat.testBit_two_pow_sub_one]; simp [encode,big_mem]

lemma bit_weight (x n c : ℕ) : weighted x n c = if x.testBit n then c else 0 :=
  E3130.Nine.bit_weight x n c

lemma mass_of (x : ℕ) : worth rate (headSet x) = (mass x : ℝ) := by
  change ∑ j ∈ big.filter (fun j => x.testBit j.val), rate j = _
  rw [sum_filter]
  simp [big,rate,val12,mass,bit_weight,apply_ite (Nat.cast : ℕ → ℝ),add_assoc,
    show 2 % N = 2 by rfl, show 3 % N = 3 by rfl, show 4 % N = 4 by rfl, show 5 % N = 5 by rfl, show 6 % N = 6 by rfl, show 7 % N = 7 by rfl, show 8 % N = 8 by rfl,
    show 9 % N = 9 by rfl, show 10 % N = 10 by rfl, show 11 % N = 11 by rfl]

lemma unit (j : Fin N) (h : j ∉ big) : rate j = 1 := by
  have : 12 ≤ j.val := le_of_not_gt (mt (big_mem j).mpr h)
  unfold rate val12
  split <;> first | omega | norm_num

lemma sum_small : worth rate small = 160 := by
  have card : big.card = 12 := by decide
  calc
    _ = ∑ _j ∈ small, (1 : ℝ) := sum_congr rfl fun j hj => unit j (mem_sdiff.mp hj).2
    _ = 160 := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      unfold small
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,card]
      norm_num [N]

lemma mass_key (A : Bag) :
    worth rate A = (mass (key A) : ℝ) + worth rate (A \ big) := by
  rw [← mass_of,head_key]
  exact (sum_inter_add_sum_sdiff A big rate).symm

lemma all_mass : worth rate (univ : Bag) = 141112 := by
  rw [mass_key,key_whole,show mass 4095 = 140952 by decide]
  change _ + worth rate small = _
  rw [sum_small]
  norm_num

def endSet (x : ℕ) := headSet x ∪ small

lemma endWorth (x : ℕ) : worth rate (endSet x) = (mass x : ℝ) + 160 := by
  have ds : Disjoint (headSet x) small :=
    disjoint_left.mpr fun j hj h => (mem_sdiff.mp h).2 ((head_mem j).mp hj).1
  rw [endSet,worth_add _ ds,mass_of,sum_small]

lemma splitFour {x y z w : ℕ}
    (_hx : x < 4096) (_hy : y < 4096) (_hz : z < 4096) (_hw : w < 4096)
    (dx : x &&& y = 0) (dy : (x ||| y) &&& z = 0)
    (dz : (x ||| y ||| z) &&& w = 0)
    (eq : x ||| y ||| z ||| w = 4095) :
    four (headSet x) (headSet y) (headSet z) (endSet w) := by
  intro j
  have tab (n : ℕ) := fun (e : n = 0) => congrArg (fun t : ℕ => t.testBit j.val) e
  have p := tab _ dx
  have q := tab _ dy
  have r := tab _ dz
  have f := congrArg (fun t : ℕ => t.testBit j.val) eq
  rw [← key_whole] at f
  have g := encode univ j
  simp only [Nat.testBit_and,Nat.testBit_or,Nat.zero_testBit] at p q r f
  simp only [endSet,mem_union,head_mem,small,mem_sdiff,mem_univ,true_and] at g ⊢
  grind

lemma unionFour (p : four D A B C) : D ∪ A ∪ B ∪ C = univ := by
  apply eq_univ_of_forall
  intro j
  have := p j
  simp only [mem_union]
  grind

lemma totalFour (p : four D A B C) :
    worth rate D + worth rate A + worth rate B + worth rate C = 141112 := by
  have dc : Disjoint (D ∪ A ∪ B) C := disjoint_union_left.mpr
    ⟨disjoint_union_left.mpr ⟨p.cd.bc.dj,p.ab.cd.bc.dj⟩,p.bc.ab.cd.bc.dj⟩
  have e := all_mass
  rw [← unionFour p,worth_add _ dc,sum3 p] at e
  exact e

lemma sumCode (p : four D A B C) (f : ℕ → ℕ)
    (add : ∀ {x y : ℕ}, x &&& y = 0 → f (x ||| y) = f x + f y) :
    f 4095 = f (key D) + f (key A) + f (key B) + f (key C) := by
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

end E3130.Twelve

set_option maxHeartbeats 3500000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Twelve
variable {D A B C G : Bag} {d x y : ℕ} {e : Bool}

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


lemma chargeAdd (dj : x &&& y = 0) (d : ℕ) :
    charge d (x ||| y) = charge d x + charge d y := by
  unfold charge
  generalize (rowData d).2.1 = L
  induction L with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    rw [show weighted (x ||| y) a.1 a.2 = weighted x a.1 a.2 + weighted y a.1 a.2 from
      E3130.Nine.wadd dj _ _]
    omega

lemma frontCost (s : ok rate D G) (dj : Disjoint D G)
    (lo : key D ∈ front e) (p : worth rate D ≤ cap e (key D)) :
    worth rate G + charge (key D) (key G) ≤ (ceiling (key D) : ℝ) := by
  rcases (checked lo).2 _ (bound G) (key_dj dj.symm) with h|⟨a,z,sub,u,w⟩
  · have r : max ((cap e (key D) : ℝ) + 1) (mass (key G) : ℝ) + charge (key D) (key G) ≤
        (ceiling (key D) : ℝ) := by exact_mod_cast h
    apply le_trans _ r
    apply add_le_add_left
    rcases companion s dj with b|b
    · exact (b.trans (add_le_add_left p _)).trans (le_max_left _ _)
    exact b.le.trans (le_max_right _ _)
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
  have a' : (cap e (key D) : ℝ)+1 < mass (key G) := by exact_mod_cast a
  linarith


lemma frontNo (t : takes profile 0 D) (lo : key D ∈ front e)
    (p : worth rate D ≤ cap e (key D)) : False := by
  obtain ⟨A,B,C,f,sa,sb,sc⟩ := fourWitness t
  have q := (checked lo).1.2
  have h : (cap e (key D) : ℝ) + 3 * ceiling (key D) + charge (key D) (key D) <
      (141112 : ℝ) + charge (key D) 4095 := by exact_mod_cast q
  have a := frontCost sa f.dj lo p
  have b := frontCost sb f.bc.dj lo p
  have c := frontCost sc f.cd.bc.dj lo p
  rw [sumCode f (charge (key D)) (fun dj => chargeAdd dj _)] at h
  push_cast at h
  linarith only [h,a,b,c,p,totalFour f]

lemma frontReject {e : Bool} {k : ℕ} (h : k ∈ front e) :
    ¬takes profile 0 (if e then endSet k else headSet k) := by
  intro t
  have l := (checked h).1.1
  apply frontNo (e:=e) t
  · cases e <;> simp only [Bool.false_eq_true,if_false,if_true,endSet,key_union,key_head l,
      key_small,Nat.or_zero] <;> exact h
  cases e
  · simp [cap,key_head l,mass_of]
  simp only [if_true,endWorth,cap,key_union,endSet,key_head l,key_small,Nat.or_zero]
  norm_num
  exact (endWorth k).le

end E3130.Twelve

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
open E3130 Finset
namespace E3130.Twelve

-- A bit mask, optionally padded with all the unit goods.
def frontBag (e : Bool) (x : ℕ) : Bag := if e then endSet x else headSet x

lemma frontMem {e : Bool} {x : ℕ} (j : Fin N) :
    j ∈ frontBag e x ↔ (j ∈ big ∧ x.testBit j.val = true) ∨ (e = true ∧ j ∉ big) := by
  cases e <;> simp [frontBag,endSet,head_mem,small]

lemma frontPad {e : Bool} {x y : ℕ} (h : x &&& y = x)
    (t : takes profile 0 (frontBag e x)) : takes profile 0 (frontBag e y) := by
  refine epmms_takes_of_subset profile nonneg 0 _ _ ?_ t
  intro j hj
  rw [frontMem] at hj ⊢
  rcases hj with ⟨b,m⟩|p
  · have c := congrArg (fun k : ℕ => k.testBit j.val) h
    rw [Nat.testBit_and,m,Bool.true_and] at c
    exact .inl ⟨b,c⟩
  exact .inr p

def frontChange (x : ℕ) (i j : Fin N) : ℕ :=
  (x ^^^ (1 <<< i.val)) ||| (1 <<< j.val)

def frontStep (x : ℕ) (i j : Fin N) : Bool :=
  decide (i.val < 12 ∧ j.val < 12 ∧ x.testBit i.val = true ∧ x.testBit j.val = false ∧
    val12 i ≤ val12 j)

lemma frontUpgrade {e : Bool} {x : ℕ} {i j : Fin N}
    (h : frontStep x i j = true) (t : takes profile 0 (frontBag e x)) :
    takes profile 0 (frontBag e (frontChange x i j)) := by
  rw [frontStep,decide_eq_true_eq] at h
  obtain ⟨ib,jb,ix,jx,pr⟩ := h
  have bi := (big_mem i).mpr ib
  have bj := (big_mem j).mpr jb
  have hi : i ∈ frontBag e x := (frontMem i).mpr (.inl ⟨bi,ix⟩)
  have hj : j ∉ frontBag e x := by simp [frontMem,bj,jx]
  have price : profile 0 i ≤ profile 0 j := by
    change (val12 i : ℝ) ≤ val12 j
    exact_mod_cast pr
  have sw : takes profile 0 (E3130.Ordering.Relabel (Equiv.swap i j) (frontBag e x)) := by
    apply E3130.Ordering.move _ nonneg t
    · intro k hk
      by_cases ki : k = i
      · simpa [ki] using price
      have kj : k ≠ j := by rintro rfl; contradiction
      simp [Equiv.swap_apply_of_ne_of_ne ki kj]
    intro k hk
    by_cases kj : k = j
    · simpa [kj] using price
    have ki : k ≠ i := by rintro rfl; contradiction
    simp [Equiv.swap_apply_of_ne_of_ne ki kj]
  refine epmms_takes_of_subset profile nonneg 0 _ _ ?_ sw
  intro g hg
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hg
  change Equiv.swap i j k ∈ frontBag e (frontChange x i j)
  by_cases ki : k = i
  · subst k
    rw [Equiv.swap_apply_left]
    exact (frontMem j).mpr (.inl ⟨bj,by simp [frontChange,Nat.shiftLeft_eq]⟩)
  have kj : k ≠ j := by rintro rfl; contradiction
  rw [Equiv.swap_apply_of_ne_of_ne ki kj,frontMem]
  rcases (frontMem k).mp hk with ⟨b,m⟩|p
  · have ne : i.val ≠ k.val := fun a => ki (Fin.ext a.symm)
    exact .inl ⟨b,by simp [frontChange,Nat.shiftLeft_eq,Nat.testBit_two_pow,ne,m]⟩
  exact .inr p

-- Pick a most valuable unmatched named good. The step check verifies each
-- comparison on the actual prices, so correctness needs no sorting premise.
def frontPick (x : ℕ) : Fin N :=
  if x &&& 1 ≠ 0 then 0 else
  if x &&& 2 ≠ 0 then 1 else
  if x &&& 8 ≠ 0 then 3 else
  if x &&& 512 ≠ 0 then 9 else
  if x &&& 16 ≠ 0 then 4 else
  if x &&& 128 ≠ 0 then 7 else
  if x &&& 256 ≠ 0 then 8 else
  if x &&& 1024 ≠ 0 then 10 else
  if x &&& 2048 ≠ 0 then 11 else
  if x &&& 32 ≠ 0 then 5 else
  if x &&& 4 ≠ 0 then 2 else 6

def frontMoves : ℕ → ℕ → ℕ → Bool
  | 0, x, y => decide (x &&& y = x)
  | n+1, x, y =>
    let i := frontPick (x ^^^ (x &&& y))
    let j := frontPick (y ^^^ (x &&& y))
    decide (x &&& y = x) ||
      (frontStep x i j && frontMoves n (frontChange x i j) y)

lemma frontMoves_ok {n x y : ℕ} {e : Bool} (h : frontMoves n x y = true)
    (t : takes profile 0 (frontBag e x)) : takes profile 0 (frontBag e y) := by
  induction n generalizing x with
  | zero =>
    rw [frontMoves,decide_eq_true_eq] at h
    exact frontPad h t
  | succ n ih =>
    simp only [frontMoves,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with sub|⟨step,more⟩
    · exact frontPad sub t
    exact ih more (frontUpgrade step t)

def frontCheck (e : Bool) (x : ℕ) : Bool :=
  decide (35040 < mass x ∧ (e = true ∨ x ≠ 332 ∧ x ≠ 204)) ||
    (front e).any (frontMoves 4 x)

lemma frontTop : E3130.Nine.allBits (frontCheck false) 12 511 0 = true := by
  decide +kernel

lemma frontY₁ : E3130.Nine.allBits (frontCheck true) 12 3587 0 = true := by
  decide +kernel

lemma frontY₂ : E3130.Nine.allBits (frontCheck true) 12 3612 0 = true := by
  decide +kernel

lemma frontValid {e : Bool} {r : ℕ} {D : Bag}
    (all : E3130.Nine.allBits (frontCheck e) 12 r 0 = true)
    (t : takes profile 0 D) (s : D ⊆ frontBag e r) :
    35040 < mass (key D) ∧ (e = true ∨ key D ≠ 332 ∧ key D ≠ 204) := by
  have sub : key D &&& r = key D := by
    apply key_ext (Nat.and_le_left.trans_lt (bound D)) (bound D)
    intro j
    rw [Nat.testBit_and,Bool.and_eq_true]
    refine ⟨fun z => z.1,fun z => ⟨z,?_⟩⟩
    obtain ⟨jd,jb⟩ := (encode D j).mp z
    exact (((frontMem j).mp (s jd)).resolve_right (fun h => h.2 jb)).2
  have h := E3130.Nine.allBits_ok all sub (bound D)
  rw [Nat.zero_or,frontCheck,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ok|bad
  · exact ok
  obtain ⟨k,hk,go⟩ := List.any_eq_true.mp bad
  have td : takes profile 0 (frontBag e (key D)) := by
    refine epmms_takes_of_subset profile nonneg 0 _ _ ?_ t
    intro j jd
    apply (frontMem j).mpr
    by_cases jb : j ∈ big
    · exact .inl ⟨jb,(encode D j).mpr ⟨jd,jb⟩⟩
    exact .inr (((frontMem j).mp (s jd)).resolve_left (fun h => jb h.1))
  exact (frontReject (e:=e) (k:=k) hk (frontMoves_ok go td)).elim

lemma topValid {D : Bag} (t : takes profile 0 D) (s : D ⊆ headSet 511) :
    35040 < mass (key D) ∧ key D ≠ 332 ∧ key D ≠ 204 := by
  simpa using frontValid frontTop t s

lemma yValid {D : Bag} (t : takes profile 0 D)
    (s : D ⊆ endSet 3587 ∨ D ⊆ endSet 3612) : 35040 < mass (key D) := by
  rcases s with s|s
  · exact (frontValid frontY₁ t s).1
  exact (frontValid frontY₂ t s).1

end E3130.Twelve

set_option maxHeartbeats 2500000
open E3130 E3130.Spare E3130.Sieve Finset
namespace E3130.Twelve

-- Outside X, every bundle with a feasible named-good mass needs good 0 or 3.
def missCheck (x : ℕ) : Bool :=
  decide (mass x < 34880 ∨ 35992 < mass x ∨ x.testBit 0 = true ∨ x.testBit 3 = true)

lemma missAll : E3130.Nine.allBits missCheck 12 3615 0 = true := by
  decide +kernel

lemma missMask {x y : ℕ} (lt : x < 4096) (dj : x &&& y = 0) :
    x &&& (4095 ^^^ y) = x := by
  have low : x &&& 4095 = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    change (x &&& (2^12-1)).testBit i = _
    by_cases h : i < 12
    · rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one]; simp [h]
    have l : x < 2^i := lt.trans_le (show 2^12 ≤ 2^i by
      exact Nat.pow_le_pow_right (by decide) (by omega))
    simp [Nat.testBit_lt_two_pow l]
  apply Nat.eq_of_testBit_eq
  intro i
  have a := congrArg (fun k : ℕ => k.testBit i) low
  have b := congrArg (fun k : ℕ => k.testBit i) dj
  simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit] at a b ⊢
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

lemma missAnchor {P Q R : Bag} (p : four P Q R (headSet 480))
    (hp : worth rate (headSet 480) ≤ worth rate P)
    (hq : worth rate (headSet 480) ≤ worth rate Q)
    (hr : worth rate (headSet 480) ≤ worth rate R) :
    (0 : Fin N) ∈ P ∨ (3 : Fin N) ∈ P := by
  have dx := key_dj p.cd.bc.dj
  rw [key_head (x:=480) (by decide)] at dx
  have sub : key P &&& 3615 = key P := missMask (bound P) dx
  have hit := E3130.Nine.allBits_ok missAll sub (bound P)
  rw [Nat.zero_or,missCheck,decide_eq_true_eq] at hit
  have x : worth rate (headSet 480) = 35040 := by
    rw [mass_of,show mass 480 = 35040 by decide]
    norm_num
  rcases hit with lo|hi|z|t
  · have s : P \ big ⊆ small :=
      fun j hj => mem_sdiff.mpr ⟨mem_univ j,(mem_sdiff.mp hj).2⟩
    have sm := worth_mon rate nn s
    have a : (mass (key P) : ℝ) < 34880 := by exact_mod_cast lo
    linarith only [hp,x,mass_key P,sm,sum_small,a]
  · have h : (mass (key P) : ℝ) ≤ worth rate P := by
      rw [← mass_of,head_key]
      exact worth_mon rate nn inter_subset_left
    have a : (35992 : ℝ) < mass (key P) := by exact_mod_cast hi
    linarith only [h,a,x,all_mass,fourSum p rate,hq,hr]
  · exact .inl (((encode P (0 : Fin N)).mp z).1)
  exact .inr (((encode P (3 : Fin N)).mp t).1)

lemma missingX : E3130.Joint.missing rate (headSet 480) := by
  rintro ⟨P,Q,R,p,hp,hq,hr⟩
  have a := missAnchor p hp hq hr
  have b := missAnchor p.ab hq hp hr
  have c := missAnchor p.bc.ab hr hp hq
  have pq := disjoint_left.mp p.dj
  have pr := disjoint_left.mp p.bc.dj
  have qr := disjoint_left.mp p.ab.bc.dj
  rcases a with a|a
  · have d := b.resolve_left (pq a)
    exact qr d (c.resolve_left (pr a))
  have d := b.resolve_right (pq a)
  exact qr d (c.resolve_right (pr a))

end E3130.Twelve

set_option maxHeartbeats 7000000
set_option maxRecDepth 4000
open E3130 E3130.Spare E3130.Obstacle Finset
namespace E3130.Twelve

-- The first nine goods are precisely those outside the fixed last piece.
abbrev good12 (x : ℕ) : Prop := 35040 < mass x ∧ x ≠ 332 ∧ x ≠ 204
abbrev hit12 (x : ℕ) : Prop := x &&& 3 ≠ 0 ∧ x &&& 28 ≠ 0 ∧ x &&& 480 ≠ 0
abbrev pair12 (x y : ℕ) : Prop :=
  (x ||| y = 31 → x = 3 ∨ x = 28) ∧
  (x ||| y ≠ 377 ∧ x ||| y ≠ 430 ∧ x ||| y ≠ 483 ∧ x ||| y ≠ 508) ∧
  (good12 (511 ^^^ (x ||| y)) → hit12 x ∨ hit12 y)

def row12 (x : ℕ) : Bool :=
  if good12 x then
    E3130.Nine.allBits (fun y => decide (good12 y → pair12 x y)) 9 (511 ^^^ x) 0
  else true

lemma pairsAll12 : E3130.Nine.allBits row12 9 511 0 = true := by
  decide +kernel

variable {D E A B P Q R : Bag} {x y z : ℕ}

lemma join12 (x y : ℕ) : headSet x ∪ headSet y = headSet (x ||| y) := by
  ext j
  simp only [mem_union,head_mem,Nat.testBit_or,Bool.or_eq_true,and_or_left]

lemma endJoin12 (x y : ℕ) : headSet x ∪ endSet y = endSet (x ||| y) := by
  unfold endSet
  rw [← union_assoc,join12]

lemma subtop12 (lt : x < 512) : headSet x ⊆ headSet 511 := by
  intro j hj
  obtain ⟨b,k⟩ := (head_mem j).mp hj
  refine (head_mem j).mpr ⟨b,?_⟩
  have h := congrArg (fun n : ℕ => n.testBit j.val) (E3130.Nine.lowMask lt)
  simpa [Nat.testBit_and,k] using h

lemma bound12 (s : D ⊆ headSet 511) : key D < 512 := by
  have h := congrArg key (union_eq_right.mpr s)
  rw [key_union,key_head (by decide)] at h
  exact Nat.lt_succ_of_le (Nat.left_le_or.trans_eq h)

lemma pairFact12 (dj : Disjoint D E) (a : takes profile 0 D) (b : takes profile 0 E)
    (sd : D ⊆ headSet 511) (se : E ⊆ headSet 511) : pair12 (key D) (key E) := by
  have h := E3130.Nine.allBits_ok pairsAll12 (E3130.Nine.lowMask (bound12 sd)) (bound12 sd)
  rw [Nat.zero_or,row12,if_pos (show good12 (key D) from topValid a sd)] at h
  have g := E3130.Nine.allBits_ok h
    (E3130.Nine.boundNot (bound12 se) (key_dj dj.symm)) (bound12 se)
  rw [Nat.zero_or,decide_eq_true_eq] at g
  exact g (topValid b se)

lemma complement12 (u : x ||| y = z) (d : x &&& y = 0) :
    x &&& z = x ∧ z ^^^ x = y := by
  subst z
  constructor <;> apply Nat.eq_of_testBit_eq <;> intro j
  all_goals
    have h := congrArg (fun n : ℕ => n.testBit j) d
    simp only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,Nat.zero_testBit] at h ⊢
    cases a : x.testBit j <;> cases b : y.testBit j <;> simp_all

lemma noPure12 (hyp : x ||| y = 377 ∨ x ||| y = 430 ∨ x ||| y = 483 ∨ x ||| y = 508) :
    ¬double profile 0 (headSet x ∪ headSet y) := by
  rintro ⟨D,E,dj,h,a,b⟩
  rw [join12] at h
  have sub : D ∪ E ⊆ headSet 511 := by
    rw [h]
    exact subtop12 (by omega)
  have k := congrArg key h
  rw [key_union,key_head (by omega)] at k
  have q := (pairFact12 dj a b (subset_union_left.trans sub) (subset_union_right.trans sub)).2.1
  rw [k] at q
  tauto

lemma noMixed12 (hyp : z = 3587 ∨ z = 3612) : ¬double profile 0 (endSet z) := by
  have check : E3130.Nine.allBits
      (fun x => decide (35040 < mass x → mass (z ^^^ x) ≤ 35040)) 12 z 0 = true := by
    rcases hyp with rfl|rfl <;> decide +kernel
  rintro ⟨D,E,dj,h,a,b⟩
  have sub {G : Bag} (s : G ⊆ D ∪ E) : G ⊆ endSet 3587 ∨ G ⊆ endSet 3612 := by
    rw [h] at s
    rcases hyp with rfl|rfl
    · exact .inl s
    exact .inr s
  have k := congrArg key h
  rw [key_union,endSet,key_union,key_head (by omega),key_small,Nat.or_zero] at k
  obtain ⟨mask,rest⟩ := complement12 k (key_dj dj)
  have f := E3130.Nine.allBits_ok check mask (bound D)
  rw [Nat.zero_or,decide_eq_true_eq,rest] at f
  exact (yValid b (sub subset_union_right)).not_ge (f (yValid a (sub subset_union_left)))

lemma base12 : four (headSet 3) (headSet 28) (headSet 480) (endSet 3584) := by
  apply splitFour <;> decide

lemma complete12 (p : four P Q R (endSet 3584)) : P ∪ Q ∪ R = headSet 511 := by
  have s : headSet 3 ∪ headSet 28 ∪ headSet 480 = headSet 511 := by
    rw [join12,join12,show (3 : ℕ) ||| 28 ||| 480 = 511 by decide]
  rw [← s]
  ext j
  have h := p j
  have g := base12 j
  simp only [mem_union]
  grind

lemma inside12 (p : four P Q R (endSet 3584)) : P ⊆ headSet 511 := by
  rw [← complete12 p]
  exact subset_union_left.trans subset_union_left

lemma rest12 (p : four P Q R (endSet 3584)) : 511 ^^^ (key P ||| key Q) = key R := by
  have d : Disjoint (P ∪ Q) R := disjoint_union_left.mpr ⟨p.bc.dj,p.ab.bc.dj⟩
  have dd := key_dj d
  rw [key_union] at dd
  have k := congrArg key (complete12 p)
  rw [key_union,key_union,key_head (by decide)] at k
  exact (complement12 k dd).2

lemma hitOf12 (p : four P Q R (endSet 3584)) (a : takes profile 0 P)
    (b : takes profile 0 Q) (c : takes profile 0 R) : hit12 (key P) ∨ hit12 (key Q) :=
  (pairFact12 p.dj a b (inside12 p) (inside12 p.ab)).2.2
    (by rw [rest12 p]; exact topValid c (inside12 p.bc.ab))

lemma unique12 (r : drawn profile 0 (headSet 480) (endSet 3584) A B) :
    A = headSet 3 ∨ A = headSet 28 := by
  have f := pairFact12 r.1.dj r.2.1 r.2.2 (inside12 r.1) (inside12 r.1.ab)
  have c := rest12 r.1
  rw [key_head (by decide)] at c
  have t : key A ||| key B = 31 := by
    have h := congrArg (fun i : ℕ => 511 ^^^ i) c
    simpa using h
  have e := head_key A
  have s : A ⊆ big := (inside12 r.1).trans (filter_subset _ _)
  rw [inter_eq_left.mpr s] at e
  rcases f.1 t with h|h <;> rw [h] at e
  · exact .inl e.symm
  exact .inr e.symm

lemma meet12 (h : hit12 (key P)) : E3130.Obstacle.hits profile 0 (headSet 480) (endSet 3584) P := by
  intro A B r
  have f {G : Bag} (e : G = headSet 3 ∨ G = headSet 28) : ¬ Disjoint P G := by
    intro d
    have k := key_dj d
    rcases e with rfl|rfl <;> rw [key_head (by decide)] at k
    · exact h.1 k
    exact h.2.1 k
  refine ⟨f (unique12 r),f (unique12 ⟨r.1.ab,r.2.2,r.2.1⟩),?_⟩
  intro d
  have k := key_dj d
  rw [key_head (by decide)] at k
  exact h.2.2 k

lemma crosses12 (h : hit12 (key P)) : across P (headSet 3) (headSet 28) (headSet 480) := by
  refine ⟨fun t => h.1 ?_,fun t => h.2.1 ?_,fun t => h.2.2 ?_⟩
  all_goals
    have q := key_dj t
    rwa [key_head (by decide)] at q

lemma rejectHead12 (hx : x < 512) (q : mass x ≤ 35040) : ¬takes profile 0 (headSet x) := by
  intro t
  have h := (topValid t (subtop12 hx)).1
  rw [key_head (by omega)] at h
  exact h.not_ge q

lemma trap12 : trapped profile 0 (headSet 480) (endSet 3584) := by
  have q : four (headSet 81) (headSet 134) (headSet 296) (endSet 3584) := by
    apply splitFour <;> decide
  have ax : worth (profile 0) (headSet 480) < worth (profile 0) (headSet 3) := by
    unfold profile
    rw [mass_of,mass_of]
    exact_mod_cast (show mass 480 < mass 3 by decide)
  have bx : worth (profile 0) (headSet 480) < worth (profile 0) (headSet 28) := by
    unfold profile
    rw [mass_of,mass_of]
    exact_mod_cast (show mass 480 < mass 28 by decide)
  have yx : worth (profile 0) (endSet 3584) ≤ worth (profile 0) (headSet 480) := by
    unfold profile
    rw [endWorth,mass_of]
    exact_mod_cast (show mass 3584 + 160 ≤ mass 480 by decide)
  have ny : ¬takes profile 0 (endSet 3584) := by
    intro t
    have sy : endSet 3584 ⊆ endSet 3587 := by
      rw [← show (3 : ℕ) ||| 3584 = 3587 by decide,← endJoin12]
      exact subset_union_right
    have h := yValid t (.inl sy)
    rw [endSet,key_union,key_head (by decide),key_small,Nat.or_zero] at h
    exact h.not_ge (by decide)
  have hard : hardAt profile 0 (headSet 81) (headSet 134) (headSet 296) (endSet 3584) := by
    exact ⟨q,rejectHead12 (by decide) (by decide),rejectHead12 (by decide) (by decide),ny,
      noPure12 (by decide),noPure12 (by decide)⟩
  have noA : ¬double profile 0 (headSet 3 ∪ headSet 480) := noPure12 (by decide)
  have noB : ¬double profile 0 (headSet 28 ∪ headSet 480) := noPure12 (by decide)
  refine ⟨⟨_,_,base12,rejectHead12 (by decide) (by decide),ny,yx,ax.le,bx.le,
    ⟨_,_,_,hard⟩,noA,noB,?_⟩,?_,?_,?_⟩
  · intro P Q R f l m n
    exact (hitOf12 f l m n).imp crosses12 crosses12
  · have e : indexed (0 : Fin 4) 1 2 3 := by unfold indexed; decide
    obtain ⟨A,B,dj,eq,aa,bb⟩ :=
      upperPair nonneg e 0 base12 ax.le bx.le (yx.trans ax.le) (yx.trans bx.le)
    exact ⟨A,B,base12.replace dj eq,aa,bb⟩
  · intro A B r
    rcases unique12 r with rfl|rfl
    · refine ⟨ax,noA,?_⟩
      rw [endJoin12]
      exact noMixed12 (by decide)
    refine ⟨bx,noB,?_⟩
    rw [endJoin12]
    exact noMixed12 (by decide)
  intro P Q R f l m n
  exact (hitOf12 f l m n).imp meet12 meet12

end E3130.Twelve

theorem epmms_single_missing_trap : ∃ (m : ℕ) (u : Fin 4 → Fin m → ℝ),
    (∀ k g, 0 ≤ u k g) ∧ ∃ (a : Fin 4) (X Y : E3130.Goods m),
      E3130.Obstacle.trapped u a X Y ∧ E3130.Joint.missing (u a) X := by
  exact ⟨Twelve.N,Twelve.profile,Twelve.nonneg,0,Twelve.headSet 480,
    Twelve.endSet 3584,Twelve.trap12,Twelve.missingX⟩
