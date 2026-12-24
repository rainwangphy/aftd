import AFTD.Prelude

/-!
# condorcet_rank_shared_chain_obstruction

Topic: social_choice   Node: bafca5d96d37

Provenance: original. Related work: OP-4157, IN-2651. Original obstruction to a proposed rank extension. This is part of the independent attempt on condorcet_dimension_le_four motivated by the opposition bounds in https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/capped_schedule.md.

There exist two finite tables A and B of six digits with natural weights. Both have total weight ten million, taking group sizes 2,1,3. The first meets RankFloor.Source and the second RankFloor.Target. These require the exact marginal and lower product counts at .6,.738 and .55,.6,.61,.726 respectively, except the four positions consisting of the singleton and last group in B at the first two cuts have the weaker .108 lower bound. The first costs at indices (1,2) and (2,2) are at most 3460000 and 7200000. The second cost at (2,4) is at most 3255000. For every real function f with f(.6)≥.1 and f≤RankFloor.limit A on [.55,.61], on that interval f(x)≤.108+3 max(0,x−.6), and cost B 2 4 divided by ten million minus .226 is strictly below f(.6).
-/

namespace RankFloor
structure Row where
  a : ℕ
  b : ℕ
  s : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  w : ℕ
abbrev Law := List Row
def mass : Law → (Row → ℕ) → ℕ
  | [], _ => 0
  | r::D, f => r.w*f r + mass D f

def small (i j : ℕ) := if i < j then 1 else 0
def pair (r : Row) (j : ℕ) := small r.a j + small r.b j
def triple (r : Row) (j : ℕ) := small r.c j + small r.d j + small r.e j

def moment (D : Law) (j i h k : ℕ) :=
  mass D (fun r => (pair r j).choose i * (small r.s j).choose h * (triple r j).choose k)
def test (D : Law) (j t : ℕ) (weak : Bool) :=
  ∀ i : Fin 3, ∀ h : Fin 2, ∀ k : Fin 4,
    let n := i.val+h.val+k.val
    let m := moment D j i.val h.val k.val
    let y := 10000000*t^n*Nat.choose 2 i.val*Nat.choose 3 k.val
    (if weak ∧ i.val=0 ∧ h.val=1 ∧ k.val=3 then 1080000 ≤ m
     else y ≤ 500^n*m) ∧ (n=1 → y = 500^n*m)
def size (D : Law) (m : ℕ) :=
  mass D (fun _ => 1)=10000000 ∧ ∀ r ∈ D,
    r.a ≤ m ∧ r.b ≤ m ∧ r.s ≤ m ∧ r.c ≤ m ∧ r.d ≤ m ∧ r.e ≤ m

def cost (D : Law) (i j : ℕ) :=
  mass D (fun r =>
    let f := (pair r i=2 ∧ r.s < i)
    let g := (triple r j=3 ∧ r.s < j)
    let z := (triple r i=3 ∧ r.s < i)
    (if f ∨ g then 1 else 0) + (if f ∧ z then 1 else 0))

def Source (D : Law) :=
  size D 2 ∧ test D 1 300 false ∧ test D 2 369 false ∧
    cost D 1 2 ≤ 3460000 ∧ cost D 2 2 ≤ 7200000
def Target (D : Law) :=
  size D 4 ∧ test D 1 275 true ∧ test D 2 300 true ∧
    test D 3 305 false ∧ test D 4 363 false ∧ cost D 2 4 ≤ 3255000

def one : Law := [
  ⟨0,0,0,0,0,0,466661⟩,
  ⟨0,0,0,0,0,1,1248781⟩,
  ⟨0,0,0,1,1,1,447460⟩,
  ⟨0,0,1,0,0,2,967587⟩,
  ⟨0,0,2,0,0,0,1068301⟩,
  ⟨0,0,2,2,2,2,364010⟩,
  ⟨0,1,0,0,0,2,20465⟩,
  ⟨0,1,1,1,1,1,1⟩,
  ⟨0,2,0,0,0,0,829440⟩,
  ⟨0,2,0,0,0,2,1318134⟩,
  ⟨0,2,0,2,2,2,706360⟩,
  ⟨1,1,0,0,0,2,868620⟩,
  ⟨1,1,2,1,1,1,178618⟩,
  ⟨1,1,2,2,2,2,322529⟩,
  ⟨2,2,0,1,1,2,94079⟩,
  ⟨2,2,1,1,1,2,412412⟩,
  ⟨2,2,2,0,0,0,686540⟩,
  ⟨2,2,2,2,2,2,2⟩]

def two : Law := [
  ⟨0,0,0,0,0,0,466663⟩,
  ⟨0,0,0,0,0,3,1027545⟩,
  ⟨0,0,0,1,1,2,295944⟩,
  ⟨0,0,3,0,0,4,836492⟩,
  ⟨0,0,3,3,3,4,147407⟩,
  ⟨0,0,4,0,0,0,1395000⟩,
  ⟨0,1,0,0,0,0,1⟩,
  ⟨0,2,0,0,0,0,200000⟩,
  ⟨0,3,0,4,4,4,747380⟩,
  ⟨0,3,1,0,0,0,8639⟩,
  ⟨0,4,0,0,0,0,413439⟩,
  ⟨0,4,0,0,0,4,1292439⟩,
  ⟨1,1,0,3,3,3,91530⟩,
  ⟨1,1,1,0,0,0,1⟩,
  ⟨1,1,1,3,3,3,283579⟩,
  ⟨1,1,2,0,0,4,20999⟩,
  ⟨1,3,1,0,1,1,1⟩,
  ⟨1,4,1,0,0,4,207780⟩,
  ⟨3,3,2,1,2,2,1⟩,
  ⟨3,3,2,3,3,4,79000⟩,
  ⟨3,3,3,0,0,4,108849⟩,
  ⟨3,3,4,4,4,4,594140⟩,
  ⟨4,4,0,0,0,4,965059⟩,
  ⟨4,4,3,0,0,4,65222⟩,
  ⟨4,4,3,2,2,4,2027⟩,
  ⟨4,4,3,3,3,3,2⟩,
  ⟨4,4,3,4,4,4,1⟩,
  ⟨4,4,4,1,1,1,302703⟩,
  ⟨4,4,4,3,3,3,291436⟩,
  ⟨4,4,4,4,4,4,156721⟩]


set_option maxHeartbeats 3500000
set_option maxRecDepth 4096
lemma ok1 : Source one := by
  unfold Source size test
  decide +kernel
lemma ok2 : Target two := by
  unfold Target size test
  decide +kernel

noncomputable def limit (D : Law) (x : ℝ) :=
  let z := max 0 (x-3/5)/(69/500)
  ((1-z)*(cost D 1 2 : ℝ) + z*(cost D 2 2 : ℝ))/10000000 - 119/500

lemma transfer {D : Law} (ok : Source D) (x : ℝ) (xh : x ≤ 61/100) :
    limit D x ≤ 108/1000+3*max 0 (x-3/5) := by
  have h1 : (cost D 1 2 : ℝ) ≤ 3460000 := by exact_mod_cast ok.2.2.2.1
  have h2 : (cost D 2 2 : ℝ) ≤ 7200000 := by exact_mod_cast ok.2.2.2.2
  have e : max 0 (x-3/5) ≤ 1/100 := max_le (by norm_num) (by linarith)
  have z : 0 ≤ max 0 (x-3/5) := le_max_left _ _
  have t := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-max 0 (x-3/5)/(69/500) by linarith)
  have u := mul_le_mul_of_nonneg_left h2 (show 0 ≤ max 0 (x-3/5)/(69/500) by linarith)
  simp only [limit]
  linarith only [t,u,z]

end RankFloor

theorem condorcet_rank_shared_chain_obstruction :
    ∃ A B : RankFloor.Law, RankFloor.Source A ∧ RankFloor.Target B ∧
      ∀ f : ℝ → ℝ, 1/10 ≤ f (3/5) →
        (∀ x : ℝ, 55/100 ≤ x → x ≤ 61/100 → f x ≤ RankFloor.limit A x) →
        (∀ x : ℝ, 55/100 ≤ x → x ≤ 61/100 → f x ≤ 108/1000+3*max 0 (x-3/5)) ∧
        (RankFloor.cost B 2 4 : ℝ)/10000000 - 113/500 < f (3/5) := by
  refine ⟨RankFloor.one,RankFloor.two,RankFloor.ok1,RankFloor.ok2,?_⟩
  intro f fp h
  refine ⟨fun x l u => (h x l u).trans (RankFloor.transfer RankFloor.ok1 x u),?_⟩
  have v : (RankFloor.cost RankFloor.two 2 4 : ℝ) ≤ 3255000 := by
    exact_mod_cast RankFloor.ok2.2.2.2.2.2
  linarith only [v,fp]
