import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankForcedCone

/-!
# condorcet_rank_strict_refinement

Topic: social_choice   Node: f939984c371e

Provenance: helper lemma. OP-4157, IN-2610. New estimates for the local rule approach to the election problem at https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/forced_ranks.md and nested_anchors.md.

Under the independent finite marking assumptions of the reachable set estimate at each of n thresholds, refine all integer ranks simultaneously to strict scores. Credit a strict win over the children or a weak win with the root eligible at the next rank below n. At each vertex the fraction of credited assignments lost when demanding a strict win is at most n times r to the power h. The secondary score is between zero and h. No independence of the children is assumed.
-/

open Finset RankForcing
set_option maxHeartbeats 2000000
namespace RankForcing
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

lemma cone_increase (C : X → Finset X) (K : X → Prop)
    (height : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, height y < height x)
    (x y : X) (hx : K x) (hy : y ∈ C x) :
    (cone C K y).card < (cone C K x).card := by
  have path : paths C K x y := Relation.ReflTransGen.single ⟨hx,hy⟩
  have decrease (z : X) (p : paths C K y z) : height z ≤ height y := by
    induction p with
    | refl => exact le_rfl
    | tail _ h ih => exact (dag _ _ h.2).le.trans ih
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨p,b⟩ := (cone_mem _ _ _ _).mp hz
    exact (cone_mem _ _ _ _).mpr ⟨Relation.ReflTransGen.trans path p,b⟩
  intro inc
  have he := inc ((cone_mem C K x x).mpr ⟨Relation.ReflTransGen.refl,hx⟩)
  exact (dag x y hy).not_ge (decrease x ((cone_mem _ _ _ _).mp he).1)

noncomputable def refineScore (C : X → Finset X) (A : ℕ → X → Finset Y)
    (S : (X → Y) → X → ℕ) (h : ℕ) (u : X → Y) (x : X) :=
  let j := S u x+1
  S u x*(h+1) + min h (cone C (safe j C (A j) S u) x).card

def credit (C : X → Finset X) (A : ℕ → X → Finset Y)
    (S : (X → Y) → X → ℕ) (n : ℕ) (u : X → Y) (x : X) :=
  (∀ y ∈ C x, S u y < S u x) ∨
      (S u x+1<n ∧ safe (S u x+1) C (A (S u x+1)) S u x ∧
        ∀ y ∈ C x, S u y ≤ S u x)

lemma improve (C : X → Finset X) (A : ℕ → X → Finset Y)
    (S : (X → Y) → X → ℕ) (n h : ℕ) (u : X → Y)
    (height : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, height y < height x)
    (x : X) (pay : credit C A S n u x)
    (ok : ∀ j<n, S u x < j → (cone C (safe j C (A j) S u) x).card < h) :
    ∀ y ∈ C x, refineScore C A S h u y < refineScore C A S h u x := by
  intro y hy
  by_cases lt : S u y < S u x
  · have e := Nat.mul_le_mul_right (h+1) (show S u y+1 ≤ S u x from lt)
    rw [Nat.add_mul,one_mul] at e
    unfold refineScore
    dsimp only
    omega
  obtain old|⟨live,k,b⟩ := pay
  · exact (lt (old _ hy)).elim
  have eq := le_antisymm (b y hy) (le_of_not_gt lt)
  have grow := cone_increase C _ height dag x y k hy
  have cap := ok _ live (Nat.lt_succ_self _)
  simp only [refineScore,eq]
  omega

end RankForcing

open scoped Classical

theorem condorcet_rank_strict_refinement
    {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (n h : ℕ) (C : X → Finset X) (A B : ℕ → X → Finset Y)
    (S : (X → Y) → X → ℕ) (g : X → Y → ℕ → ℕ)
    (height : X → ℕ) (dag : ∀ x, ∀ y ∈ C x, height y < height x)
    (gate : ∀ u x, S u x = g x (u x) ((C x).sup (S u)))
    (upper : ∀ j<n, ∀ x z m, max j (g x z m) = max j (g x z (max j m)))
    (pass : ∀ j<n, ∀ x, ∀ z ∈ A j x, g x z j = j)
    (force : ∀ j<n, ∀ x, ∀ z ∈ A j x, z ∉ B j x → ∀ m ≤ j, g x z m = j)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (live : ∀ j<n, ∀ x, (A j x).Nonempty)
    (small : ∀ j<n, ∀ x, ((B j x).card : ℝ) ≤ r*(A j x).card)
    (root : X) :
    let score := RankForcing.refineScore C A S h
    ((Finset.univ.filter fun u : X → Y => RankForcing.credit C A S n u root).card : ℝ)
      ≤ ((Finset.univ.filter fun u : X → Y =>
          ∀ y ∈ C root, score u y < score u root).card : ℝ) +
              n * (r^h * Fintype.card (X → Y)) := by
  classical
  intro score
  let good := univ.filter fun u : X → Y => ∀ y ∈ C root, score u y < score u root
  let paid := univ.filter fun u : X → Y => credit C A S n u root
  let bad (j : ℕ) := univ.filter fun u : X → Y =>
      S u root < j ∧ h ≤ (cone C (safe j C (A j) S u) root).card
  have sub : paid ⊆ good ∪ (range n).biUnion bad := by
    intro u hu
    by_cases bu : u ∈ (range n).biUnion bad
    · exact mem_union.mpr (Or.inr bu)
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _,?_⟩))
    refine improve C A S n h u height dag root (mem_filter.mp hu).2 ?_
    intro j hj lo
    exact lt_of_not_ge (fun big => bu (mem_biUnion.mpr ⟨j,mem_range.mpr hj,
      mem_filter.mpr ⟨mem_univ _,lo,big⟩⟩))
  have p : paid.card ≤ good.card + (∑ j ∈ range n, (bad j).card) :=
    (card_le_card sub).trans (card_union_le _ _ |>.trans (Nat.add_le_add_left card_biUnion_le _))
  have z : (paid.card:ℝ) ≤ (good.card:ℝ) + ∑ j ∈ range n, ((bad j).card:ℝ) := by
    exact_mod_cast p
  apply z.trans
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _j ∈ range n, r^h * Fintype.card (X → Y) := by
      apply sum_le_sum
      intro j hj
      have lt := mem_range.mp hj
      exact condorcet_rank_forced_cone j h C (A j) (B j) S g height dag gate (upper j lt)
        (pass j lt) (force j lt) r hr hr' (live j lt) (small j lt) root
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]
