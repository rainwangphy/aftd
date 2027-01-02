import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxOneActiveMustSplit
import AFTD.Kb.GameTheoryEconomics.EfxTwinCoverageOfOneActive
import AFTD.Kb.GameTheoryEconomics.EfxTwinVotesOfCompletion
import AFTD.Kb.GameTheoryEconomics.EfxSparePairReduction
import AFTD.Kb.GameTheoryEconomics.EfxTwinThreeReserves
import AFTD.Kb.GameTheoryEconomics.EfxThreeAgentsAdditiveExists
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation

/-!
# efx_one_active_witness_obstruction

Topic: fair_division   Node: e7092be43da5

Provenance: original. Related work: OP-7, IN-3918. Related work: arXiv:2612.45371 Theorem 9(i), a sufficient condition for completion. The additional one-active hypotheses in efx_twin_coverage_of_one_active do not force its witness. Experiment 101639 first table, checked independently in 101643 and 101649.

There exist three rows u (Rows 5) of additive values, a utility floor function F (I → ℝ) and two sets R and T (Bag 5) of goods, with all six of the following properties simultaneously. R has cardinality 3, T has cardinality 2, their union is all five goods, the one-active hypotheses EfxSpare.ActiveData u F R T 0 1 2 hold, there is an EFX completion at the floors (EfxSpare.Complete u F (R ∪ T)), and there is no witness at the floors (¬ EfxSpare.Witness u F (R ∪ T)). Here I is Fin 3, R and T are finite subsets of Fin 5, and for a = 0, b = 1, c = 2 the hypotheses ActiveData mean the following. Let R,T be disjoint sets of goods with T nonempty. Three helpers a,b,c have positive additive values with distinct subset sums in each row. The prescribed floors exceed the values of T to a and b and equal the value of T to c. No floor is attained by any subset of R for that row. Helpers a,b can divide R in mutual EFX strictly above their floors. In every such division by any two helpers the missing helper values an occupied deletion strictly above her floor. Whenever any two helpers receive disjoint parts of R in mutual EFX meeting their floors, for every unused good g of R at least one helper fails a deletion test against T with g added. Complete means all of R and T can be partitioned into three EFX bundles meeting each helper's own floor. A witness is a partial EFX allocation meeting all floors in which some helper weakly prefers her own bundle to another helper's bundle which itself meets the first helper's floor and covers all one-good deletions of the third bundle in her eyes. The no-witness requirement excludes all orders of the three helpers, also when all goods are assigned.
-/

set_option maxHeartbeats 1200000
namespace EfxSmallActive
open EfxSpare EfxTwin EfxThreeFree Finset

def n : I → Fin 5 → ℕ :=
  ![![385,66,132,136,80],![257,514,708,328,80],![257,450,260,328,80]]
def f : I → ℕ := ![352,672,408]
noncomputable def u : Rows 5 := fun i g => n i g
noncomputable def F : I → ℝ := fun i => f i
def R : Bag 5 := {0,1,2}
def T : Bag 5 := {3,4}
def whole : Bag 5 := {0,1,2,3,4}
def val (i : I) (P : Bag 5) := ∑ g ∈ P, n i g

lemma num (i : I) (P : Bag 5) : EfxTwin.V (u i) P = (val i P : ℝ) := by
  simp [EfxTwin.V,additive_valuation,u,val]

lemma positive : ∀ i, Pos (u i) := by
  have p : ∀ i g, 0 < n i g := by decide
  intro i g
  exact Nat.cast_pos.mpr (p _ _)

lemma inside (X : Bag 5) : X ⊆ whole := by
  intro g _
  fin_cases g <;> decide

lemma generic : ∀ i, Function.Injective (EfxTwin.V (u i)) := by
  have inj : ∀ i, ∀ X ∈ whole.powerset, ∀ Y ∈ whole.powerset,
      val i X = val i Y → X = Y := by decide +kernel
  intro i X Y e
  rw [num,num] at e
  exact inj i X (mem_powerset.mpr (inside _)) Y (mem_powerset.mpr (inside _)) (Nat.cast_injective e)

lemma noTie (i : I) (X : Bag 5) (s : X ⊆ R) : EfxTwin.V (u i) X ≠ F i := by
  have p : ∀ j, ∀ Y ∈ R.powerset, val j Y ≠ f j := by decide +kernel
  rw [num,F]
  exact fun e => p i X (mem_powerset.mpr s) (Nat.cast_injective e)

def priceTest (i j k : I) :=
  ∀ Y ∈ whole.powerset, f i ≤ val i Y → f j ≤ val j Y →
    ∀ X ∈ (whole \ Y).powerset, val i Y ≤ val i X → val k ((whole \ Y) \ X) < f k

instance (i j k : I) : Decidable (priceTest i j k) := by unfold priceTest; infer_instance

lemma checkOrders (i j k : I) (d : Apart i j k) : priceTest i j k := by
  have p : ∀ a b c : I, a ≠ b → a ≠ c → b ≠ c → priceTest a b c := by decide +kernel
  exact p i j k d.1 d.2.1 d.2.2

lemma noWitness : ¬ Witness u F (R ∪ T) := by
  rintro ⟨i,j,k,X,Y,Z,d,xy,xz,yz,_,e,⟨fi,_⟩,⟨fj,_⟩,_,⟨fk,_⟩,_⟩
  have s : X ⊆ whole \ Y := subset_sdiff.mpr ⟨inside X,xy⟩
  have s' : Z ⊆ (whole \ Y) \ X :=
    subset_sdiff.mpr ⟨subset_sdiff.mpr ⟨inside Z,yz.symm⟩,xz.symm⟩
  have up := fk.trans ((sm (positive k)).monotone s')
  rw [num,num] at e
  rw [F,num] at fi fj up
  exact (checkOrders i j k d Y (mem_powerset.mpr (inside _)) (Nat.cast_le.mp fi)
    (Nat.cast_le.mp fj) X (mem_powerset.mpr s) (Nat.cast_le.mp e)).not_ge (Nat.cast_le.mp up)

lemma yes : Complete u F (R ∪ T) := by
  refine ⟨0,1,2,{0,4},{2,3},{1},?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Apart; decide
  · decide
  · decide
  · decide
  · decide
  all_goals
    simp [Take, Pass, F, f, EfxTwin.V, u, n, additive_valuation, Finset.sum_insert,
      Finset.erase_insert_of_ne] <;> norm_num
end EfxSmallActive

set_option maxHeartbeats 900000
namespace EfxSmallActive
open EfxSpare EfxTwin EfxThreeFree Finset

-- The definitions of n, f, u, F, R, T go before these lemmas.
private lemma pairValue (i : I) (X : Bag 5) :
    EfxTwin.V (u i) X = ((∑ g ∈ X, n i g : ℕ) : ℝ) := by
  simp [EfxTwin.V, additive_valuation, u]

lemma starter : ∃ P Q, Support u R F 0 1 P Q := by
  refine ⟨{0,1},{2},⟨by decide,by decide⟩,?_,?_,?_,?_⟩
  · rw [pairValue,F,Nat.cast_lt]
    decide
  · rw [pairValue,F,Nat.cast_lt]
    decide
  · simp only [Pass,pairValue,Nat.cast_le]
    decide
  · simp only [Pass,pairValue,Nat.cast_le]
    decide

-- The good reserved by the missing row cannot be a singleton in either occupied slot.
private lemma forcedDeletion {k i : I} {x : Fin 5} {P : Bag 5}
    (hi : F i < EfxTwin.V (u i) P) (hx : x ∈ P)
    (big : f k < n k x) (small : n i x < f i) :
    F k < price (u k) ∅ P := by
  have proper : ({x} : Bag 5) ⊂ P := by
    refine ⟨singleton_subset_iff.mpr hx,fun h => ?_⟩
    rw [Subset.antisymm h (singleton_subset_iff.mpr hx),pairValue,F,
      Nat.cast_lt,sum_singleton] at hi
    exact small.not_ge hi.le
  obtain ⟨y,hy,ny⟩ := exists_of_ssubset proper
  have sub : ({x} : Bag 5) ⊆ P.erase y := subset_erase.mpr ⟨proper.1,ny⟩
  refine lt_of_lt_of_le ?_ (erasePrice hy)
  rw [pairValue,F,Nat.cast_lt]
  apply big.trans_le
  simpa only [sum_singleton] using sum_le_sum_of_subset (f := n k) sub

lemma blocked : ∀ i j k P Q, Apart i j k → Support u R F i j P Q →
    F k < score (u k) P Q := by
  have key : ∀ k : I, ∃ x ∈ R, f k < n k x ∧ ∀ i : I, i ≠ k → n i x < f i := by
    decide
  intro i j k P Q d s
  obtain ⟨x,hx,big,small⟩ := key k
  rw [← s.1.2] at hx
  unfold score
  rcases mem_union.mp hx with l|r
  · exact (forcedDeletion s.2.1 l big (small i d.2.1)).trans_le (le_max_left _ _)
  exact (forcedDeletion s.2.2.1 r big (small j d.2.2)).trans_le (le_max_right _ _)

private lemma paidNonempty {i : I} {X : Bag 5} (h : F i ≤ EfxTwin.V (u i) X) :
    0 < X.card := by
  have pos : ∀ j : I, 0 < f j := by decide
  apply card_pos.mpr
  by_contra e
  rw [not_nonempty_iff_eq_empty.mp e,pairValue,F,Nat.cast_le,sum_empty] at h
  exact (pos i).not_ge h

lemma omitted : Omit u F R T := by
  have check : ∀ i j : I, i ≠ j → ∀ x : Fin 5, f i ≤ n i x →
      ∀ y : Fin 5, f j ≤ n j y → ∀ g ∈ R, g ≠ x → g ≠ y →
      (∑ t ∈ (insert g T).erase 4, n i t) ≤ n i x →
      (∑ t ∈ (insert g T).erase 4, n j t) ≤ n j y → False := by
    decide
  intro i j X Y g ne d s gg a b p q
  obtain ⟨gr,gout⟩ := mem_sdiff.mp gg
  have lt := card_lt_card (show X ∪ Y ⊂ R from ⟨s,fun h => gout (h gr)⟩)
  rw [card_union_of_disjoint d,show R.card = 3 by decide] at lt
  have hx := paidNonempty a.1
  have hy := paidNonempty b.1
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show X.card = 1 by omega)
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show Y.card = 1 by omega)
  have four : (4 : Fin 5) ∈ insert g T := mem_insert.mpr (.inr (by decide))
  have ax := a.1
  have by' := b.1
  have px := p 4 four
  have qy := q 4 four
  simp only [F,pairValue,Nat.cast_le,sum_singleton] at ax by' px qy
  simp only [mem_union,mem_singleton,not_or] at gout
  exact check i j ne x ax y by' g gr gout.1 gout.2 px qy

end EfxSmallActive
open EfxSpare EfxTwin EfxThreeFree EfxSmallActive Finset

theorem efx_one_active_witness_obstruction :
    ∃ (u : Rows 5) (F : I → ℝ) (R T : Bag 5),
      R.card = 3 ∧ T.card = 2 ∧ R ∪ T = univ ∧
      ActiveData u F R T 0 1 2 ∧ Complete u F (R ∪ T) ∧ ¬ Witness u F (R ∪ T) := by
  refine ⟨EfxSmallActive.u,EfxSmallActive.F,EfxSmallActive.R,EfxSmallActive.T,by decide,by decide,by decide,?_,EfxSmallActive.yes,EfxSmallActive.noWitness⟩
  refine ⟨⟨by decide,by decide,by decide⟩,EfxSmallActive.positive,EfxSmallActive.generic,⟨3,by decide⟩,by decide,
    ?_,?_,?_,EfxSmallActive.noTie,EfxSmallActive.starter,EfxSmallActive.blocked,EfxSmallActive.omitted⟩
  · rw [EfxSmallActive.num,EfxSmallActive.F,Nat.cast_lt]; decide
  · rw [EfxSmallActive.num,EfxSmallActive.F,Nat.cast_lt]; decide
  rw [EfxSmallActive.num,EfxSmallActive.F]; exact congrArg Nat.cast (by decide : EfxSmallActive.val 2 EfxSmallActive.T = EfxSmallActive.f 2)
