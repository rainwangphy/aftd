import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# four_terminal_large_early_suffix_obstruction

Topic: graphs   Node: e7a9379b4751

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On an explicit seven-site tree with four tips, a nonzero invariant signed weighting supported on sites at distance one from the tips annihilates all two-time anchored suffix rows that start with at least three tips, including the anchor.
-/

open Finset SimpleGraph
namespace LargeEarlyTree

def delta : Fin 7 → Fin 7 → ℕ := ![
  ![0,1,2,2,1,2,1], ![1,0,1,1,2,3,2], ![2,1,0,2,3,4,3],
  ![2,1,2,0,3,4,3], ![1,2,3,3,0,1,2], ![2,3,4,4,1,0,3],
  ![1,2,3,3,2,3,0]]

def graph : SimpleGraph (Fin 7) where
  Adj x y := delta x y=1
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y => inferInstanceAs (Decidable (delta x y=1))

def tips : Fin 4 ↪ Fin 7 := ⟨![2,3,5,6],by decide⟩
def weight (x : Fin 7) : ℚ := if x=0 then -2 else if x=1 then 1 else 0

private theorem make_walk (x y : Fin 7) : ∃ p : graph.Walk x y,p.length=delta x y := by
  by_cases e : x=y
  · subst y
    have eqn : ∀ i : Fin 7, delta i i=0 := by decide
    exact ⟨.nil,(eqn x).symm⟩
  · have step : ∀ a b : Fin 7,a≠b → ∃ c,graph.Adj a c ∧ delta c b+1=delta a b := by decide
    obtain ⟨z,hz,eqn⟩ := step x y e
    obtain ⟨p,hp⟩ := make_walk z y
    exact ⟨p.cons hz,by rw [Walk.length_cons,hp,eqn]⟩
termination_by delta x y
decreasing_by omega

theorem dist_table (x y : Fin 7) : graph.dist x y=delta x y := by
  have low {v w : Fin 7} (p : graph.Walk v w) : delta v w≤p.length := by
    induction p with
    | nil => exact le_of_eq ((by decide : ∀ a : Fin 7,delta a a=0) _)
    | cons h p ih =>
      have tr : ∀ a b c : Fin 7,graph.Adj a b → delta a c≤delta b c+1 := by decide
      exact (tr _ _ _ h).trans (Nat.add_le_add_right ih 1)
  obtain ⟨p,hp⟩ := make_walk x y
  obtain ⟨w,hw⟩ := (show graph.Reachable x y from ⟨p⟩).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ graph.dist_le p) (hw ▸ low w)

theorem tree : graph.IsTree := by
  apply (SimpleGraph.isTree_iff_connected_and_card).mpr
  constructor
  · exact ⟨fun x y => ⟨(make_walk x y).choose⟩⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    decide

private theorem invariance (e : graph ≃g graph) (x : Fin 7) : weight (e x)=weight x := by
  have deg := e.degree_eq
  have four : e 4=4 := (by decide : ∀ j : Fin 7,graph.degree j=graph.degree 4 → j=4) _ (deg _)
  have zero : e 0=0 := by
    apply (by decide : ∀ j : Fin 7,graph.Adj j 4 → graph.degree j=graph.degree 0 → j=0) _ _ (deg _)
    rw [←four]
    exact e.map_rel_iff.mpr (by decide : graph.Adj 0 4)
  have one : e 1=1 := by
    apply (by decide : ∀ j : Fin 7,j≠0 → graph.degree j=graph.degree 1 → j=1) _ _ (deg _)
    rw [←zero,e.injective.ne_iff]
    decide
  unfold weight
  have m0 : e x=0 ↔ x=0 := by nth_rw 1 [←zero]; exact e.injective.eq_iff
  have m1 : e x=1 ↔ x=1 := by nth_rw 1 [←one]; exact e.injective.eq_iff
  simp only [m0,m1]

def hull (x : Fin 7) (i : Fin 4) (S : Finset (Fin 4)) : ℕ :=
  (univ.filter fun z => delta (tips i) z+delta z x=delta (tips i) x ∨
    ∃ j ∈ S,delta (tips i) z+delta z (tips j)=delta (tips i) (tips j)).card

def key (x : Fin 7) (i : Fin 4) (S T : Finset (Fin 4)) : ℕ × ℕ × ℕ × ℕ :=
  (S.card,T.card,hull x i S,hull x i T)

def events (x : Fin 7) : Multiset (ℕ × ℕ × ℕ × ℕ) :=
  ∑ i : Fin 4, if delta x (tips i)=1 then
    ∑ T ∈ (univ.erase i).powerset,∑ S ∈ T.powerset,
      if 2≤S.card then {key x i S T} else 0 else 0

private theorem event_count (x : Fin 7) (k l u w : ℕ) (hk : 2≤k) :
    (events x).count (k,l,u,w)=TerminalCutDeck.count graph tips x 1 k l u w := by
  classical
  have he (i : Fin 4) (S : Finset (Fin 4)) :
      TerminalCutDeck.anchoredHull graph tips x i S=hull x i S := by
    simp only [TerminalCutDeck.anchoredHull,hull,dist_table]
  unfold events TerminalCutDeck.count
  simp only [Multiset.count_sum',dist_table,he]
  apply sum_congr rfl
  intro i _
  split
  · simp only [Multiset.count_sum']
    apply sum_congr rfl
    intro T _
    by_cases tv : T.card=l ∧ hull x i T=w
    · rw [if_pos tv,Finset.card_filter]
      apply sum_congr rfl
      intro S _
      by_cases h : 2≤S.card
      · simp only [if_pos h,Multiset.count_singleton,key,tv.1,tv.2,Prod.mk.injEq,true_and,and_true]; congr 1 <;> grind
      · have ne : S.card≠k := by omega
        simp [h,ne]
    · rw [if_neg tv]
      apply sum_eq_zero
      intro S _
      by_cases h : 2≤S.card
      · simp only [if_pos h,Multiset.count_singleton]
        apply if_neg
        intro h
        unfold key at h
        simp_all
      · simp [h]
  · simp

theorem vanishing (k l u w : ℕ) (hk : 2≤k) :
    ∑ x : Fin 7,weight x*(TerminalCutDeck.count graph tips x 1 k l u w : ℚ)=0 := by
  have he : events 1=events 0+events 0 := by decide
  have h := congrArg (Multiset.count (k,l,u,w)) he
  simp only [Multiset.count_add,event_count _ _ _ _ _ hk] at h
  have hsum : (∑ x : Fin 7,weight x*(TerminalCutDeck.count graph tips x 1 k l u w : ℚ)) =
      -2*(TerminalCutDeck.count graph tips 0 1 k l u w : ℚ)+(TerminalCutDeck.count graph tips 1 1 k l u w : ℚ) := by
    simp [Fin.sum_univ_succ,weight]
  rw [hsum,h,Nat.cast_add]
  ring

end LargeEarlyTree

open Finset SimpleGraph LargeEarlyTree in
theorem four_terminal_large_early_suffix_obstruction :
    graph.IsTree ∧ (∀ x,graph.degree x=1 ↔ ∃ i,tips i=x) ∧
    (∀ i j,i≠j → graph.dist (tips i) (tips j)≠1) ∧
    (∀ (e : graph ≃g graph) x,LargeEarlyTree.weight (e x)=LargeEarlyTree.weight x) ∧ LargeEarlyTree.weight 0≠0 ∧
    (∀ x,LargeEarlyTree.weight x≠0 → (∀ i,1≤graph.dist x (tips i)) ∧ ∃ i,graph.dist x (tips i)=1) ∧
    (∀ k l u w,2≤k → ∑ x : Fin 7,LargeEarlyTree.weight x*(TerminalCutDeck.count graph tips x 1 k l u w : ℚ)=0) := by
  refine ⟨tree,by decide,?_,invariance,by decide,?_,vanishing⟩
  · simp only [dist_table]; decide
  · simp only [dist_table]; decide
