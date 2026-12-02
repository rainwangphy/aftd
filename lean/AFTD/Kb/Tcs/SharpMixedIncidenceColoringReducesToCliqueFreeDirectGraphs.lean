import AFTD.Prelude

/-!
# sharp_mixed_incidence_coloring_reduces_to_clique_free_direct_graphs

Topic: graphs   Node: ea18bf7783f8

Provenance: helper lemma. Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

For a fixed finite center type, suppose all ordinary incidence systems with a clique-free direct graph (no four mutually adjacent centers) have a nonconstant coloring with at most two disagreements per row whenever three times the repeated incidence count plus seven times the direct edge count is less than fifteen times one less than the number of centers. Then the same implication holds for every direct graph.
-/

open Finset
open scoped Classical
noncomputable section
namespace CliquePeel2092
variable {H L : Type} [Fintype H] [DecidableEq H] [DecidableEq L]

def marks (i : Fin 4) : Finset (Fin 6) :=
  if i<2 then {0,1,2,3,4} else {0,1,2,3,5}

-- This computation uses only the sixteen colorings of the centers and the sixty-four leaf colorings.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem four_cap :
    ∀ A : Finset (Fin 4), ∀ T : Finset (Fin 6),
    (∀ i : Fin 4, ((marks i).filter (fun l => ¬(l ∈ T ↔ i ∈ A))).card ≤ 2) →
    ∀ i : Fin 4, ((Finset.univ : Finset (Fin 4)).filter (fun j => ¬(j ∈ A ↔ i ∈ A))).card ≤
      ((marks i).filter (fun l => ¬(l ∈ T ↔ i ∈ A))).card := by decide

def markAt (f : Fin 4 ↪ H) (i : H) : Finset (Fin 6) :=
  if h : ∃ j, f j=i then marks h.choose else ∅

@[simp] theorem mark_at (f : Fin 4 ↪ H) (i : Fin 4) : markAt f (f i)=marks i := by
  classical
  have h : ∃ j, f j=f i := ⟨i,rfl⟩
  simp only [markAt,dif_pos h,f.injective h.choose_spec]

def augmented (f : Fin 4 ↪ H) (N : H → Finset L) (i : H) := (N i).disjSum (markAt f i)

theorem mark_sum (f : Fin 4 ↪ H) : (∑ i : H,(markAt f i).card)=20 := by
  classical
  have h : (∑ i : Fin 4,(markAt f (f i)).card)=(∑ i : H,(markAt f i).card) := by
    apply Finset.sum_of_injOn f f.injective.injOn (fun _ _ => Finset.mem_univ _)
    · intro j _ miss
      have hn : ¬∃ a,f a=j := by
        rintro ⟨a,rfl⟩
        exact miss ⟨a,Finset.mem_univ _,rfl⟩
      simp [markAt,hn]
    · intro i _; rfl
  rw [← h]; simp only [mark_at]; decide

theorem mark_union (f : Fin 4 ↪ H) : Finset.univ.biUnion (markAt f)=Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro l
  have all : ∀ t : Fin 6, ∃ i : Fin 4, t∈marks i := by decide
  obtain ⟨i,hi⟩ := all l
  exact Finset.mem_biUnion.mpr ⟨f i,Finset.mem_univ _,by simpa⟩

theorem aug_count (f : Fin 4 ↪ H) (N : H → Finset L) :
    (∑ i : H,(augmented f N i).card)=(∑ i : H,(N i).card)+20 ∧
    (Finset.univ.biUnion (augmented f N)).card=(Finset.univ.biUnion N).card+6 := by
  classical
  constructor
  · simp only [augmented,Finset.card_disjSum,Finset.sum_add_distrib,mark_sum]
  · have eq : Finset.univ.biUnion (augmented f N) =
        (Finset.univ.biUnion N).disjSum (Finset.univ.biUnion (markAt f)) := by
      ext s; cases s <;> simp [augmented]
    rw [eq,Finset.card_disjSum,mark_union,Finset.card_univ,Fintype.card_fin]

def clique (f : Fin 4 ↪ H) := (⊤ : SimpleGraph (Fin 4)).map f
def rest (D : SimpleGraph H) (f : Fin 4 ↪ H) := D.deleteEdges ((clique f).edgeFinset : Set (Sym2 H))
def sparse (N : H → Finset L) (D : SimpleGraph H) : Prop :=
  3*(∑ i : H,(N i).card)+7*D.edgeFinset.card < 3*(Finset.univ.biUnion N).card+15*(Fintype.card H-1)
def bad {X : Type} (s : Finset X) (T : Set X) (R : Set H) (i : H) :=
  (s.filter (fun j => ¬(j ∈ T ↔ i ∈ R))).card
def cut (N : H → Finset L) (D : SimpleGraph H) : Prop :=
  ∃ (R : Set H) (B : Set L), R.Nonempty ∧ Rᶜ.Nonempty ∧
    ∀ i : H, bad (N i) B R i + bad (D.neighborFinset i) R R i ≤ 2

theorem remove_count (D : SimpleGraph H) (f : Fin 4 ↪ H) (sub : clique f ≤ D) :
    (rest D f).edgeFinset.card+6=D.edgeFinset.card := by
  classical
  have inc : (clique f).edgeFinset ⊆ D.edgeFinset := by
    intro e he; exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono sub (SimpleGraph.mem_edgeFinset.mp he))
  have cnt : (clique f).edgeFinset.card=6 := by
    have independent (T : SimpleGraph H) (x y : Fintype T.edgeSet) :
        (@SimpleGraph.edgeFinset H T x).card=(@SimpleGraph.edgeFinset H T y).card := by
      rw [Subsingleton.elim x y]
    have eq := SimpleGraph.card_edgeFinset_map f (⊤ : SimpleGraph (Fin 4))
    apply Eq.trans _ (eq.trans (show (⊤ : SimpleGraph (Fin 4)).edgeFinset.card=6 by decide))
    exact independent (clique f) _ _
  have eq : (rest D f).edgeFinset=D.edgeFinset \ (clique f).edgeFinset := by
    ext e
    simp only [Finset.mem_sdiff,SimpleGraph.mem_edgeFinset]
    change e∈(D.deleteEdges ((clique f).edgeFinset : Set (Sym2 H))).edgeSet ↔ _
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact and_congr_right (fun _ => not_congr SimpleGraph.mem_edgeFinset)
  rw [eq,← cnt,Finset.card_sdiff_add_card_eq_card inc]

theorem disj_bad (f : Fin 4 ↪ H) (N : H → Finset L) (R : Set H) (B : Set (L ⊕ Fin 6)) (i : H) :
    bad (augmented f N i) B R i =
      bad (N i) (Sum.inl ⁻¹' B) R i + bad (markAt f i) (Sum.inr ⁻¹' B) R i := by
  classical
  unfold bad
  rw [← Finset.card_disjSum]
  apply congrArg Finset.card
  ext s; cases s <;> simp [augmented]

theorem cap_clique (f : Fin 4 ↪ H) (R : Set H) (T : Set (Fin 6))
    (h : ∀ i, bad (markAt f i) T R i ≤ 2) :
    ∀ i, bad ((clique f).neighborFinset i) R R i ≤ bad (markAt f i) T R i := by
  classical
  intro i
  let A := Finset.univ.filter (fun j : Fin 4 => f j∈R)
  let B := Finset.univ.filter (fun l : Fin 6 => l∈T)
  have loc (j : Fin 4) := h (f j)
  have cc := four_cap A B (by intro j; simpa [A,B,bad] using loc j)
  by_cases inside : ∃ j,f j=i
  · obtain ⟨j,rfl⟩ := inside
    let O := (Finset.univ : Finset (Fin 4)).filter (fun k => ¬(f k∈R ↔ f j∈R))
    have subset : (((clique f).neighborFinset (f j)).filter (fun k => ¬(k∈R ↔ f j∈R))) ⊆ O.map f := by
      intro k hk; obtain ⟨near,opp⟩ := Finset.mem_filter.mp hk
      obtain ⟨x,y,_,_,rfl⟩ := (SimpleGraph.map_adj f _ _ _).mp (((clique f).mem_neighborFinset _ _).mp near)
      exact Finset.mem_map.mpr ⟨y,Finset.mem_filter.mpr ⟨Finset.mem_univ _,opp⟩,rfl⟩
    have bound := Finset.card_le_card subset
    rw [Finset.card_map] at bound
    exact bound.trans (by simpa [O,A,B,bad] using cc j)
  · have zero : (clique f).neighborFinset i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨x,y,_,hx,_⟩ := (SimpleGraph.map_adj f _ _ _).mp (((clique f).mem_neighborFinset _ _).mp hk)
      exact inside ⟨x,hx⟩
    simp [zero,bad]

theorem lift_cut (D : SimpleGraph H) (f : Fin 4 ↪ H) (N : H → Finset L)
    (hc : cut (augmented f N) (rest D f)) : cut N D := by
  classical
  obtain ⟨R,B,red,blue,cap⟩ := hc
  have loc (i : H) := cap i
  simp only [disj_bad] at loc
  have marksBound := cap_clique f R (Sum.inr ⁻¹' B) (by intro i; have q := loc i; omega)
  refine ⟨R,Sum.inl ⁻¹' B,red,blue,?_⟩
  intro i
  have cover : ((D.neighborFinset i).filter (fun k => ¬(k∈R ↔ i∈R))) ⊆
      (((rest D f).neighborFinset i).filter (fun k => ¬(k∈R ↔ i∈R))) ∪
      (((clique f).neighborFinset i).filter (fun k => ¬(k∈R ↔ i∈R))) := by
    intro k hk; obtain ⟨near,opp⟩ := Finset.mem_filter.mp hk
    have adj := (D.mem_neighborFinset _ _).mp near
    by_cases edge : (clique f).Adj i k
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨((clique f).mem_neighborFinset _ _).mpr edge,opp⟩)
    · apply Finset.mem_union_left; apply Finset.mem_filter.mpr
      refine ⟨((rest D f).mem_neighborFinset _ _).mpr (SimpleGraph.deleteEdges_adj.mpr ⟨adj,?_⟩),opp⟩
      simpa using edge
  have count := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  change bad (D.neighborFinset i) R R i ≤ bad ((rest D f).neighborFinset i) R R i + bad ((clique f).neighborFinset i) R R i at count
  have q := loc i; have p := marksBound i; omega

theorem peel (D : SimpleGraph H) (f : Fin 4 ↪ H) (N : H → Finset L) (sub : clique f ≤ D) :
    (sparse N D ↔ sparse (augmented f N) (rest D f)) ∧
    (rest D f).edgeFinset.card+6=D.edgeFinset.card ∧ (cut (augmented f N) (rest D f) → cut N D) := by
  classical
  have cnt := remove_count D f sub
  refine ⟨?_,cnt,lift_cut D f N⟩
  obtain ⟨x,y⟩ := aug_count f N
  unfold sparse; omega

end CliquePeel2092
end

open scoped Classical in
open CliquePeel2092 in
theorem sharp_mixed_incidence_coloring_reduces_to_clique_free_direct_graphs {H L : Type} [Fintype H] [DecidableEq H] [DecidableEq L]
    (base : ∀ {L' : Type} [DecidableEq L'], ∀ (N : H → Finset L') (D : SimpleGraph H),
      (¬∃ f : Fin 4 ↪ H, clique f ≤ D) → sparse N D → cut N D)
    (N : H → Finset L) (D : SimpleGraph H) (under : sparse N D) : cut N D := by
  classical
  suffices go : ∀ k, ∀ (D' : SimpleGraph H), D'.edgeFinset.card=k →
      ∀ {L' : Type} [DecidableEq L'], ∀ N' : H → Finset L', sparse N' D' → cut N' D' from
    go _ D rfl N under
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D' count L' _ N' lt
    by_cases exists' : ∃ f : Fin 4 ↪ H, clique f≤D'
    · obtain ⟨f,sub⟩ := exists'
      obtain ⟨budget,size,lift⟩ := peel D' f N' sub
      exact lift (ih _ (by omega) (rest D' f) rfl (augmented f N') (budget.mp lt))
    · exact base N' D' exists' lt
