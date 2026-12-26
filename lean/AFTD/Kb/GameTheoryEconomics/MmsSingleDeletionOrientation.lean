import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_single_deletion_orientation

Topic: fair_division   Node: dd118ee640eb

Provenance: helper lemma. OP-4106, IN-2739. Alternating picks as in arXiv:2506.21493 Theorem 13 and Corollary 14, adapted to contact grants. See state/campaigns/subadditive_half_mms/picking.md.

Given a finite agent type with decidable equality, each agent i has a finite set C i of goods with decidable equality and a monotone predicate W i on finite sets. Each good occurs in at most two of the sets C i. Each agent wins on at least one side of every partition of C i into two sets. For all agents outside a given set D of at most one agent, it also wins on at least one side of every partition into two sets after deleting any one good from C i. Then all agents have pairwise disjoint winning subsets of their respective sets.
-/

set_option maxHeartbeats 1400000
namespace MmsPicking
open Finset
variable {α ι : Type} [DecidableEq α]
variable {U : Finset α} {F G : Finset α → Prop} {g : α}

def play (U : Finset α) (F : Finset α → Prop) (turn : Bool) : Prop :=
  if U.Nonempty then
    if turn then ∃ x : ↥U, play (U.erase x.val) (fun S => F (insert x.val S)) false
    else ∀ x : ↥U, play (U.erase x.val) F true
  else F ∅
termination_by U.card
decreasing_by all_goals exact card_erase_lt_of_mem (Subtype.property _)

lemma first (h : U.Nonempty) : play U F true ↔
    ∃ x ∈ U, play (U.erase x) (fun S => F (insert x S)) false := by
  rw [play]
  simp [h]

lemma second (h : U.Nonempty) : play U F false ↔
    ∀ x ∈ U, play (U.erase x) F true := by
  rw [play]
  simp [h]

lemma finish (h : ¬U.Nonempty) (b : Bool) : play U F b ↔ F ∅ := by
  rw [play,if_neg h]

lemma tempo (U : Finset α) (F : Finset α → Prop) (m : Monotone F) (w : play U F false) :
    play U F true ∧ ∀ g ∈ U, play (U.erase g) (fun S => F (insert g S)) false := by
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    by_cases n : U.Nonempty
    · have gift (g : α) (a : g ∈ U) : play (U.erase g) (fun S => F (insert g S)) false := by
        by_cases t : (U.erase g).Nonempty
        · apply (second t).mpr
          intro x b
          obtain ⟨ne,hx⟩ := mem_erase.mp b
          have r := (second n).mp w x hx
          have hg : g ∈ U.erase x := mem_erase.mpr ⟨ne.symm,a⟩
          obtain ⟨y,hy,l⟩ := (first ⟨g,hg⟩).mp r
          have sm : (U.erase x).erase y ⊂ U :=
            ssubset_trans (erase_ssubset hy) (erase_ssubset hx)
          have mm : Monotone (fun S : Finset α => F (insert y S)) :=
            fun _ _ v => m (insert_subset_insert _ v)
          rw [erase_right_comm]
          by_cases eq : g = y
          · subst y
            exact (ih _ sm _ mm l).1
          have p := (ih _ sm _ mm l).2 g (mem_erase.mpr ⟨eq,hg⟩)
          have hy' : y ∈ (U.erase x).erase g := mem_erase.mpr ⟨Ne.symm eq,hy⟩
          apply (first ⟨y,hy'⟩).mpr
          refine ⟨y,hy',?_⟩
          rw [erase_right_comm,show (fun S : Finset α => F (insert g (insert y S))) =
            (fun S => F (insert y (insert g S))) from funext fun S => by rw [insert_comm]]
          exact p
        exact (finish t false).mpr (m (empty_subset _) ((finish t true).mp ((second n).mp w g a)))
      obtain ⟨g,hg⟩ := n
      exact ⟨(first ⟨g,hg⟩).mpr ⟨g,hg,gift g hg⟩,gift⟩
    exact ⟨(finish n true).mpr ((finish n false).mp w),fun g a => (n ⟨g,a⟩).elim⟩

lemma cross (U : Finset α) (F G : Finset α → Prop)
    (cut : ∀ S ⊆ U, F S ∨ G (U \ S)) :
    (play U F true ∨ play U G false) ∧ (play U G true ∨ play U F false) := by
  induction U using Finset.strongInductionOn generalizing F G with
  | _ U ih =>
    by_cases h : U.Nonempty
    · constructor
      · by_cases p : play U F true
        · exact Or.inl p
        right
        apply (second h).mpr
        intro x m
        have v := ih _ (erase_ssubset m) (fun S => F (insert x S)) G (by
          intro S s
          have k := cut (insert x S) (insert_subset m (s.trans (erase_subset _ _)))
          have eq : U.erase x \ S = U \ insert x S := by
            ext z
            simp only [mem_sdiff,mem_erase,mem_insert]
            grind
          rw [eq]
          exact k)
        exact v.2.resolve_right fun w => p ((first h).mpr ⟨x,m,w⟩)
      by_cases p : play U G true
      · exact Or.inl p
      right
      apply (second h).mpr
      intro x m
      have v := ih _ (erase_ssubset m) F (fun S => G (insert x S)) (by
        intro S s
        have k := cut S (s.trans (erase_subset _ _))
        have xn : x ∉ S := fun l => (mem_erase.mp (s l)).1 rfl
        have eq : insert x (U.erase x \ S) = U \ S := by
          ext z
          simp only [mem_insert,mem_erase,mem_sdiff]
          grind
        simpa only [eq] using k)
      exact v.1.resolve_right fun w => p ((first h).mpr ⟨x,m,w⟩)
    have z := cut ∅ (empty_subset _)
    have r : F ∅ ∨ G ∅ := by simpa [not_nonempty_iff_eq_empty.mp h] using z
    simp only [finish h]
    exact ⟨r,r.symm⟩

lemma start (m : Monotone F) (cut : ∀ S ⊆ U, F S ∨ F (U \ S)) : play U F true :=
  (cross U F F cut).1.elim id (fun w => (tempo U F m w).1)

lemma splitPlay (U : Finset α) (F G : Finset α → Prop) (w : play U F true)
    (v : play U G false) : ∃ S T, S ⊆ U ∧ T ⊆ U ∧ F S ∧ G T ∧ Disjoint S T := by
  induction U using Finset.strongInductionOn generalizing F G with
  | _ U ih =>
    by_cases h : U.Nonempty
    · obtain ⟨x,m,r⟩ := (first h).mp w
      obtain ⟨S,T,s,t,p,q,d⟩ := ih _ (erase_ssubset m) G _ ((second h).mp v x m) r
      refine ⟨insert x T,S,insert_subset m (t.trans (erase_subset _ _)),
        s.trans (erase_subset _ _),q,p,disjoint_left.mpr ?_⟩
      intro z b a
      rcases mem_insert.mp b with e|l
      · exact (mem_erase.mp (s a)).1 e
      exact disjoint_left.mp d a l
    exact ⟨∅,∅,empty_subset _,empty_subset _,(finish h _).mp w,(finish h _).mp v,by simp⟩

lemma tip (m : Monotone F) (h : U.Nonempty) (w : play U F true) :
    ∃ g ∈ U, ∃ S T, S ⊆ U ∧ T ⊆ U ∧ F S ∧ F T ∧ S ∩ T ⊆ {g} := by
  obtain ⟨g,a,p⟩ := (first h).mp w
  obtain ⟨S,T,s,t,b,c,d⟩ := splitPlay _ _ _ (tempo _ _
    (fun _ _ v => m (insert_subset_insert _ v)) p).1 p
  refine ⟨g,a,insert g S,insert g T,insert_subset a (s.trans (erase_subset _ _)),
    insert_subset a (t.trans (erase_subset _ _)),b,c,?_⟩
  simp only [subset_iff,mem_inter,mem_insert,mem_singleton,disjoint_left] at d ⊢
  grind

variable [DecidableEq ι]

def sparse (C : ι → Finset α) :=
  ∀ g i j k, g ∈ C i → g ∈ C j → g ∈ C k → i ≠ j → i ≠ k → j = k

def ready (C : ι → Finset α) (W : ι → Finset α → Prop) :=
  ∀ x, ¬ play (C x) (W x) false → play (C x) (W x) true ∧
    ∀ y, y ≠ x → play (C y) (W y) false

lemma select (C : ι → Finset α) (W : ι → Finset α → Prop)
    (m : ∀ i, Monotone (W i)) (r : ready C W) (n : ∃ i, (C i).Nonempty) :
    ∃ i, (C i).Nonempty ∧ play (C i) (W i) true ∧ ∀ j, j ≠ i → play (C j) (W j) false := by
  by_cases h : ∀ i, play (C i) (W i) false
  · obtain ⟨i,p⟩ := n
    exact ⟨i,p,(tempo _ _ (m i) (h i)).1,fun j _ => h j⟩
  obtain ⟨i,b⟩ := not_forall.mp h
  exact ⟨i,Classical.byContradiction fun z => b ((finish z _).mpr ((finish z _).mp (r i b).1)),r i b⟩

lemma allocate (s : Finset α) (C : ι → Finset α) (W : ι → Finset α → Prop)
    (bound : ∀ i, C i ⊆ s) (m : ∀ i, Monotone (W i)) (p : sparse C) (r : ready C W) :
    ∃ A : ι → Finset α, (∀ i, A i ⊆ C i ∧ W i (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  induction s using Finset.strongInductionOn generalizing C W with
  | _ s ih =>
    by_cases n : ∃ i, (C i).Nonempty
    · obtain ⟨i,h,w,v⟩ := select C W m r n
      obtain ⟨g,a,t⟩ := (first h).mp w
      let D (j : ι) := (C j).erase g
      let F (j : ι) := if j = i then (fun S => W i (insert g S)) else W j
      have b (j) : D j ⊆ s.erase g := erase_subset_erase _ (bound j)
      have mm (j) : Monotone (F j) := by
        unfold F
        split
        · exact fun _ _ u => m i (insert_subset_insert _ u)
        exact m j
      have pp : sparse D := fun z u l k e f q => p z u l k ((mem_erase.mp e).2)
        ((mem_erase.mp f).2) ((mem_erase.mp q).2)
      have hit (j) (k : ¬ play (D j) (F j) false) : j ≠ i ∧ g ∈ C j := by
        by_cases eq : j = i
        · subst j
          exact (k (by simpa only [D,F,if_pos rfl] using t)).elim
        refine ⟨eq,?_⟩
        by_contra no
        exact k (by simpa only [D,F,if_neg eq,erase_eq_of_notMem no] using v j eq)
      have rr : ready D F := by
        intro j k
        obtain ⟨ne,z⟩ := hit j k
        constructor
        · simpa only [D,F,if_neg ne] using (second ⟨g,z⟩).mp (v j ne) g z
        intro l o
        by_contra y
        obtain ⟨q,f⟩ := hit l y
        exact o (p g i l j a f z q.symm ne.symm)
      obtain ⟨A,ok,dis⟩ := ih _ (erase_ssubset (bound i a)) D F b mm pp rr
      let R (j : ι) := if j = i then insert g (A j) else A j
      refine ⟨R,?_,?_⟩
      · intro j
        have sub := (ok j).1.trans (erase_subset _ _)
        by_cases eq : j = i
        · subst j
          exact ⟨by simpa only [R,if_pos rfl] using insert_subset a sub,
            by simpa only [F,R,if_pos rfl] using (ok i).2⟩
        exact ⟨by simpa only [R,if_neg eq] using sub,by simpa only [F,R,if_neg eq] using (ok j).2⟩
      have out (j) : g ∉ A j := fun l => (mem_erase.mp ((ok j).1 l)).1 rfl
      intro j k ne
      have q : Disjoint (A j) (A k) := dis ne
      have u := out j
      have l := out k
      change Disjoint (R j) (R k)
      by_cases e : j = i
      · have f : k ≠ i := fun f => ne (e.trans f.symm)
        simp only [R,if_pos e,if_neg f]
        exact disjoint_insert_left.mpr ⟨l,q⟩
      simp only [R,if_neg e]
      split
      · exact disjoint_insert_right.mpr ⟨u,q⟩
      · exact q
    refine ⟨fun _ => ∅,fun i => ⟨empty_subset _,?_⟩,fun _ _ _ => by simp⟩
    have z : ¬(C i).Nonempty := fun y => n ⟨i,y⟩
    by_cases a : play (C i) (W i) false
    · exact (finish z _).mp a
    exact (finish z _).mp (r i a).1

end MmsPicking

theorem mms_single_deletion_orientation {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (C : ι → Finset α) (W : ι → Finset α → Prop) (D : Finset ι) :
    (∀ g i j k, g ∈ C i → g ∈ C j → g ∈ C k → i ≠ j → i ≠ k → j = k) →
    (∀ i, Monotone (W i)) → D.card ≤ 1 →
    (∀ i, ∀ S ⊆ C i, W i S ∨ W i (C i \ S)) →
    (∀ i ∉ D, ∀ g ∈ C i, ∀ S ⊆ (C i).erase g, W i S ∨ W i ((C i).erase g \ S)) →
    ∃ A : ι → Finset α, (∀ i, A i ⊆ C i ∧ W i (A i)) ∧ Pairwise fun i j => Disjoint (A i) (A j) := by
  intro p m d a b
  apply MmsPicking.allocate (Finset.univ.biUnion C) C W
    (fun i => Finset.subset_biUnion_of_mem C (Finset.mem_univ i)) m p
  have ok (i) (h : i ∉ D) : MmsPicking.play (C i) (W i) false := by
    by_cases n : (C i).Nonempty
    · exact (MmsPicking.second n).mpr fun g k => MmsPicking.start (m i) (b i h g k)
    exact (MmsPicking.finish n _).mpr ((MmsPicking.finish n _).mp (MmsPicking.start (m i) (a i)))
  intro i bad
  have mi : i ∈ D := Classical.byContradiction fun k => bad (ok i k)
  exact ⟨MmsPicking.start (m i) (a i),fun j ne => ok j fun mj =>
    ne (Finset.card_le_one.mp d _ mj _ mi)⟩
