import AFTD.Prelude
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.Support

/-!
# anchored_tree_maximal_early_hull_geometry

Topic: graphs   Node: bb86e23bf91f

Provenance: helper lemma. Maximal early hull bins for the nearest-terminal sufficient route to arXiv:2612.02091v1, Conjecture 4.4.

In a finite tree start with a path from t to x and a point p on it. Join a center c to p, and let S be additional sites at distance at most H from c. If the joining length is at most s, the unrooted hull has at most dist(t,x)+1+s+|S|H vertices. Equality holds precisely when the hull fills this union, all radial bounds are attained, the joining ray misses the initial path, and the added rays miss the base and each other after their starting vertices are erased.
-/

open SimpleGraph Finset

namespace EarlyHullRays

private theorem joined {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} {c : V} (hA : (G.induce (A : Set V)).Connected)
    (hB : (G.induce (B : Set V)).Connected) (ha : c ∈ A) (hb : c ∈ B) :
    (G.induce ((A ∪ B : Finset V) : Set V)).Connected := by
  apply G.induce_connected_of_patches c (mem_union_left _ ha)
  intro x hx
  rcases mem_union.mp hx with h|h
  · exact ⟨A,fun _ hv => mem_union_left _ hv,ha,h,hA _ _⟩
  · exact ⟨B,fun _ hv => mem_union_right _ hv,hb,h,hB _ _⟩

private theorem segment_connected {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (ht : G.IsTree) (r v : V) :
    (G.induce (coreMetricInterval G r v : Set V)).Connected := by
  classical
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath r v
  rw [core_interval_support G ht hp]
  have he : (↑p.support.toFinset : Set V) = {w | w ∈ p.support} := by ext w; simp
  rw [he]
  exact p.connected_induce_support

noncomputable def ray {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (r v : V) :
    Finset V := (coreMetricInterval G r v).erase r

private theorem start_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (r v : V) :
    r ∈ coreMetricInterval G r v := (core_interval_mem ..).mpr (by simp)

private theorem end_mem {V : Type*} [Fintype V] (G : SimpleGraph V) (r v : V) :
    v ∈ coreMetricInterval G r v := (core_interval_mem ..).mpr (by simp)

private theorem ray_size {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (ht : G.IsTree) (r v : V) : (ray G r v).card = G.dist r v := by
  rw [ray,card_erase_of_mem (start_mem ..),core_interval_card G ht]; omega

private theorem union_ray {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) (r v : V) (hr : r ∈ A) :
    A ∪ ray G r v = A ∪ coreMetricInterval G r v := by
  ext y
  simp only [mem_union,ray,mem_erase]
  by_cases h : y=r
  · subst y; simp [hr]
  · simp [h]

private theorem bush_connected {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) (c : V) (A S : Finset V) (ha : c ∈ A)
    (hA : (G.induce (A : Set V)).Connected) :
    (G.induce ((A ∪ S.biUnion (ray G c) : Finset V) : Set V)).Connected := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    convert hA using 2 <;> ext z <;> simp
  | @insert y S h ih =>
    have he : A ∪ (insert y S).biUnion (ray G c) = (A ∪ S.biUnion (ray G c)) ∪ ray G c y := by rw [biUnion_insert]; ac_rfl
    rw [he]
    rw [union_ray _ _ _ _ (mem_union_left _ ha)]
    exact joined ih (segment_connected ht _ _) (mem_union_left _ ha) (start_mem ..)

private theorem exact_disjoint {I V : Type*} [DecidableEq I] [DecidableEq V]
    (S : Finset I) (A : Finset V) (f : I → Finset V) :
    (A ∪ S.biUnion f).card = A.card + ∑ i ∈ S, (f i).card ↔
      (∀ i ∈ S, Disjoint A (f i)) ∧ (S : Set I).PairwiseDisjoint f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have he : A ∪ (insert i S).biUnion f = (A ∪ S.biUnion f) ∪ f i := by
      rw [biUnion_insert]; ac_rfl
    rw [he,sum_insert hi]
    have hb := card_union_le (s := A) (t := S.biUnion f)
    have hs := card_biUnion_le (s := S) (t := f)
    have h' := card_union_le (s := A ∪ S.biUnion f) (t := f i)
    constructor
    · intro h
      have hall := ih.mp (by omega)
      have hdis := card_union_eq_card_add_card.mp (show ((A ∪ S.biUnion f) ∪ f i).card = _ by omega)
      have hh := Finset.disjoint_union_left.mp hdis
      refine ⟨?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|hm
        · exact hh.1
        · exact hall.1 _ hm
      · rw [coe_insert,Set.pairwiseDisjoint_insert_of_notMem (by simpa using hi)]
        exact ⟨hall.2,fun j hj => ((disjoint_biUnion_left _ _ _).mp hh.2 _ hj).symm⟩
    · rintro ⟨ha,hp⟩
      have hpair := (Set.pairwiseDisjoint_insert_of_notMem (by simpa using hi)).mp
        (show (insert i (S : Set I)).PairwiseDisjoint f by simpa only [coe_insert] using hp)
      have hrec := ih.mpr ⟨fun j hj => ha j (mem_insert_of_mem hj),hpair.1⟩
      have hd : Disjoint (A ∪ S.biUnion f) (f i) :=
        Finset.disjoint_union_left.mpr ⟨ha _ (mem_insert_self ..),
          (disjoint_biUnion_left _ _ _).mpr fun j hj => (hpair.2 _ hj).symm⟩
      rw [card_union_of_disjoint hd,hrec]
      omega

end EarlyHullRays

open Finset SimpleGraph EarlyHullRays in
theorem anchored_tree_maximal_early_hull_geometry {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ht : G.IsTree) (t x p c : V) (S : Finset V)
    (hp : p ∈ coreMetricInterval G t x) (s H : ℕ)
    (hs : G.dist p c ≤ s) (hH : ∀ y ∈ S, G.dist c y ≤ H) :
    let K := coreMetricInterval G t x
    let B := K ∪ ray G p c
    let U := B ∪ S.biUnion (ray G c)
    let A := tree_metric_hull G (insert t (insert x S))
    A.card ≤ G.dist t x + 1 + s + S.card*H ∧
    (A.card = G.dist t x + 1 + s + S.card*H ↔
      A = U ∧ G.dist p c = s ∧ (∀ y ∈ S, G.dist c y = H) ∧
      Disjoint K (ray G p c) ∧ (∀ y ∈ S, Disjoint B (ray G c y)) ∧
      (S : Set V).PairwiseDisjoint (ray G c)) := by
  classical
  dsimp only
  let K := coreMetricInterval G t x
  let B := K ∪ ray G p c
  let U := B ∪ S.biUnion (ray G c)
  let A := tree_metric_hull G (insert t (insert x S))
  change A.card ≤ _ ∧ (A.card = _ ↔ A = U ∧ _)
  have hb : B = K ∪ coreMetricInterval G p c := union_ray G K p c hp
  have cb : c ∈ B := hb ▸ mem_union_right _ (end_mem ..)
  have connB : (G.induce (B : Set V)).Connected := by
    rw [hb]
    exact joined (segment_connected ht t x) (segment_connected ht p c) hp (start_mem ..)
  have sub : A ⊆ U := by
    apply tree_metric_hull_le_connected ht (bush_connected ht c B S cb connB)
    intro y hy
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_union_left _ (mem_union_left _ (start_mem ..))
    rcases mem_insert.mp hy with rfl|hy
    · exact mem_union_left _ (mem_union_left _ (end_mem ..))
    by_cases he : y = c
    · subst y; exact mem_union_left _ cb
    · exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_erase.mpr ⟨he,end_mem ..⟩⟩)
  have hK : K.card = G.dist t x + 1 := core_interval_card G ht _ _
  have b1 : B.card ≤ K.card + G.dist p c := by
    simpa [B,ray_size ht] using (card_union_le (s := K) (t := ray G p c))
  have b2 : U.card ≤ B.card + ∑ y ∈ S, G.dist c y := by
    have a := card_union_le (s := B) (t := S.biUnion (ray G c))
    have b := card_biUnion_le (s := S) (t := ray G c)
    simp only [ray_size ht] at b
    change (B ∪ S.biUnion (ray G c)).card ≤ _
    omega
  have b3 : ∑ y ∈ S,G.dist c y ≤ S.card*H := by simpa using sum_le_sum hH
  have b4 := card_le_card sub
  constructor
  · omega
  constructor
  · intro h
    have bEq : B.card = K.card + (ray G p c).card := by rw [ray_size ht]; omega
    have uEq : U.card = B.card + ∑ y ∈ S, (ray G c y).card := by simp only [ray_size ht]; omega
    have hray := (exact_disjoint S B (ray G c)).mp uEq
    have hsum : ∑ y ∈ S,G.dist c y = ∑ _y ∈ S,H := by simpa using (show ∑ y ∈ S,G.dist c y = S.card*H by omega)
    exact ⟨eq_of_subset_of_card_le sub (by omega),by omega,
      (sum_eq_sum_iff_of_le hH).mp hsum,card_union_eq_card_add_card.mp bEq,hray⟩
  · rintro ⟨hAU,hs',hd,hdK,hrays⟩
    rw [hAU]
    have uEq := (exact_disjoint S B (ray G c)).mpr hrays
    change U.card = B.card + ∑ y ∈ S, (ray G c y).card at uEq
    have bEq := card_union_of_disjoint hdK
    change B.card = K.card + (ray G p c).card at bEq
    simp only [ray_size ht] at uEq bEq
    rw [sum_congr rfl hd] at uEq
    simp only [sum_const, smul_eq_mul] at uEq
    omega
