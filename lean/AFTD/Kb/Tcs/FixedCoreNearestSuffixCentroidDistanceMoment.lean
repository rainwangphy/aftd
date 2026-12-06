import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel

/-!
# fixed_core_nearest_suffix_centroid_distance_moment

Topic: graphs   Node: 7d364a655f8c

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For any positive nearest-terminal layer on a fixed tree with a strict terminal centroid, the two-time anchored hull counts determine in every early size bin the signed first moment of the number of additional vertices needed to connect the early hull to that centroid. The kernel implication also holds for arbitrary signed site weights and every opening distance.
-/

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck
namespace MedianCuts
variable {v q : ℕ}

private theorem passes (G : SimpleGraph (Fin v)) (ht : G.IsTree) {r p y : Fin v}
    (ep : G.Adj y p) (hr : r∈side G y p) (u : Fin v) :
    y∈pathSet G r u ↔ u∈side G p y := by
  have rp:=(mem_side ..).mp hr
  have md : y∈pathSet G r u ↔ G.dist r y+G.dist y u=G.dist r u := by simp [pathSet]
  rw [md]
  by_cases h : u∈side G p y
  · have eq:=distance_across G ht ep hr h
    exact iff_of_true (by omega) h
  · have opp : u∈side G y p:=side_compl G ht ep.symm ▸ mem_compl.mpr h
    have du:=(mem_side ..).mp opp
    have tr:=ht.connected.dist_triangle (u:=r) (v:=p) (w:=u)
    rw [G.dist_comm (u:=u) (v:=p),G.dist_comm (u:=u) (v:=y)] at du
    exact iff_of_false (by omega) h

noncomputable def avoids (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (r y : Fin v) :=
  univ.filter (fun i => y∉pathSet G r (t i))

theorem strict_majority (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (c : Fin v)
    (strict : ∀ p,G.Adj c p → 2*(labels t (side G c p)).card<q) {r y : Fin v} (ne : r≠y) :
    2*(avoids G t r y).card<q ↔ y∈pathSet G r c := by
  classical
  obtain ⟨p,ep,rd⟩:=lower_neighbor ht r ne
  have hr : r∈side G y p:=(mem_side ..).mpr rd.symm
  have eq : avoids G t r y=labels t (side G y p) := by
    ext j; simp only [avoids,labels,mem_filter,mem_univ,true_and,passes G ht ep hr]
    rw [←side_compl G ht ep.symm,mem_compl]
  have small {a b : Fin v} (e : G.Adj a b) (out : c∉side G a b) : 2*(labels t (side G a b)).card<q := by
    obtain ⟨u,eu,hu⟩:=contained_branch G ht e out
    have sub : labels t (side G a b)⊆labels t (side G c u) := by
      intro i hi; exact mem_filter.mpr ⟨mem_univ _,hu (mem_filter.mp hi).2⟩
    have ineq:=card_le_card sub
    have hh:=strict u eu
    omega
  rw [eq,passes G ht ep hr]
  by_cases cy:c∈side G p y
  · have no : c∉side G y p := fun m => (mem_compl.mp (side_compl G ht ep ▸ cy)) m
    exact iff_of_true (small ep no) cy
  · have low:=small ep.symm cy
    have sz:=(congrArg Finset.card (labels_compl G ht t ep))
    rw [card_compl,Fintype.card_fin] at sz
    exact iff_of_false (by omega) cy
end MedianCuts

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck
namespace MedianCuts
variable {v q : ℕ}
private theorem kept (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    {d k u : ℕ} {z : History v q} (ez : z∈earlyHistories G t d k u) {y : Fin v} (fy : y∈freeSites G t z) :
    (avoids G t (t z.1.2) y).card=k+1+(HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) {y}).card := by
  classical
  obtain ⟨⟨x,i⟩,S⟩:=z
  let E:=insert i S
  let A:=avoids G t (t i) y
  have subS:=mem_powersetCard.mp (mem_filter.mp (mem_filter.mp ez).2.2).1
  have no:y∉hullSet G t x i S:=(mem_sdiff.mp fy).2
  have nr:y≠t i:=by rintro rfl; apply no; apply mem_union_left; simp [pathSet]
  have es:E⊆A := by
    intro j hj
    apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
    rcases mem_insert.mp hj with rfl|hs
    · intro hy; have h := (mem_filter.mp hy).2
      rw [SimpleGraph.dist_self] at h
      have h2:=G.dist_comm (u:=t j) (v:=y)
      have both : G.dist (t j) y=0:=by omega
      exact nr (ht.connected.dist_eq_zero_iff.mp both).symm
    · exact fun hp => no (mem_union_right _ (mem_biUnion.mpr ⟨j,hs,hp⟩))
  have eq : HullCut.allowed (freeLabels ((x,i),S)) (fun j => pathSet G (t i) (t j)) {y}=A\E := by
    ext j
    simp only [HullCut.allowed,freeLabels,A,E,avoids,mem_filter,mem_sdiff,mem_erase,mem_univ,and_true,true_and,mem_insert,
      Finset.disjoint_singleton_left]
    tauto
  rw [eq,card_sdiff_of_subset es]
  have ni : i∉S := fun hi => notMem_erase i univ (subS.1 hi)
  have ce : E.card=k+1 := (card_insert_of_notMem ni).trans (congrArg (fun n : ℕ => n+1) subS.2)
  have le:=card_le_card es
  change A.card=k+1+(A.card-E.card)
  omega

noncomputable def extension (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (z : History v q) :=
  (pathSet G (t z.1.2) c \ hullSet G t z.1.1 z.1.2 z.2).card
end MedianCuts

open Finset SimpleGraph OrientedTreeSide CubicReconstruct TerminalHubGeometry TerminalCutDeck MedianCuts in
theorem fixed_core_nearest_suffix_centroid_distance_moment {v q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v) (c : Fin v)
    (strict : ∀ p,G.Adj c p → 2*(labels t (side G c p)).card<q) (d : ℕ) (a : Fin v → ℚ)
    (zero_ : ∀ k l u w,∑ x,a x*(count G t x d k l u w : ℚ)=0) (k u : ℕ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1*(MedianCuts.extension G t c z : ℚ)=0 := by
  classical
  let allowed (z : History v q) (y : Fin v):=(HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) {y}).card
  let bin (z : History v q) (s : ℕ):=((freeSites G t z).filter (fun y => allowed z y=s)).card
  let K:=(range (q+1)).filter (fun s => 2*(k+1+s)<q)
  have counts (z : History v q) (s : ℕ) : bin z s=(((freeSites G t z).powersetCard 1).filter (fun D =>
      (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) D).card=s)).card := by
    apply card_bij (fun y _ => {y})
    · intro y h; exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr (mem_filter.mp h).1,card_singleton _⟩,(mem_filter.mp h).2⟩
    · intro i _ j _ e; simpa using e
    · intro D h; obtain ⟨sub,one⟩:=mem_powersetCard.mp (mem_filter.mp h).1
      obtain ⟨y,rfl⟩:=card_eq_one.mp one
      exact ⟨y,mem_filter.mpr ⟨sub (mem_singleton_self _),(mem_filter.mp h).2⟩,rfl⟩
  have hist (s : ℕ) : ∑ z∈earlyHistories G t d k u,a z.1.1*(bin z s : ℚ)=0 := by
    simp only [counts]; exact (fixed_core_nearest_suffix_cut_kernel G t d a).mp zero_ k u 1 s
  have combine (z : History v q) (hz : z∈earlyHistories G t d k u) : ∑ s∈K,bin z s=extension G t c z := by
    simp only [bin,card_filter]; rw [sum_comm]
    let H:=hullSet G t z.1.1 z.1.2 z.2
    have eq : (freeSites G t z).filter (fun y => y∈pathSet G (t z.1.2) c)=pathSet G (t z.1.2) c\H := by ext; simp [freeSites,H,and_comm]
    rw [extension,←eq,card_filter]
    apply sum_congr rfl; intro y hy
    have ne : (t z.1.2)≠y := by
      rintro rfl; exact (mem_sdiff.mp hy).2 (mem_union_left _ (by simp [pathSet]))
    have bound : allowed z y≤q := by simpa [allowed] using card_le_univ (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) {y})
    have mem : allowed z y∈K ↔ y∈pathSet G (t z.1.2) c := by
      simp only [K,mem_filter,mem_range]
      rw [and_iff_right (by omega),←strict_majority G ht t c strict ne,kept G ht t hz hy]
    simp only [sum_ite_eq,mem]
  calc _=∑ z∈earlyHistories G t d k u,∑ s∈K,a z.1.1*(bin z s : ℚ) := by
          apply sum_congr rfl; intro z hz
          rw [←Finset.mul_sum,←Nat.cast_sum,combine z hz]
       _=0 := by rw [sum_comm]; exact sum_eq_zero (fun s _ => hist s)
