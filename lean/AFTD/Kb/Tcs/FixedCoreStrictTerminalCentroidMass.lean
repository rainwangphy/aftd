import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreEndpointWeightedEdgeSplitMoments
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreBalancedTrivalentReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreLateHullEdgeSplitHistogram
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.F

/-!
# fixed_core_strict_terminal_centroid_mass

Topic: graphs   Node: bb020539ebe5

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

On a finite tree with no degree-two sites, let c have every incident branch strictly smaller than half the total number of core terminals. Write K for its largest branch size. Two placements covering every terminal and having equal original subtree-length records have the same number of attachments at c, even when the internal degrees vary.
-/

open Finset SimpleGraph OrientedTreeSide ReducedSide TerminalHubGeometry CubicReconstruct EarlyEdgeDeck MarkedEdgeDeck

namespace CentroidMark

noncomputable def bin {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v) (s : ℕ) :=
    (EarlyEdgeDeck.arcs G).filter (fun e => (tips G t e).card=s)

noncomputable def weight {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (s : ℕ) := ∑ e ∈ bin G t s,(MarkedEdgeDeck.mass a e.1 : ℚ)

private theorem pos_invert (N : ℕ) (f : ℕ → ℚ)
    (hyp : ∀ k,0<k → (∑ s ∈ range (N+1),f s*(s.choose k : ℚ))=0) :
    ∀ k,k≤N → 0<k → f k=0 := by
  classical
  by_contra bad
  push_neg at bad
  obtain ⟨i,hi,hp,hn⟩ := bad
  let S := (range (N+1)).filter (fun j => 0<j ∧ f j≠0)
  have n : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hn⟩⟩
  let k := S.max' n
  have mem := mem_filter.mp (S.max'_mem n)
  have only : (∑ s ∈ range (N+1),f s*(s.choose k : ℚ))=f k := by
    rw [sum_eq_single k]
    · simp
    · intro s hs ne
      by_cases w : s<k
      · simp [Nat.choose_eq_zero_of_lt w]
      · have gz : 0<s := by have := mem.2.1; omega
        have z : f s=0 := by
          by_contra h
          have b : s≤k := S.le_max' _ (mem_filter.mpr ⟨hs,gz,h⟩)
          omega
        rw [z,zero_mul]
    · exact fun no => False.elim (no mem.1)
  exact mem.2.2 (only.symm.trans (hyp k mem.2.1))

theorem bins {v m q} (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (s : ℕ) (hs : 0<s) (qs : s≤q) :
    weight G t a s=weight G t b s := by
  classical
  let f (d : ℕ) := weight G t a d-weight G t b d
  have group (u : Fin m → Fin v) (k : ℕ) :
      (∑ d ∈ range (q+1),weight G t u d*(d.choose k : ℚ)) =
      ∑ e ∈ EarlyEdgeDeck.arcs G,(MarkedEdgeDeck.mass u e.1 : ℚ)*(((tips G t e).card).choose k : ℚ) := by
    simp only [weight,sum_mul]
    have eq (d : ℕ) : (∑ e ∈ bin G t d,(MarkedEdgeDeck.mass u e.1 : ℚ)*(d.choose k : ℚ)) =
      ∑ e ∈ bin G t d,(MarkedEdgeDeck.mass u e.1 : ℚ)*(((tips G t e).card).choose k : ℚ) :=
      sum_congr rfl (fun e he => by rw [(mem_filter.mp he).2])
    rw [sum_congr rfl (fun d _ => eq d)]
    unfold bin
    apply sum_fiberwise_of_maps_to
    intro e _
    exact mem_range.mpr (Nat.lt_succ_of_le ((card_le_univ (tips G t e)).trans_eq (Fintype.card_fin _)))
  let F (j : ℕ) (_ : ℕ×ℕ) : ℚ := if j=q then 1 else 0
  have tot (u : Fin m → Fin v) (k : ℕ) : MarkedEdgeDeck.observation G t u F k=
      ∑ e ∈ EarlyEdgeDeck.arcs G,(MarkedEdgeDeck.mass u e.1 : ℚ)*(((tips G t e).card).choose k : ℚ) := by
    unfold MarkedEdgeDeck.observation
    rw [sum_eq_single (univ : Finset (Fin q))]
    · simp [F]
    · intro U _ ne
      have nq : U.card≠q := fun h => ne (U.eq_univ_of_card (by simpa using h))
      simp [F,nq]
    · simp
  apply sub_eq_zero.mp (pos_invert q f (fun k hk => ?_) s qs hs)
  have h := fixed_core_endpoint_weighted_edge_split_moments hv G ht t henum a b ha hb hlaw F k hk
  rw [tot,tot] at h
  simpa only [f,sub_mul,sum_sub_distrib,group,sub_eq_zero] using h

theorem tail_center {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (c : Fin v) (K : ℕ) (small : 2*K<q)
    (max_ : ∀ p,G.Adj c p → (labels t (side G c p)).card≤K)
    (e : Fin v×Fin v) (he : e∈bin G t K) : e.1=c := by
  obtain ⟨z,y⟩ := e
  obtain ⟨arc,sz⟩ := mem_filter.mp he
  have zy : G.Adj z y := (mem_filter.mp arc).2
  have hk : (labels t (side G z y)).card=K := sz
  obtain ⟨u,cu,_,eq⟩ := (mem_max ..).mp (maximal_cut G ht t c K small max_ zy hk)
  have same : side G c u=side G z y := by
    rw [←hull_side G ht reg t henum cu,←hull_side G ht reg t henum zy,eq]
  have ym : y∈side G c u := same ▸ top_mem G zy
  have zm : z∉side G c u := by rw [same]; simp [mem_side]
  exact (crossing_adj G ht cu ym zm zy.symm).2

end CentroidMark

open Finset SimpleGraph OrientedTreeSide ReducedSide TerminalHubGeometry CubicReconstruct EarlyEdgeDeck MarkedEdgeDeck CentroidMark in
theorem fixed_core_strict_terminal_centroid_mass {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (reg : ∀ x,G.degree x=1 ∨ 3≤G.degree x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (c : Fin v) (K : ℕ) (small : 2*K<q)
    (max_ : ∀ p,G.Adj c p → (labels t (side G c p)).card≤K)
    (attained : ∃ p,G.Adj c p ∧ (labels t (side G c p)).card=K) :
    MarkedEdgeDeck.mass a c=MarkedEdgeDeck.mass b c := by
  classical
  obtain ⟨p,cp,sz⟩ := attained
  have hp : (c,p)∈bin G t K := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,cp⟩,sz⟩
  have pos : 0<K := sz ▸ card_pos.mpr (side_nonempty G ht t henum cp)
  have n : ((bin G t K).card : ℚ)≠0 := by exact_mod_cast (card_pos.mpr ⟨(c,p),hp⟩).ne'
  have obs := bins hv G ht t henum a b ha hb hlaw K pos (by omega)
  have form (u : Fin m → Fin v) : CentroidMark.weight G t u K=(bin G t K).card*(MarkedEdgeDeck.mass u c : ℚ) := by
    unfold CentroidMark.weight
    rw [sum_congr rfl (fun e he => congrArg (fun x => (MarkedEdgeDeck.mass u x : ℚ))
        (tail_center G ht t henum reg c K small max_ e he)),sum_const,nsmul_eq_mul]
  rw [form,form] at obs
  exact_mod_cast mul_left_cancel₀ n obs
