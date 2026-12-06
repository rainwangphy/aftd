import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreLateHullEdgeSplitHistogram
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount

/-!
# fixed_core_endpoint_weighted_edge_split_moments

Topic: graphs   Node: 0854f41cc982

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

For two terminal-covering placements on a known core tree with equal full original records, every positive binomial moment of the late terminal subset intersection size with an oriented edge side agrees when weighted by the number of attachments at the tail of that edge and an arbitrary rational test of the final subset size and hull observations.
-/

open Finset SimpleGraph OrientedTreeSide ReducedSide RecognizedSeed TerminalNestedLaw CutObservable EarlyEdgeDeck
namespace MarkedEdgeDeck
private theorem contained {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (S : Finset (Fin q)) (c p : Fin v) :
    S⊆tips G t (c,p) ↔ ∀ i∈S,t i∈side G c p := by simp [tips,subset_iff]

theorem missing_weight {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (S : Finset (Fin q)) (sn : S.Nonempty) (mass : Fin v → ℕ) :
    (∑ e ∈ (EarlyEdgeDeck.arcs G).filter (fun e => S⊆tips G t e),mass e.1)=∑ x ∈ (tree_metric_hull G (S.image t))ᶜ,mass x := by
  classical
  let H := tree_metric_hull G (S.image t)
  let E := (EarlyEdgeDeck.arcs G).filter (fun e => S⊆tips G t e)
  obtain ⟨i,hi⟩ := sn
  have uniq (c : Fin v) (out : c∉H) : ∃! p,G.Adj c p ∧ S⊆tips G t (c,p) := by
    have ne : t i≠c := fun h => out (h ▸ tree_metric_hull_extensive G _ (mem_image_of_mem _ hi))
    obtain ⟨p,ep,dp⟩ := lower_neighbor ht (t i) ne
    have ip := (mem_side ..).mpr dp.symm
    refine ⟨p,⟨ep,(contained ..).mpr ?_⟩,?_⟩
    · intro j hj
      by_contra hn
      have jr : t j∈side G p c := side_compl G ht ep ▸ mem_compl.mpr hn
      have d := distance_across G ht ep ip jr
      exact out (tree_metric_hull_mem.mpr ⟨t i,mem_image_of_mem _ hi,t j,mem_image_of_mem _ hj,by omega⟩)
    · rintro p' ⟨ep',sub⟩
      exact lower_unique ht (t i) ep' ep ((mem_side ..).mp ((contained ..).mp sub i hi)).symm dp
  have out (e) (he : e∈E) : e.1∉H := by
    obtain ⟨c,p⟩ := e
    obtain ⟨ha,sub⟩ := mem_filter.mp he
    have hS : S.image t ⊆ side G c p := by
      intro x hx; obtain ⟨j,hj,rfl⟩ := mem_image.mp hx; exact (contained ..).mp sub j hj
    intro hc
    have h := (mem_side ..).mp (hull_inside G ht (mem_filter.mp ha).2 hS hc)
    simp at h
  change (∑ e ∈ E,mass e.1)=∑ x ∈ Hᶜ,mass x
  apply sum_bij (fun e _ => e.1)
  · exact fun e he => mem_compl.mpr (out e he)
  · rintro ⟨c,p⟩ he ⟨d,r⟩ hr hcd
    change c=d at hcd; subst d
    have u := uniq c (out _ he)
    have prop {p} (h : (c,p)∈E) : G.Adj c p ∧ S⊆tips G t (c,p) := ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
    exact Prod.ext rfl (u.unique (prop he) (prop hr))
  · intro c hc
    obtain ⟨p,⟨edge,sub⟩,_⟩ := uniq c (mem_compl.mp hc)
    exact ⟨(c,p),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,sub⟩,rfl⟩
  · exact fun _ _ => rfl

private theorem general_unpack {q} (F : ℕ → ℕ × ℕ → ℚ) (O : Finset (Fin q) → ℕ × ℕ) (D : ℕ × ℕ → ℚ) (k : ℕ) (hk : 0<k) :
    (∑ z ∈ chains q,if z.1.card=k then F z.2.card (O z.2)*D (O z.1) else 0) = (∑ U : Finset (Fin q),F U.card (O U)*∑ S ∈ U.powersetCard k,D (O S)) := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  have subsets : U.powersetCard k=univ.filter (fun S : Finset (Fin q) => S.Nonempty ∧ S⊆U ∧ S.card=k) := by
    ext S; simp only [mem_powersetCard,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨card_pos.mp (h.2 ▸ hk),h⟩,fun h => h.2⟩
  rw [mul_sum,subsets,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases n : S.Nonempty <;> by_cases inc : S⊆U <;> by_cases size : S.card=k <;> simp [n,inc,size]

noncomputable def mass {v m} (a : Fin m → Fin v) (x : Fin v) := (univ.filter (fun i => a i=x)).card

private theorem outside_mass {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (S : Finset (Fin q)) : (∑ x ∈ (tree_metric_hull G (S.image t))ᶜ,mass a x)=m-(obs G t a S).2 := by
  classical
  let H := tree_metric_hull G (S.image t)
  change (∑ x ∈ Hᶜ,(univ.filter (fun i => a i=x)).card)=m-(univ.filter (fun i => a i∈H)).card
  rw [sum_card_fiberwise_eq_card_filter]
  have eq : univ.filter (fun i => a i∈Hᶜ)=(univ.filter (fun i => a i∈H))ᶜ := by ext i; simp
  rw [eq,card_compl,Fintype.card_fin]

theorem moment {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (U : Finset (Fin q)) (k : ℕ) (hk : 0<k) :
    (∑ S ∈ U.powersetCard k,(m-(obs G t a S).2)) =
      ∑ e ∈ EarlyEdgeDeck.arcs G,mass a e.1*((U∩tips G t e).card).choose k := by
  classical
  have count (S) (h : S∈U.powersetCard k) := (missing_weight G ht t S
    (card_pos.mp (by rw [(mem_powersetCard.mp h).2]; exact hk)) (mass a)).trans (outside_mass G t a S)
  rw [sum_congr rfl (fun S h => (count S h).symm)]
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have same : (U.powersetCard k).filter (fun S => S⊆tips G t e)=(U∩tips G t e).powersetCard k := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  rw [←sum_filter,same,sum_const,nsmul_eq_mul,card_powersetCard,mul_comm]
  rfl

noncomputable def observation {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (F : ℕ → ℕ × ℕ → ℚ) (k : ℕ) :=
    ∑ U : Finset (Fin q),F U.card (obs G t a U)*
      ∑ e ∈ EarlyEdgeDeck.arcs G,(mass a e.1 : ℚ)*(((U∩tips G t e).card).choose k : ℚ)

theorem express {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (F : ℕ → ℕ × ℕ → ℚ) (k : ℕ) (hk : 0<k) :
    (∑ z ∈ chains q,if z.1.card=k then F z.2.card (obs G t a z.2)*((m-(obs G t a z.1).2 : ℕ) : ℚ) else 0) =
      observation G t a F k := by
  rw [general_unpack F _ (fun z => ((m-z.2 : ℕ) : ℚ)) k hk]
  unfold observation
  apply sum_congr rfl
  intro U _
  congr 1
  exact_mod_cast moment G ht t a U k hk

end MarkedEdgeDeck

open Finset SimpleGraph OrientedTreeSide ReducedSide RecognizedSeed TerminalNestedLaw CutObservable EarlyEdgeDeck MarkedEdgeDeck in
theorem fixed_core_endpoint_weighted_edge_split_moments {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (F : ℕ → ℕ × ℕ → ℚ) (k : ℕ) (hk : 0<k) :
    MarkedEdgeDeck.observation G t a F k=MarkedEdgeDeck.observation G t b F k := by
  have h := fixed_core_all_nested_terminal_tests hv G ht t henum a b ha hb hlaw
    (fun r z => if r.1=k then F r.2 z.2*((m-z.1.2 : ℕ) : ℚ) else 0)
  exact (MarkedEdgeDeck.express G ht t a F k hk).symm.trans (h.trans (MarkedEdgeDeck.express G ht t b F k hk))
