import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.ReducedTreeSideIsTerminalHull
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FiniteFallingFactorialMomentSeparation

/-!
# fixed_core_late_hull_edge_split_histogram

Topic: graphs   Node: 48855f4d939a

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

For any known finite core tree and terminal-covering placements with identical full leaf-order record counts, the following rational statistics agree. Sum any function of the size, unweighted hull size and attachment mass of a nonempty terminal subset U, with multiplicity the number of oriented core edges whose forward side contains exactly s of the selected terminals. This holds separately for every s and does not require that a particular edge side is recognizable.
-/

open Finset SimpleGraph OrientedTreeSide ReducedSide RecognizedSeed TerminalNestedLaw CutObservable
namespace EarlyEdgeDeck

def arcs {v} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] : Finset (Fin v × Fin v) := univ.filter (fun e => G.Adj e.1 e.2)

noncomputable def tips {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (e : Fin v × Fin v) :=
    univ.filter (fun i => t i∈side G e.1 e.2)

private theorem contained {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (S : Finset (Fin q)) (c p : Fin v) :
    S⊆tips G t (c,p) ↔ ∀ i∈S,t i∈side G c p := by simp [tips,subset_iff]

theorem missing {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (S : Finset (Fin q)) (sn : S.Nonempty) :
    ((arcs G).filter (fun e => S⊆tips G t e)).card=v-(tree_metric_hull G (S.image t)).card := by
  classical
  let H := tree_metric_hull G (S.image t)
  let E := (arcs G).filter (fun e => S⊆tips G t e)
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
  have bij : E.card=Hᶜ.card := by
    apply card_bij (fun e _ => e.1)
    · exact fun e he => mem_compl.mpr (out e he)
    · rintro ⟨c,p⟩ he ⟨d,r⟩ hr hcd
      change c=d at hcd; subst d
      have u := uniq c (out _ he)
      have prop {p} (h : (c,p)∈E) : G.Adj c p ∧ S⊆tips G t (c,p) := ⟨(mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
      exact Prod.ext rfl (u.unique (prop he) (prop hr))
    · intro c hc
      obtain ⟨p,⟨edge,sub⟩,_⟩ := uniq c (mem_compl.mp hc)
      exact ⟨(c,p),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,edge⟩,sub⟩,rfl⟩
  simpa only [card_compl,Fintype.card_fin] using bij

theorem moment {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (U : Finset (Fin q)) (k : ℕ) (hk : 0<k) :
    (∑ S ∈ U.powersetCard k,(v-(tree_metric_hull G (S.image t)).card)) =
      ∑ e ∈ arcs G,((U∩tips G t e).card).choose k := by
  classical
  have count (S) (h : S∈U.powersetCard k) := missing G ht t S (card_pos.mp (by rw [(mem_powersetCard.mp h).2]; exact hk))
  rw [sum_congr rfl (fun S h => (count S h).symm)]
  simp only [card_eq_sum_ones,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  have same : (U.powersetCard k).filter (fun S => S⊆tips G t e)=(U∩tips G t e).powersetCard k := by
    ext S
    simp only [mem_filter,mem_powersetCard,subset_inter_iff]
    tauto
  simp_rw [←sum_filter,same,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,card_powersetCard]

noncomputable def test {q} (F : ℕ → ℕ × ℕ → ℚ) (O : Finset (Fin q) → ℕ × ℕ) (v k : ℕ) :=
    ∑ U : Finset (Fin q), F U.card (O U)*∑ S ∈ U.powersetCard k,((v-(O S).1 : ℕ) : ℚ)

private theorem unpack {q} (F : ℕ → ℕ × ℕ → ℚ) (O : Finset (Fin q) → ℕ × ℕ) (v k : ℕ) (hk : 0<k) :
    (∑ z ∈ chains q,if z.1.card=k then F z.2.card (O z.2)*((v-(O z.1).1 : ℕ) : ℚ) else 0) = test F O v k := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  unfold test
  apply sum_congr rfl
  intro U _
  have subsets : U.powersetCard k=univ.filter (fun S : Finset (Fin q) => S.Nonempty ∧ S⊆U ∧ S.card=k) := by
    ext S; simp only [mem_powersetCard,mem_filter,mem_univ,true_and]
    exact ⟨fun h => ⟨card_pos.mp (h.2 ▸ hk),h⟩,fun h => h.2⟩
  rw [mul_sum,subsets,sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases n : S.Nonempty <;> by_cases inc : S⊆U <;> by_cases size : S.card=k <;> simp [n,inc,size]

private theorem diag {q} (F : ℕ → ℕ × ℕ → ℚ) (O : Finset (Fin q) → ℕ × ℕ) :
    (∑ z ∈ chains q,if z.1.card=z.2.card then F z.2.card (O z.2) else 0) =
      ∑ U : Finset (Fin q),if U.Nonempty then F U.card (O U) else 0 := by
  classical
  simp only [chains,sum_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  have rep (S : Finset (Fin q)) : (if S.Nonempty ∧ S⊆U then if S.card=U.card then F U.card (O U) else 0 else 0) =
      if S=U then (if U.Nonempty then F U.card (O U) else 0) else 0 := by
    by_cases e : S=U
    · subst S; simp
    · by_cases inc : S⊆U
      · have lt := card_lt_card (ssubset_of_subset_of_ne inc e); simp [inc,lt.ne,e]
      · simp [inc,e]
  rw [sum_congr rfl (fun S _ => rep S)]
  simp

noncomputable def statistic {v q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (O : Finset (Fin q) → ℕ × ℕ) (F : ℕ → ℕ × ℕ → ℚ) (s : ℕ) :=
    ∑ U : Finset (Fin q),(if U.Nonempty then F U.card (O U) else 0)*
      (((arcs G).filter (fun e => (U∩tips G t e).card=s)).card : ℚ)

open Finset in
private theorem finite_cut_binomial_moment_separation (S : Finset ℕ) (a : ℕ → ℚ)
    (h : ∀ k, ∑ s ∈ S, a s * (s.choose k : ℚ) = 0) :
    ∀ s ∈ S, a s = 0 := by
  apply finite_falling_factorial_moment_separation
  intro k
  have he := congrArg (fun z : ℚ => z * (k.factorial : ℚ)) (h k)
  simpa only [Finset.sum_mul, mul_assoc, ← Nat.cast_mul, Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm _ k.factorial,
    zero_mul] using he

private theorem family_histogram_binomial_transform {I J : Type*} (A : Finset I)
    (B : I → Finset J) (w : I → ℚ) (f : I → J → ℕ) (N k : ℕ)
    (hb : ∀ i ∈ A, ∀ j ∈ B i, f i j ≤ N) :
    (∑ h ∈ range (N+1),
      (∑ i ∈ A, w i * (((B i).filter (fun j => f i j = h)).card : ℚ)) *
        (h.choose k : ℚ)) =
    ∑ i ∈ A, w i * ∑ j ∈ B i, ((f i j).choose k : ℚ) := by
  classical
  simp_rw [sum_mul, mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum]
  congr 1
  have hside (h : ℕ) :
      (((B i).filter (fun j => f i j = h)).card : ℚ) * (h.choose k : ℚ) =
        ∑ j ∈ (B i).filter (fun j => f i j = h), ((f i j).choose k : ℚ) := by
    calc
      _ = ∑ _j ∈ (B i).filter (fun j => f i j = h), (h.choose k : ℚ) := by simp
      _ = _ := by
        apply sum_congr rfl
        intro j hj
        rw [(mem_filter.mp hj).2]
  simp_rw [hside]
  exact sum_fiberwise_of_maps_to (fun j hj => mem_range.mpr (Nat.lt_succ_of_le (hb i hi j hj))) _

private theorem family_histogram_binomial_zero_iff {I J : Type*} (A : Finset I)
    (B : I → Finset J) (w : I → ℚ) (f : I → J → ℕ) (N : ℕ)
    (hb : ∀ i ∈ A, ∀ j ∈ B i, f i j ≤ N) :
    (∀ k : ℕ, (∑ i ∈ A, w i * ∑ j ∈ B i, ((f i j).choose k : ℚ)) = 0) ↔
    ∀ h : ℕ, (∑ i ∈ A, w i * (((B i).filter (fun j => f i j = h)).card : ℚ)) = 0 := by
  classical
  constructor
  · intro hm h
    by_cases hN : h ≤ N
    · apply finite_cut_binomial_moment_separation (range (N+1))
          (fun a => ∑ i ∈ A, w i * (((B i).filter (fun j => f i j = a)).card : ℚ))
          _ h (mem_range.mpr (by omega))
      intro k
      rw [family_histogram_binomial_transform A B w f N k hb, hm]
    · apply sum_eq_zero
      intro i hi
      have he : (B i).filter (fun j => f i j = h) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro j hj heq
        exact hN (heq ▸ hb i hi j hj)
      simp [he]
  · intro hz k
    rw [← family_histogram_binomial_transform A B w f N k hb]
    simp [hz]

private theorem raw {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (F : ℕ → ℕ × ℕ → ℚ) (k : ℕ) (hk : 0<k) :
    (∑ U : Finset (Fin q),(if U.Nonempty then F U.card (obs G t a U) else 0)*
      ∑ e ∈ arcs G,(((U∩tips G t e).card).choose k : ℚ))=test F (obs G t a) v k := by
  classical
  unfold test
  apply sum_congr rfl
  intro U _
  have h := congrArg (fun j : ℕ => (j : ℚ)) (moment G ht t U k hk)
  simp only [Nat.cast_sum] at h
  rw [←h]
  by_cases n : U.Nonempty
  · rw [if_pos n]; rfl
  · have ue := not_nonempty_iff_eq_empty.mp n
    have z : U.powersetCard k=∅ := powersetCard_eq_empty.mpr (by simp [ue,hk])
    simp [n,z]

end EarlyEdgeDeck

open Finset SimpleGraph OrientedTreeSide ReducedSide RecognizedSeed TerminalNestedLaw CutObservable EarlyEdgeDeck in
theorem fixed_core_late_hull_edge_split_histogram {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (F : ℕ → ℕ × ℕ → ℚ) (s : ℕ) :
    statistic G t (obs G t a) F s=statistic G t (obs G t b) F s := by
  classical
  let w (u : Fin m → Fin v) (U : Finset (Fin q)) := if U.Nonempty then F U.card (obs G t u U) else 0
  let f (U : Finset (Fin q)) (e : Fin v × Fin v) := (U∩tips G t e).card
  have weights := fixed_core_all_nested_terminal_tests hv G ht t henum a b ha hb hlaw
    (fun r y => if r.1=r.2 then F r.2 y.2 else 0)
  have weights' := (EarlyEdgeDeck.diag F (obs G t a)).symm.trans (weights.trans (EarlyEdgeDeck.diag F (obs G t b)))
  have ms (k : ℕ) :
      (∑ U : Finset (Fin q),w a U*∑ e ∈ EarlyEdgeDeck.arcs G,((f U e).choose k : ℚ)) =
        ∑ U : Finset (Fin q),w b U*∑ e ∈ EarlyEdgeDeck.arcs G,((f U e).choose k : ℚ) := by
    by_cases k0 : k=0
    · subst k
      simp only [Nat.choose_zero_right,Nat.cast_one,sum_const,nsmul_eq_mul,mul_one,←sum_mul]
      exact congrArg (fun z : ℚ => z*(EarlyEdgeDeck.arcs G).card) weights'
    · have hk : 0<k := Nat.pos_of_ne_zero k0
      have h := fixed_core_all_nested_terminal_tests hv G ht t henum a b ha hb hlaw
        (fun r y => if r.1=k then F r.2 y.2*((v-y.1.1 : ℕ) : ℚ) else 0)
      have hh := (unpack F (obs G t a) v k hk).symm.trans (h.trans (unpack F (obs G t b) v k hk))
      exact (raw G ht t a F k hk).trans (hh.trans (raw G ht t b F k hk).symm)
  have inv := (EarlyEdgeDeck.family_histogram_binomial_zero_iff univ (fun _ : Finset (Fin q) => EarlyEdgeDeck.arcs G)
    (fun U => w a U-w b U) f q (fun U _ e _ => (card_le_univ (U∩tips G t e)).trans_eq (Fintype.card_fin _))).mp
    (fun k => by simp only [sub_mul,sum_sub_distrib,ms k,sub_self]) s
  simpa only [statistic,w,f,sub_mul,sum_sub_distrib,sub_eq_zero] using inv
