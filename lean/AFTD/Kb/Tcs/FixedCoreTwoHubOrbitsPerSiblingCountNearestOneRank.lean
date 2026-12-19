import AFTD.Prelude
import AFTD.Kb.Tcs.SingleHubBinomialRowsSeparateTwoRootCodes
import AFTD.Kb.Tcs.FixedCoreNearestOneTerminalIncidenceTests
import AFTD.Kb.Tcs.ArbitraryCoreTerminalPaintRootedReconstruction
import AFTD.Kb.Tcs.FixedCoreSiblingCountPolynomialMoments
import AFTD.Kb.Tcs.FixedCoreInteriorRootCodeOrbit
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.TreeEdgeSeparatedRootedSpanCharge
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.Tcs.Code
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_two_hub_orbits_per_sibling_count_nearest_one_rank

Topic: graphs   Node: 6378ba104344

Provenance: helper lemma. arXiv:2612.02091v1, Conjecture 4.4, Corollary 4.6 and Appendix G. The known core has unit edges.

On any known unit tree with at least three sites, suppose that for each positive sibling count the sites with that many terminal neighbors form at most two automorphism orbits. The original nearest-distance-one two-time rows then separate every invariant signed site weight supported one edge from a terminal.
-/

open Finset SimpleGraph Polynomial SaturatedSide NearestOneWord
namespace HubMoments
variable {v q : ℕ}

theorem total (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (B : Finset (Fin v)) (a : Fin v → ℚ)
    (mixed : ∑ c∈B,liftQ (a c)*full G t c=0) :
    ∑ c∈B,liftQ (a c)=0 := by
  classical
  have ev (c : Fin v) : ((full G t c).eval 1).eval 1=1 := by
    rw [full,eval_finsetSum,eval_finsetSum,sum_eq_single_of_mem ∅ (mem_univ _)]
    · simp [term]
    · intro S _ no
      have nz:=card_ne_zero.mpr (nonempty_iff_ne_empty.mpr no)
      simp [term,zero_pow nz]
  have e:=congrArg (fun z : Code => (z.eval 1).eval 1) mixed
  simp only [eval_finsetSum,eval_zero,eval_mul,ev,mul_one,liftQ,eval_C] at e
  simp only [liftQ,←map_sum,e,map_zero]

theorem isolate (B : Finset (Fin v)) (a : Fin v → ℚ) (P : Fin v → Code)
    (same : ∀ x∈B,∀ y∈B,P x=P y → a x=a y)
    (two : ∃ X Y : Code,∀ z∈B,P z=X ∨ P z=Y)
    (tot : ∑ c∈B,liftQ (a c)=0) (mix : ∑ c∈B,liftQ (a c)*P c=0)
    (c : Fin v) (hc : c∈B) : a c=0 := by
  classical
  have finish (D : Finset (Fin v)) (h : c∈D) (e : ∑ _z∈D,liftQ (a c)=0) : a c=0 := by
    rw [sum_const,nsmul_eq_mul] at e
    have pos:=card_pos.mpr (show D.Nonempty from ⟨c,h⟩)
    have z:=(mul_eq_zero.mp e).resolve_left (by exact_mod_cast pos.ne')
    simpa [liftQ] using z
  by_cases allc : ∀ z∈B,P z=P c
  · apply finish B hc
    exact (sum_congr rfl (fun z hz => congrArg liftQ (same z hz c hc (allc z hz)).symm)).trans tot
  push Not at allc
  obtain ⟨d,hd,ne⟩:=allc
  obtain ⟨X,Y,hxy⟩:=two
  have alt (z) (hz:z∈B) : P z=P c ∨ P z=P d := by
    rcases hxy z hz with h|h <;> rcases hxy c hc with i|i <;> rcases hxy d hd with j|j <;> grind
  let D:=B.filter (fun z => P z=P c)
  have e : (∑ _z∈D,liftQ (a c))*(P c-P d)=0 := by
    calc
      _ = (∑ z∈B,liftQ (a z)*P z) - (∑ z∈B,liftQ (a z))*P d := by
        unfold D
        rw [sum_mul,sum_filter,sum_mul,←sum_sub_distrib]
        apply sum_congr rfl; intro z hz
        by_cases eq:P z=P c
        · rw [if_pos eq,same z hz c hc eq,eq,mul_sub]
        · rw [if_neg eq,(alt z hz).resolve_left eq,sub_self]
      _ = 0 := by rw [mix,tot,zero_mul,sub_zero]
  exact finish D (mem_filter.mpr ⟨hc,rfl⟩) ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr ne.symm))
end HubMoments

open Finset SimpleGraph in
theorem fixed_core_two_hub_orbits_per_sibling_count_nearest_one_rank {v q : ℕ} (hv : 3≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (two : ∀ k : ℕ,0<k → ∃ x y : Fin v,∀ z : Fin v,
      (univ.filter (fun i : Fin q => G.Adj (t i) z)).card=k →
      ∃ j : G ≃g G,z=j x ∨ z=j y)
    (a : Fin v → ℚ) (invariant : ∀ (e : G ≃g G) z,a (e z)=a z)
    (supported : ∀ z,a z≠0 → ∃ i,G.dist z (t i)=1)
    (zeroRows : ∀ k l u w,∑ z,a z*(TerminalCutDeck.count G t z 1 k l u w : ℚ)=0) :
    ∀ z,a z=0 := by
  classical
  intro c
  by_contra no
  obtain ⟨i,hi⟩:=supported c no
  let m:=(HubMoments.group G t c).card
  have pos : 0 < m := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(dist_eq_one_iff_adj.mp hi).symm⟩⟩
  let B:=univ.filter (fun x => (HubMoments.group G t x).card=m)
  have hc : c∈B:=mem_filter.mpr ⟨mem_univ _,rfl⟩
  have internal (x) (hx:x∈B) : G.degree x≠1 := by
    have h : 0 < (HubMoments.group G t x).card:=by rw [(mem_filter.mp hx).2]; exact pos
    obtain ⟨j,hj⟩:=card_pos.mp h
    exact HubMoments.inside hv G ht ((hd (t j)).mpr ⟨j,rfl⟩) (mem_filter.mp hj).2
  have mix:=fixed_core_sibling_count_polynomial_moments hv G ht t hd a zeroRows m pos
  apply no
  refine HubMoments.isolate B a (HubMoments.full G t) ?_ ?_
    (HubMoments.total G t B a mix) mix c hc
  · intro x hx y hy eq
    obtain ⟨e,rfl⟩:=(fixed_core_interior_root_code_orbit G ht t hd x y (internal x hx) (internal y hy)).mp eq
    exact (invariant e x).symm
  · obtain ⟨x,y,h⟩:=two m pos
    refine ⟨HubMoments.full G t x,HubMoments.full G t y,?_⟩
    intro z hz
    obtain ⟨e,ex|ey⟩:=h z (mem_filter.mp hz).2
    · exact Or.inl (by rw [ex,HubMoments.transport G ht t hd e x])
    · exact Or.inr (by rw [ey,HubMoments.transport G ht t hd e y])
