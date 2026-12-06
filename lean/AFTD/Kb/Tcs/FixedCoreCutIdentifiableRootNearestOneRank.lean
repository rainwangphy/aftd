import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreTwoCentroidDistancesNearestOneRank
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCutKernel
import AFTD.Kb.Tcs.FixedCoreNearestSuffixCentroidDistanceMoment
import AFTD.Kb.Tcs.FiniteTwoTimeHullCutKernel

/-!
# fixed_core_cut_identifiable_root_nearest_one_rank

Topic: graphs   Node: 4f8f5757aa44

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

For any fixed tree and any designated internal root, if the indicator of each rooted completion size on an early distance-one history cell belongs to the rational span of its cut-count rows, the original distance-one opening rank holds. The interpolation criterion only uses the unweighted tree and is checked pointwise before any averaging over the unknown weighting.
-/

open Finset SimpleGraph TerminalCutDeck
namespace CutIdentifiableRoot
variable {v q : ℕ}
noncomputable def slot (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (z : History v q) (rs : ℕ × ℕ) : ℚ :=
  (((freeSites G t z).powersetCard rs.1).filter (fun D =>
    (HullCut.allowed (freeLabels z) (fun j => pathSet G (t z.1.2) (t j)) D).card=rs.2)).card

noncomputable def identifiable (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (d : ℕ) : Prop :=
  ∀ k u n,∃ (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℚ),∀ z∈earlyHistories G t d k u,
    (if MedianCuts.extension G t c z=n then (1 : ℚ) else 0)=∑ rs∈S,w rs*slot G t z rs

theorem complete (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (c : Fin v) (d : ℕ)
    (decode : identifiable G t c d) (a : Fin v → ℚ)
    (h : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x d k l u w : ℚ)=0) (k u : ℕ) (f : ℕ → ℚ) :
    ∑ z∈earlyHistories G t d k u,a z.1.1*f (u+MedianCuts.extension G t c z)=0 := by
  classical
  let S:=earlyHistories G t d k u
  let ext_:=MedianCuts.extension G t c
  have bin (n : ℕ) : (∑ z∈S,a z.1.1*(if ext_ z=n then (1 : ℚ) else 0))=0 := by
    obtain ⟨D,b,eq⟩:=decode k u n
    have obs (rs : ℕ × ℕ) : (∑ z∈S,a z.1.1*slot G t z rs)=0:=
      (fixed_core_nearest_suffix_cut_kernel G t d a).mp h k u rs.1 rs.2
    calc _=∑ z∈S,a z.1.1*(∑ j∈D,b j*slot G t z j) := sum_congr rfl (fun z hz => congrArg (a z.1.1*·) (eq z hz))
         _=∑ j∈D,b j*(∑ z∈S,a z.1.1*slot G t z j) := by
           simp only [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
           apply sum_congr rfl; intro z _; ring
         _=0 := by simp [obs]
  change (∑ z∈S,_)=_
  rw [←sum_fiberwise_of_maps_to (fun z hz => mem_image_of_mem ext_ hz) (fun z => a z.1.1*f (u+ext_ z))]
  apply sum_eq_zero; intro n _
  have eq1 : (∑ z∈S.filter (fun z => ext_ z=n),a z.1.1)=0:=by
    simpa only [mul_ite,mul_one,mul_zero,←sum_filter] using bin n
  calc _=(∑ z∈S.filter (fun z => ext_ z=n),a z.1.1)*f (u+n) := by
          rw [sum_mul]; apply sum_congr rfl; intro z hz; rw [(mem_filter.mp hz).2]
       _=0 := by rw [eq1,zero_mul]
end CutIdentifiableRoot

open Finset SimpleGraph TerminalCutDeck CutIdentifiableRoot in
theorem fixed_core_cut_identifiable_root_nearest_one_rank {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (hd : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (c : Fin v) (np : G.degree c≠1)
    (decode : CutIdentifiableRoot.identifiable G t c 1) (a : Fin v → ℚ) (inv : ∀ (e : G ≃g G) x,a (e x)=a x)
    (supp : ∀ x,a x≠0 → ∃ i,G.dist x (t i)=1)
    (zero_ : ∀ k l u w,∑ x,a x*(TerminalCutDeck.count G t x 1 k l u w : ℚ)=0) : ∀ x,a x=0 := by
  exact MedianLayer.recovered G ht t hd c np a inv supp (complete G t c 1 decode a zero_)
