import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound

/-!
# two_weakly_compatible_triangle_equality

Topic: combinatorics   Node: 878f1c821278

Provenance: helper lemma. OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. The equality analysis in the triangle deletion bound. Experiments 79525 and 79596 pointed to the additional three triples.

Assume a 2-weakly compatible family S on Fin n is oriented away from r, that p differs from r, that p,a,b,c are distinct and that the splits with parts pab, pac, pbc occur. If the deletion derivative at p has at least 3n−6 members, there exists a label i outside those four labels such that pai, pbi and pci occur as sides as well.
-/

namespace SplitTriangle
open Finset SplitThree SplitPuncture OP2807.Bridge
variable {n : ℕ} {S A : Finset (Finset (Fin n))} {R : Finset (Fin n)}
  {p a b c i j k : Fin n}

lemma first_singleton (h : ChainOn R A) (u : before A i j)
    (g : ∀ k ∈ R, i ≠ k → before A i k) : {i} ∈ A := by
  obtain ⟨B,hB,ib,_⟩ := u
  let L := A.filter fun U => i ∈ U
  obtain ⟨U,hU,sm⟩ := exists_min_image L Finset.card ⟨B,mem_filter.mpr ⟨hB,ib⟩⟩
  obtain ⟨ua,iu⟩ := mem_filter.mp hU
  have e : U = {i} := by
    apply Subset.antisymm _ (singleton_subset_iff.mpr iu)
    intro k ku
    rw [mem_singleton]
    by_contra ki
    obtain ⟨V,va,iv,kv⟩ := g k (h.1 _ ua ku) (Ne.symm ki)
    rcases h.2 _ ua _ va with uv|vu
    · exact kv (uv ku)
    · have eq := eq_of_subset_of_card_le vu (sm V (mem_filter.mpr ⟨va,iv⟩))
      exact kv (eq.symm ▸ ku)
  exact e ▸ ua

lemma Triangle.point (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (ij : i ≠ j) (u : early S R p a b c i j)
    (g : ∀ k ∈ R, i ≠ k → j ≠ k →
      common (caps S R p a) (caps S R p b) (caps S R p c) i k ∨
      common (caps S R p a) (caps S R p b) (caps S R p c) j k) :
    {i} ∈ caps S R p a ∧ {i} ∈ caps S R p b ∧ {i} ∈ caps S R p c := by
  have all (k) (hk : k ∈ R) (ik : i ≠ k) : early S R p a b c i k := by
    by_cases jk : j = k
    · exact jk ▸ u
    rcases g k hk ik jk with ⟨v,w,z⟩|⟨v,w,z⟩
    · rcases t.unanimous hi hk v w z with l|l
      · exact l
      exact (t.last hi hk hj ik u (t.trans l u)).elim
    rcases t.unanimous hj hk v w z with l|l
    · exact t.trans u l
    exact (t.last hi hk hj ik u l).elim
  exact ⟨first_singleton t.chain u.1 (fun k m e => (all k m e).1),
    first_singleton t.rot.chain u.2.1 (fun k m e => (all k m e).2.1),
    first_singleton t.rot.rot.chain u.2.2 (fun k m e => (all k m e).2.2)⟩

lemma Triangle.start (t : Triangle S R p a b c)
    (sz : 2*R.card + 5 ≤ (caps S R p a).card + (caps S R p b).card + (caps S R p c).card) :
    ∃ i ∈ R, {i} ∈ caps S R p a ∧ {i} ∈ caps S R p b ∧ {i} ∈ caps S R p c := by
  obtain ⟨i,hi,j,hj,ij,⟨u,v,w⟩,g⟩ :=
    spread t.chain t.rot.chain t.rot.rot.chain t.noTrip sz
  rcases t.unanimous hi hj u v w with e|e
  · exact ⟨i,hi,t.point hi hj ij e g⟩
  · exact ⟨j,hj,t.point hj hi ij.symm e (fun k hk jk ik => (g k hk ik jk).symm)⟩

end SplitTriangle

theorem two_weakly_compatible_triangle_equality {n : ℕ}
    (S : Finset (Finset (Fin n))) (p a b c r : Fin n)
    (hs : split_sides_two_weakly_compatible S)
    (pr : p ≠ r) (hr : ∀ U ∈ S, r ∉ U) (hd : [p,a,b,c].Nodup)
    (h₁ : OP2807.Bridge.Side S {p,a,b})
    (h₂ : OP2807.Bridge.Side S {p,a,c})
    (h₃ : OP2807.Bridge.Side S {p,b,c})
    (loss : 3*n - 6 ≤ (SplitPuncture.face S p).card) :
    ∃ i : Fin n, i ∉ ({p,a,b,c} : Finset (Fin n)) ∧
      OP2807.Bridge.Side S {p,a,i} ∧ OP2807.Bridge.Side S {p,b,i} ∧
      OP2807.Bridge.Side S {p,c,i} := by
  open Finset SplitTriangle in
    let R := ({p,a,b,c} : Finset (Fin n))ᶜ
    have t : Triangle S R p a b c := ⟨hs,hd,by simp [R],h₁,h₂,h₃⟩
    have h := (card_le_card (t.cover rfl pr hr)).trans card_image_le
    have d : ({p,a,b,c} : Finset (Fin n)).card = 4 := by
      simp at hd
      rw [card_insert_of_notMem (show p ∉ ({a,b,c} : Finset (Fin n)) by simp; grind),
        card_insert_of_notMem (show a ∉ ({b,c} : Finset (Fin n)) by simp; grind),
        card_insert_of_notMem (show b ∉ ({c} : Finset (Fin n)) by simp; grind),card_singleton]
    have m : R.card + 4 = n := by
      unfold R
      rw [← d,card_compl_add_card,Fintype.card_fin]
    have k := h.trans (weight0 S R p a b c)
    obtain ⟨i,hi,w⟩ := t.start (by omega)
    exact ⟨i,mem_compl.mp hi,(mem_caps.mp w.1).2.2,(mem_caps.mp w.2.1).2.2,(mem_caps.mp w.2.2).2.2⟩
