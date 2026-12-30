import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleLoss
import AFTD.Kb.Tcs.TwoWeaklyCompatibleTriangleEquality
import AFTD.Kb.Tcs.TwoWeaklyCompatibleMissingCutObstruction
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSplitCrossingBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible

/-!
# two_weakly_compatible_triangle_structure

Topic: combinatorics   Node: e9e25fe9653a

Provenance: original. Related work: OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Experiments 79525, 79596 and 79657. This local sharp deletion result identifies the precise chain lengths and forces a fourth tag in the borderline case. It leaves only those triangles with two full orders of the outside labels to study in a minimal counterexample.

The following two assertions hold together. First, for every natural n, family S of subsets of Fin n and labels p,a,b,c,r, assume split_sides_two_weakly_compatible S, p ≠ r, that every member of S omits r, and that [p,a,b,c] has no repetitions. Assume OP2807.Bridge.Side S X for each X among {p,a,b}, {p,a,c} and {p,b,c}. Here and throughout, Side S X means that X belongs to S OR its complement belongs to S. Each split may use either orientation independently, even when X contains r. The number of deletion collisions, the cardinality of SplitPuncture.face S p (sets B in S omitting p with insert p B in S), is at most 3*n−6. If this cardinality equals 3*n−6, let R be the complement of {p,a,b,c} in Fin n and let F be SplitTriangle.caps S R p. For tag h, F h contains exactly those subsets U of R for which Side S (insert h U) and Side S (insert p (insert h U)) hold. There exists i in R for which the singleton {i} belongs to all of F a, F b and F c. Each of F a, F b and F c is an inclusion chain of subsets of R (SplitThree.ChainOn R). Their three cardinalities are n−3,n−3,3 in some order (SplitTriangle.lengths with parameter n−3). Second, there exists a 2-weakly compatible S on Fin 9, with every member omitting 8, S of size 80, all of {0,2,3}, {0,3,4}, {2,3,4} directly in S, and (SplitPuncture.face S 3).card = 21.
-/

namespace SplitThree
open Finset
variable {α : Type} [DecidableEq α] {R P Q T : Finset α}
  {A B C : Finset (Finset α)} {i j k : α}

lemma Sep.flip (s : Sep A i j) : Sep A j i := by
  obtain ⟨U,h,q⟩ := s
  exact ⟨U,h,q.symm⟩

lemma common.flip (s : common A B C i j) : common A B C j i :=
  ⟨s.1.flip,s.2.1.flip,s.2.2.flip⟩

lemma gap (e : Sep A i j) (z : ¬Sep A j k) : Sep A i k :=
  (eitherSep e).resolve_right z

lemma bound_row (h : ChainOn R A) : A.card ≤ R.card + 1 := by
  obtain ⟨P,hp,ap,_⟩ := representatives h
  exact ap.trans (Nat.add_le_add_right (card_le_card hp) _)

/-- Two missing representatives in different lists would give a separated triple. -/
lemma collision (h : NoTriple R A B C)
    (hi : i ∈ R) (hj : j ∈ R) (ij : i ≠ j)
    (e : common A B C i j)
    (endpt : ∀ k ∈ R, i ≠ k → j ≠ k → ¬common A B C j k)
    {u v : α} (hu : u ∈ R) (hv : v ∈ R)
    (iu : i ≠ u) (iv : i ≠ v) (ju : j ≠ u) (jv : j ≠ v) (uv : u ≠ v)
    (bu : Sep B j u) (cu : Sep C j u) (av : Sep A j v) (cv : Sep C j v)
    (bui : Sep B i u) (cui : Sep C i u) (avi : Sep A i v) (cvi : Sep C i v)
    (cuv : Sep C u v) : False := by
  have au : ¬Sep A j u := fun a => endpt u hu iu ju ⟨a,bu,cu⟩
  have bv : ¬Sep B j v := fun b => endpt v hv iv jv ⟨av,b,cv⟩
  exact h i hi u hu v hv iu iv uv (gap e.1 au) avi (gap av.flip au).flip
    bui (gap e.2.1 bv) (gap bu.flip bv) cui cvi cuv

end SplitThree

namespace SplitTriangle
open Finset SplitThree
variable {n : ℕ} {S : Finset (Finset (Fin n))} {R : Finset (Fin n)}
  {p a b c i j : Fin n}

lemma Triangle.endpoint (t : Triangle S R p a b c) (hi : i ∈ R) (hj : j ∈ R)
    (ij : i ≠ j) (u : early S R p a b c i j) :
    ∀ k ∈ R, i ≠ k → j ≠ k →
      ¬common (caps S R p a) (caps S R p b) (caps S R p c) j k := by
  rintro k hk ik jk ⟨l,m,w⟩
  rcases t.unanimous hj hk l m w with v|v
  · exact t.last hi hj hk ij (t.trans u v) v
  · exact t.last hi hk hj ik u v

set_option maxHeartbeats 800000

lemma Triangle.large (t : Triangle S R p a b c)
    (sz : 2*R.card + 5 ≤ (caps S R p a).card + (caps S R p b).card + (caps S R p c).card) :
    (caps S R p a).card = R.card + 1 ∨ (caps S R p b).card = R.card + 1 := by
  obtain ⟨P,hp,ap,sp⟩ := representatives t.chain
  obtain ⟨Q,hq,bq,sq⟩ := representatives t.rot.chain
  obtain ⟨T,ht,ct,st⟩ := representatives t.rot.rot.chain
  have small := few t.noTrip hp sp sq st
  have pq := card_union_add_card_inter P Q
  have qt := card_union_add_card_inter (P ∩ Q) T
  have u : (P ∪ Q).card ≤ R.card := card_le_card (union_subset hp hq)
  have v : ((P ∩ Q) ∪ T).card ≤ R.card :=
    card_le_card (union_subset (fun _ m => hp (mem_inter.mp m).1) ht)
  have eu : P ∪ Q = R := eq_of_subset_of_card_le (union_subset hp hq) (by omega)
  have ev : (P ∩ Q) ∪ T = R := eq_of_subset_of_card_le
    (union_subset (fun _ m => hp (mem_inter.mp m).1) ht) (by omega)
  by_contra! pair
  obtain ⟨x,hx,nx⟩ := not_subset.mp (show ¬R ⊆ P by
    intro sub; have p := card_le_card sub; have := card_le_card hp; omega)
  obtain ⟨y,hy,ny⟩ := not_subset.mp (show ¬R ⊆ Q by
    intro sub; have q := card_le_card sub; have := card_le_card hq; omega)
  have xq : x ∈ Q := (mem_union.mp (eu.symm ▸ hx : x ∈ P ∪ Q)).resolve_left nx
  have yp : y ∈ P := (mem_union.mp (eu.symm ▸ hy : y ∈ P ∪ Q)).resolve_right ny
  have xt : x ∈ T := (mem_union.mp (ev.symm ▸ hx : x ∈ P ∩ Q ∪ T)).resolve_left
    (fun m => nx (mem_inter.mp m).1)
  have yt : y ∈ T := (mem_union.mp (ev.symm ▸ hy : y ∈ P ∩ Q ∪ T)).resolve_left
    (fun m => ny (mem_inter.mp m).2)
  have xy := ne_of_mem_of_not_mem xq ny
  obtain ⟨i,hi,j,hj,ij⟩ := one_lt_card.mp (show 1 < ((P ∩ Q) ∩ T).card by omega)
  simp only [mem_inter] at hi hj
  obtain ⟨⟨ip,iq⟩,it⟩ := hi
  obtain ⟨⟨jp,jq⟩,jt⟩ := hj
  have ix := ne_of_mem_of_not_mem ip nx
  have iy := ne_of_mem_of_not_mem iq ny
  have jx := ne_of_mem_of_not_mem jp nx
  have jy := ne_of_mem_of_not_mem jq ny
  have e : common (caps S R p a) (caps S R p b) (caps S R p c) i j :=
    ⟨sp _ ip _ jp ij,sq _ iq _ jq ij,st _ it _ jt ij⟩
  rcases t.unanimous (hp ip) (hp jp) e.1 e.2.1 e.2.2 with f|f
  · exact collision t.noTrip (hp ip) (hp jp) ij e (t.endpoint (hp ip) (hp jp) ij f)
      hx hy ix iy jx jy xy (sq _ jq _ xq jx) (st _ jt _ xt jx) (sp _ jp _ yp jy)
      (st _ jt _ yt jy) (sq _ iq _ xq ix) (st _ it _ xt ix) (sp _ ip _ yp iy)
      (st _ it _ yt iy) (st _ xt _ yt xy)
  · exact collision t.noTrip (hp jp) (hp ip) ij.symm e.flip (t.endpoint (hp jp) (hp ip) ij.symm f)
      hx hy jx jy ix iy xy (sq _ iq _ xq ix) (st _ it _ xt ix) (sp _ ip _ yp iy)
      (st _ it _ yt iy) (sq _ jq _ xq jx) (st _ jt _ xt jx) (sp _ jp _ yp jy)
      (st _ jt _ yt jy) (st _ xt _ yt xy)

def lengths (k u v w : ℕ) : Prop :=
  (u = k ∧ v = k ∧ w = 3) ∨ (v = k ∧ w = k ∧ u = 3) ∨ (w = k ∧ u = k ∧ v = 3)

lemma Triangle.lengths_of_full (t : Triangle S R p a b c)
    (sz : 2*R.card + 5 ≤ (caps S R p a).card + (caps S R p b).card + (caps S R p c).card) :
    lengths (R.card + 1) (caps S R p a).card (caps S R p b).card (caps S R p c).card := by
  have ab := t.large sz
  have bc := t.rot.large (by omega)
  have ca := t.rot.rot.large (by omega)
  have u := t.size
  unfold lengths
  omega

end SplitTriangle

theorem two_weakly_compatible_triangle_structure :
    (∀ {n : ℕ} (S : Finset (Finset (Fin n))) (p a b c r : Fin n),
      split_sides_two_weakly_compatible S → p ≠ r → (∀ U ∈ S, r ∉ U) →
      [p,a,b,c].Nodup → OP2807.Bridge.Side S {p,a,b} →
      OP2807.Bridge.Side S {p,a,c} → OP2807.Bridge.Side S {p,b,c} →
      (SplitPuncture.face S p).card ≤ 3*n - 6 ∧
      ((SplitPuncture.face S p).card = 3*n - 6 →
        let R:= ({p,a,b,c} : Finset (Fin n))ᶜ
        let F:= SplitTriangle.caps S R p
        (∃ i ∈ R, {i} ∈ F a ∧ {i} ∈ F b ∧ {i} ∈ F c) ∧
        SplitThree.ChainOn R (F a) ∧ SplitThree.ChainOn R (F b) ∧ SplitThree.ChainOn R (F c) ∧
        SplitTriangle.lengths (n-3) (F a).card (F b).card (F c).card)) ∧
    (∃ S : Finset (Finset (Fin 9)), split_sides_two_weakly_compatible S ∧
      (∀ U ∈ S, 8 ∉ U) ∧ S.card = 80 ∧ {0,2,3} ∈ S ∧ {0,3,4} ∈ S ∧ {2,3,4} ∈ S ∧
      (SplitPuncture.face S 3).card = 21) := by
  open Finset SplitTriangle in
    constructor
    · intro n S p a b c r hs pr hr hd h₁ h₂ h₃
      refine ⟨two_weakly_compatible_triangle_loss S p a b c r hs pr hr hd h₁ h₂ h₃,?_⟩
      intro loss
      let R:= ({p,a,b,c} : Finset (Fin n))ᶜ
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
      have z : 2*R.card+5 ≤ (caps S R p a).card + (caps S R p b).card +
          (caps S R p c).card := by omega
      have u := t.lengths_of_full z
      rw [show R.card + 1 = n - 3 by omega] at u
      exact ⟨t.start z,t.chain,t.rot.chain,t.rot.rot.chain,u⟩
    · obtain ⟨S,f,r,m,_,a,b,c,t,_⟩ := two_weakly_compatible_missing_cut_obstruction
      exact ⟨S,f,r,m,a,b,c,t⟩
