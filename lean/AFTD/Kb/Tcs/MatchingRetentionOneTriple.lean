import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges
import AFTD.Kb.Tcs.MatchingRetentionTripleSection

/-!
# matching_retention_one_triple

Topic: combinatorics   Node: 6390571f0080

Provenance: original. Related work: OP-4566, extending matching_retention_small_edges. Conjecture 3 of arXiv:1801.05471 asks for the sharp bound for arbitrary rank. Theorem 4 gives denominator p+1 at rank p. Theorem 1.2 of arXiv:2603.18948 improves the latter by an influence term.

Let H be a hypergraph of nonempty subsets of an n-element set with matching number q+2. Suppose it has an edge E of size three, and outside E there are q pairwise disjoint edges of size at most two. The number of subsets retaining the original matching number, multiplied by two to that matching number, is at most two to the power n.
-/

namespace Retain.Triple
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y W e : Finset V}
  {u v w : V} {k l q : ℕ}

lemma shrink_away {E : Finset V} (hE : E ∈ H) (hEW : E ⊆ W) (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬Pack H W (k+2))
    (hq : Pack (small H) (W \ E) (q+1)) :
    ∃ (G : Finset (Finset V)) (Y : Finset V), Y.card + 1 = W.card ∧
      (∀ e ∈ G, e.Nonempty) ∧ (¬Pack G Y (k+1)) ∧ E ∈ G ∧ E ⊆ Y ∧ Pack (small G) (Y \ E) q ∧
      total H W (k+1) ≤ total G Y k := by
  obtain ⟨e,he,hs,hr⟩ := pick hq
  obtain ⟨he,he2⟩ := mem_filter.mp he
  obtain ⟨hs, hd⟩ := subset_sdiff.mp hs
  have hsub := subset_sdiff.mpr (show E ⊆ W ∧ Disjoint E e from ⟨hEW, hd.symm⟩)
  have heq : (W \ E) \ e = (W \ e) \ E := by
    ext i
    simp only [mem_sdiff]
    tauto
  rw [heq] at hr
  have hn := hne e he
  have h0 : ¬Pack H (W \ e) (k+1) := fun h => hp (extend he hn hs h)
  have hU := union_sdiff_of_subset hs
  rcases Nat.eq_or_lt_of_le he2 with ht | ht
  · obtain ⟨v,w,hvw,rfl⟩ := card_eq_two.mp ht
    let R := W \ {v,w}
    have hv : v ∉ R := by simp [R]
    have hw : w ∉ R := by simp [R]
    have hwv : v ∉ insert w R := by simp [hvw,hv]
    have hW : insert v (insert w R) = W := by simpa only [R, insert_union, singleton_union] using hU
    have hp' : ¬Pack H (insert v (insert w R)) (k+2) := by rwa [hW]
    obtain ⟨hne', h0', hc⟩ := matching_retention_pair_contraction H R v w k hv hw hvw he hne hp'
    refine ⟨fusion H R v k, insert v R, ?_, hne', h0', core hE hsub, hsub.trans (subset_insert v R), ?_, hW ▸ hc⟩
    · exact (show (insert v R).card + 1 = (insert v (insert w R)).card by
        rw [card_insert_of_notMem hwv, card_insert_of_notMem hw, card_insert_of_notMem hv]).trans
          (congrArg Finset.card hW)
    · apply grow (X := R \ E) _ (sdiff_subset_sdiff (subset_insert v R) (Subset.refl E))
      apply change_edges hr
      intro a ha hax
      obtain ⟨ha,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨core ha (hax.trans sdiff_subset), h2⟩
  · have he1 : e.card = 1 := by have := card_pos.mpr hn; omega
    obtain ⟨v,rfl⟩ := card_eq_one.mp he1
    let R := W \ {v}
    have hv : v ∉ R := by simp [R]
    have hW : insert v R = W := by simpa only [R, insert_union, singleton_union] using hU
    refine ⟨H, R, (card_insert_of_notMem hv).symm.trans (congrArg Finset.card hW),
      hne, h0, hE, hsub, hr, ?_⟩
    have hc : total H (insert v R) (k+1) ≤ total H R k := by
      have hz := cnt_no h0
      unfold total at *
      rw [cnt_insert hv, show cnt R (fun X => Pack H X (k+1)) = 0 from hz, zero_add]
      exact cnt_le fun _ _ h => drop h
    exact hW ▸ hc


lemma iterate {E : Finset V} (he3 : E.card = 3)
    (hE : E ∈ H) (hEW : E ⊆ W) (hne : ∀ e ∈ H, e.Nonempty)
    (hp : ¬ Pack H W (q+2+1)) (hq : Pack (small H) (W \ E) q) :
    2 ^ (q+2) * total H W (q+2) ≤ 2 ^ W.card := by
  induction q generalizing H W with
  | zero =>
    have heq := union_sdiff_of_subset hEW
    have h0 : ¬ Pack H (W \ E) 2 := fun hh => hp (extend hE (hne E hE) hEW hh)
    obtain ⟨u,v,w,huv,huw,hvw,rfl⟩ := card_eq_three.mp he3
    let R := W \ {u,v,w}
    have hu : u ∉ R := by simp [R]
    have hv : v ∉ R := by simp [R]
    have hw : w ∉ R := by simp [R]
    have hW : insert u (insert v (insert w R)) = W := by
      simpa only [R, insert_union, singleton_union] using heq
    have h' : ¬Pack H (insert u (insert v (insert w R))) 3 := by rwa [hW]
    have hh := matching_retention_triple_section H R u v w hu hv hw huv huw hvw hne h' h0
    rw [hW] at hh
    exact hh
  | succ q ih =>
    obtain ⟨G, Y, hy, hn', hp', he', hs', hq', ht⟩ :=
      shrink_away (k := q+2) hE hEW hne hp hq
    have h := ih he' hs' hn' hp' hq'
    calc
      _ ≤ 2 ^ (q+2+1) * total G Y (q+2) := Nat.mul_le_mul_left _ ht
      _ = 2 ^ (q+2) * total G Y (q+2) * 2 := by rw [pow_succ]; ring
      _ ≤ 2 ^ Y.card * 2 := Nat.mul_le_mul_right _ h
      _ = 2 ^ W.card := by rw [← pow_succ, hy]

end Retain.Triple

open Retain in
theorem matching_retention_one_triple (n : ℕ) (H : Finset (Finset (Fin n)))
    (hne : ∀ e ∈ H, e.Nonempty) (q : ℕ) (hp : hypergraph_matching_number H = q+2)
    (E : Finset (Fin n)) (he : E ∈ H) (he3 : E.card = 3)
    (hq : q ≤ hypergraph_matching_number (H.filter fun a => a.card ≤ 2 ∧ Disjoint a E)) :
    2 ^ hypergraph_matching_number H *
      ((Finset.univ : Finset (Fin n)).powerset.filter fun X =>
        hypergraph_matching_number (H.filter fun e => e ⊆ X) = hypergraph_matching_number H).card
        ≤ 2 ^ n := by
  have hk : ¬Pack H Finset.univ (q+2+1) := by
    unfold Pack
    rw [on_univ,hp]
    exact Nat.not_succ_le_self _
  have hs : Pack (small H) (Finset.univ \ E) q := by
    have heq : (small H).filter (fun a => a ⊆ Finset.univ \ E) =
        H.filter (fun a => a.card ≤ 2 ∧ Disjoint a E) := by
      ext a
      simp [small, Finset.subset_sdiff, and_assoc]
    unfold Pack
    rwa [heq]
  have h := Retain.Triple.iterate he3 he (Finset.subset_univ E) hne hk hs
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [hp]
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
  intro X hx
  obtain ⟨hx, heq⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, heq.ge⟩
