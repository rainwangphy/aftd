import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction

/-!
# matching_retention_small_edges

Topic: combinatorics   Node: 35a8d6d4b048

Provenance: original. Related work: OP-4566. Theorem 4 of arXiv:1801.05471 gives denominator p+1 for missing sets after saturation. Theorem 1.2 of arXiv:2603.18948 adds an influence term depending on n. Conjecture 3 of the former asks for denominator 2^p. Here q is any lower bound for the matching number of the edges of size at most two.

For a hypergraph of nonempty subsets of an n-element set write p for the maximum size of a pairwise disjoint subfamily. If there are q pairwise disjoint edges of size at most two, then the number of vertex subsets retaining p, multiplied by 2^q times (p−q+1), is at most 2^n.
-/

namespace Retain
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y W e : Finset V}
  {u v w : V} {k l : ℕ}

lemma pick (h : Pack H X (k+1)) : ∃ a ∈ H, a ⊆ X ∧ Pack H (X \ a) k := by
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < M.card by omega)
  refine ⟨a, (hm a ha).1, (hm a ha).2, pack_iff.mpr
    ⟨M.erase a, by have := card_erase_add_one ha; omega, ?_, ?_⟩⟩
  · intro b hb
    obtain ⟨hb', hb⟩ := mem_erase.mp hb
    exact ⟨(hm b hb).1, subset_sdiff.mpr ⟨(hm b hb).2, hd b hb a ha hb'⟩⟩
  · exact fun a' ha' b hb => hd a' (mem_of_mem_erase ha') b (mem_of_mem_erase hb)

lemma split_pack (hne : ∀ a ∈ H, a.Nonempty) (h : Pack H X (k+l)) :
    ∃ U ∈ X.powerset, Pack H U k ∧ Pack H (X \ U) l := by
  induction k generalizing X with
  | zero =>
    simp only [zero_add] at h
    exact ⟨∅, by simp, pack_zero, by simpa using h⟩
  | succ k ih =>
    rw [Nat.succ_add] at h
    obtain ⟨a,ha,hax,h'⟩ := pick h
    obtain ⟨U,hu,hk,hl⟩ := ih h'
    have hus := mem_powerset.mp hu
    refine ⟨a ∪ U, mem_powerset.mpr (union_subset hax (hus.trans sdiff_subset)),
      extend ha (hne a ha) subset_union_left (grow hk ?_), grow hl ?_⟩
    · exact subset_sdiff.mpr ⟨subset_union_right, (subset_sdiff.mp hus).2⟩
    · intro i hi
      simp only [mem_sdiff, mem_union] at hi ⊢
      tauto

lemma join_pack (hne : ∀ a ∈ H, a.Nonempty) (hk : Pack H X k) (hl : Pack H Y l)
    (hxy : Disjoint X Y) : Pack H (X ∪ Y) (k+l) := by
  induction k generalizing X with
  | zero =>
    rw [zero_add]
    exact grow hl subset_union_right
  | succ k ih =>
    obtain ⟨a,ha,hax,h'⟩ := pick hk
    rw [Nat.succ_add]
    apply extend ha (hne a ha) (hax.trans subset_union_left)
    apply grow (ih h' (Disjoint.mono_left sdiff_subset hxy))
    exact union_subset (sdiff_subset_sdiff subset_union_left (Subset.refl _))
      (subset_sdiff.mpr ⟨subset_union_right, (Disjoint.mono_left hax hxy).symm⟩)

lemma layer (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬Pack H W (k+1)) (hl : l ≤ k) :
    total H W k + total H W (l+1) ≤ total H W l := by
  let A := fun X => Pack H X l
  let B := fun X => Pack H X (k-l)
  have hA : ∀ ⦃X Y⦄, X ⊆ Y → A X → A Y := fun _ _ hs h => grow h hs
  have hB : ∀ ⦃X Y⦄, X ⊆ Y → B X → B Y := fun _ _ hs h => grow h hs
  have h1 : total H W k ≤ cnt W (fun X => A X ∧ B (W \ X)) := by
    refine le_trans ?_ (cube W A B hA hB)
    exact cnt_le fun X _ h => split_pack hne (show Pack H X (l + (k-l)) by
      rwa [Nat.add_sub_of_le hl])
  have h2 : total H W (l+1) ≤ cnt W (fun X => A X ∧ ¬ B (W \ X)) := by
    apply cnt_le
    intro X hx h
    refine ⟨le_trans (Nat.le_succ _) h, ?_⟩
    intro hy
    have hj := join_pack hne h hy (disjoint_sdiff_self_right : Disjoint X (W \ X))
    rw [show l+1+(k-l) = k+1 by omega] at hj
    exact hp (grow hj (union_subset hx sdiff_subset))
  exact (Nat.add_le_add h1 h2).trans_eq (cnt_split W A (fun X => B (W \ X)))

lemma baseline (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬Pack H W (k+1)) :
    (k+1) * total H W k ≤ 2 ^ W.card := by
  have acc : ∀ l ≤ k+1, l * total H W k + total H W l ≤ total H W 0 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      have h2 := layer hne hp (l := l) (by omega)
      rw [Nat.succ_mul]
      omega
  have h0 : total H W 0 = 2 ^ W.card := by
    simp [total, cnt, Pack]
  have := acc (k+1) le_rfl
  rw [h0] at this
  exact le_trans (Nat.le_add_right _ _) this

end Retain

namespace Retain
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y W e : Finset V}
  {u v w : V} {k l q : ℕ}

def small (H : Finset (Finset V)) := H.filter fun e => e.card ≤ 2

lemma shrink (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬Pack H W (k+2))
    (hq : Pack (small H) W (q+1)) :
    ∃ (G : Finset (Finset V)) (Y : Finset V), Y.card + 1 = W.card ∧
      (∀ e ∈ G, e.Nonempty) ∧ (¬Pack G Y (k+1)) ∧ Pack (small G) Y q ∧
      total H W (k+1) ≤ total G Y k := by
  obtain ⟨e,he,hs,hr⟩ := pick hq
  obtain ⟨he,he2⟩ := mem_filter.mp he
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
    refine ⟨fusion H R v k, insert v R, ?_, hne', h0', ?_, hW ▸ hc⟩
    · exact (show (insert v R).card + 1 = (insert v (insert w R)).card by
        rw [card_insert_of_notMem hwv, card_insert_of_notMem hw, card_insert_of_notMem hv]).trans
          (congrArg Finset.card hW)
    · apply grow (X := R) _ (subset_insert _ _)
      apply change_edges hr
      intro a ha hax
      obtain ⟨ha,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨core ha hax, h2⟩
  · have he1 : e.card = 1 := by have := card_pos.mpr hn; omega
    obtain ⟨v,rfl⟩ := card_eq_one.mp he1
    let R := W \ {v}
    have hv : v ∉ R := by simp [R]
    have hW : insert v R = W := by simpa only [R, insert_union, singleton_union] using hU
    refine ⟨H, R, (card_insert_of_notMem hv).symm.trans (congrArg Finset.card hW),
      hne, h0, hr, ?_⟩
    have hc : total H (insert v R) (k+1) ≤ total H R k := by
      have hz := cnt_no h0
      unfold total at *
      rw [cnt_insert hv, show cnt R (fun X => Pack H X (k+1)) = 0 from hz, zero_add]
      exact cnt_le fun _ _ h => drop h
    exact hW ▸ hc

lemma iter (hne : ∀ e ∈ H, e.Nonempty) (hp : ¬Pack H W (k+1))
    (hq : Pack (small H) W q) (hkq : q ≤ k) :
    2 ^ q * (k - q + 1) * total H W k ≤ 2 ^ W.card := by
  induction q generalizing H W k with
  | zero => simpa using baseline hne hp
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      obtain ⟨G, Y, hy, hne', hp', hq', ht⟩ := shrink hne hp hq
      have h := ih hne' hp' hq' (by omega)
      calc
        _ ≤ 2 ^ (q+1) * (k+1-(q+1)+1) * total G Y k := Nat.mul_le_mul_left _ ht
        _ = 2 ^ q * (k-q+1) * total G Y k * 2 := by rw [Nat.succ_sub_succ_eq_sub, pow_succ]; ring
        _ ≤ 2 ^ Y.card * 2 := Nat.mul_le_mul_right _ h
        _ = 2 ^ W.card := by rw [← pow_succ, hy]

lemma on_univ [Fintype V] : H.filter (fun a => a ⊆ (univ : Finset V)) = H := by simp

end Retain

open Retain in
theorem matching_retention_small_edges (n : ℕ) (H : Finset (Finset (Fin n)))
    (hne : ∀ e ∈ H, e.Nonempty) (q : ℕ)
    (hq : q ≤ hypergraph_matching_number (H.filter fun e => e.card ≤ 2)) :
    2 ^ q * (hypergraph_matching_number H - q + 1) *
      ((Finset.univ : Finset (Fin n)).powerset.filter fun X =>
        hypergraph_matching_number (H.filter fun e => e ⊆ X) =
          hypergraph_matching_number H).card ≤ 2 ^ n := by
  let p := hypergraph_matching_number H
  have hk : ¬ Pack H Finset.univ (p+1) := by
    unfold Pack
    rw [on_univ]
    exact Nat.not_succ_le_self _
  have hs : Pack (small H) Finset.univ q := by
    unfold Pack
    rw [on_univ]
    exact hq
  have hqp : q ≤ p := by
    have h' : Pack H Finset.univ q := change_edges hs (fun a ha _ => (Finset.mem_filter.mp ha).1)
    unfold Pack at h'
    rwa [on_univ] at h'
  have h := iter hne hk hs hqp
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
  intro X hx
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, he.ge⟩
