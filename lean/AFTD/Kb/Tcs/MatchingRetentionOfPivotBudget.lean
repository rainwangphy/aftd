import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber
import AFTD.Kb.Tcs.MatchingRetentionPairContraction
import AFTD.Kb.Tcs.MatchingRetentionSmallEdges

/-!
# matching_retention_of_pivot_budget

Topic: combinatorics   Node: b6855e855922

Provenance: helper lemma. OP-4566, conditional deduction from the proposed statement matching_retention_pivot_budget. The hypothesis is explicit and independent of a proof of the local rule.

For a hypergraph with nonempty edges on n points, the local vertex rule Retain.Budget.Local on subsets of these points implies the sharp retention bound. The local rule only concerns saturated instances of minimum edge size at least three. It asks to delete a vertex and add at most half the independent subsets made dependent by that vertex, preserving the rank bound and providing full complementary matchings for those left over.
-/

namespace Retain.Budget
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y R W : Finset V}
  {p : ℕ} {v : V}

lemma augment (hn : ¬ Pack H W (p+1)) (hx : ¬ Pack H (W \ X) p) :
    ¬ Pack (insert X H) W (p+1) := by
  intro h
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  by_cases hX : X ∈ M
  · apply hx
    refine pack_iff.mpr ⟨M.erase X, by have := card_erase_add_one hX; omega, ?_, ?_⟩
    · intro a ha
      obtain ⟨ha',ha⟩ := mem_erase.mp ha
      exact ⟨(mem_insert.mp (hm a ha).1).resolve_left ha',
        subset_sdiff.mpr ⟨(hm a ha).2, hd a ha X hX ha'⟩⟩
    · exact fun a ha b hb => hd a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
  · apply hn
    refine pack_iff.mpr ⟨M, hc, ?_, hd⟩
    intro a ha
    exact ⟨(mem_insert.mp (hm a ha).1).resolve_left (fun he => hX (he ▸ ha)),(hm a ha).2⟩

lemma close (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (ht : Pack H W p) :
    ∃ G, H ⊆ G ∧ (∀ a ∈ G, a.Nonempty) ∧ ¬ Pack G W (p+1) ∧
      ∀ X ⊆ W, ¬ Pack G X 1 → Pack G (W \ X) p := by
  classical
  let S := (H ∪ W.powerset).powerset.filter fun A =>
    H ⊆ A ∧ (∀ a ∈ A, a.Nonempty) ∧ ¬ Pack A W (p+1)
  have ho : H ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr subset_union_left,Subset.refl _,hne,hp⟩
  obtain ⟨G,hG,hmax⟩ := exists_max_image S Finset.card ⟨_,ho⟩
  obtain ⟨hs,hg,hen,hgp⟩ := mem_filter.mp hG
  refine ⟨G,hg,hen,hgp,?_⟩
  intro X hx hx'
  by_contra hf
  have hxne : X.Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty.mp h0, sdiff_empty] at hf
    exact hf (change_edges ht fun _ ha _ => hg ha)
  have hX : X ∉ G := fun ha => hx' (extend ha hxne (Subset.refl _) pack_zero)
  have hi : insert X G ∈ S := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset
      (mem_union_right _ (mem_powerset.mpr hx)) (mem_powerset.mp hs)),
      hg.trans (subset_insert _ _), ?_, augment hgp hf⟩
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hxne
    · exact hen a ha
  have := hmax _ hi
  rw [card_insert_of_notMem hX] at this
  omega

lemma reflected (H : Finset (Finset V)) (W : Finset V) (p : ℕ) :
    total H W p = cnt W (fun X => Pack H (W \ X) p) := by
  unfold total cnt
  rw [card_filter,card_filter]
  refine sum_bij' (fun X _ => W \ X) (fun X _ => W \ X)
    (fun _ _ => mem_powerset.mpr sdiff_subset) (fun _ _ => mem_powerset.mpr sdiff_subset)
    (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx))
    (fun _ hx => Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)) ?_
  intro X hx
  rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hx)]

lemma count_le (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) :
    total H W p ≤ cnt W (fun X => ¬ Pack H X 1) := by
  rw [reflected]
  apply cnt_le
  intro X hx h1 h2
  exact hp (grow (join_pack hne h1 h2 disjoint_sdiff_self_left)
    (union_subset sdiff_subset hx))

def boundary (H : Finset (Finset V)) (W : Finset V) (v : V) :=
  (W.erase v).powerset.filter fun X => ¬ Pack H X 1 ∧ Pack H (insert v X) 1

lemma account (hv : v ∈ W) (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1))
    (hs : ∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) p)
    (U : Finset (Finset V)) (hu : 2 * U.card ≤ (boundary H W v).card)
    (hrest : ∀ X ∈ boundary H W v, X ∉ U → Pack (H ∪ U) (W.erase v \ X) p) :
    total H W p ≤ 2 * total (H ∪ U) (W.erase v) p := by
  let R := W.erase v
  have hw : insert v R = W := insert_erase hv
  have hv' : v ∉ R := notMem_erase _ _
  have h1 := count_le hne hp
  have h2 : cnt W (fun X => ¬ Pack H X 1) =
      cnt R (fun X => ¬ Pack H X 1) + cnt R (fun X => ¬ Pack H (insert v X) 1) := by
    rw [← hw, cnt_insert hv']
  have h3 : (boundary H W v).card + cnt R (fun X => ¬ Pack H (insert v X) 1) =
      cnt R (fun X => ¬ Pack H X 1) := by
    have hh := cnt_split R (fun X => ¬ Pack H X 1) (fun X => Pack H (insert v X) 1)
    have heq : cnt R (fun X => ¬ Pack H X 1 ∧ ¬ Pack H (insert v X) 1) =
        cnt R (fun X => ¬ Pack H (insert v X) 1) := by
      refine le_antisymm (cnt_le fun _ _ h => h.2) (cnt_le ?_)
      exact fun X _ h => ⟨fun hx => h (grow hx (subset_insert _ _)),h⟩
    rw [heq] at hh
    exact hh
  have h4 : cnt R (fun X => ¬ Pack H X 1) ≤ total (H ∪ U) R p + U.card := by
    rw [reflected]
    unfold cnt
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro X hx
    obtain ⟨hx,hn⟩ := mem_filter.mp hx
    by_cases hxu : X ∈ U
    · exact mem_union.mpr (Or.inr hxu)
    apply mem_union.mpr
    left
    refine mem_filter.mpr ⟨hx,?_⟩
    by_cases htop : Pack H (insert v X) 1
    · exact hrest X (mem_filter.mpr ⟨hx,hn,htop⟩) hxu
    have ht := hs (insert v X) ((insert_subset_insert v (mem_powerset.mp hx)).trans hw.subset) htop
    have he : W \ insert v X = R \ X := by
      rw [← hw, insert_sdiff_insert, sdiff_insert_of_notMem hv']
    rw [he] at ht
    exact change_edges ht (fun _ ha _ => mem_union.mpr (Or.inl ha))
  change total H W p ≤ 2 * total (H ∪ U) R p
  omega


def Local (V : Type) [DecidableEq V] : Prop :=
  ∀ (H : Finset (Finset V)) (W : Finset V) (p : ℕ), W.Nonempty →
    (∀ a ∈ H, a.Nonempty) → (∀ a ∈ H, a ⊆ W → 3 ≤ a.card) →
    (¬ Pack H W (p+1)) → (∀ X ⊆ W, ¬ Pack H X 1 → Pack H (W \ X) p) →
    ∃ v ∈ W, ∃ U ⊆ boundary H W v, 2 * U.card ≤ (boundary H W v).card ∧
      ¬ Pack (H ∪ U) (W.erase v) (p+1) ∧
      ∀ X ∈ boundary H W v, X ∉ U → Pack (H ∪ U) (W.erase v \ X) p

lemma reduces (h : Local V) (n : ℕ) (hw : W.card = n)
    (hne : ∀ a ∈ H, a.Nonempty) (hp : ¬ Pack H W (p+1)) :
    2 ^ p * total H W p ≤ 2 ^ n := by
  induction n generalizing W H p with
  | zero =>
    cases p with
    | zero =>
      simpa [hw] using baseline hne hp
    | succ k =>
      have h0 : ¬Pack H W (k+1) := by
        intro h1
        obtain ⟨a,ha,hs,_⟩ := pick h1
        have ht := card_pos.mpr ((hne a ha).mono hs)
        omega
      rw [cnt_no h0,mul_zero]
      exact Nat.zero_le _
  | succ n ih =>
    cases p with
    | zero => simpa [hw] using baseline hne hp
    | succ p =>
      by_cases ht : Pack H W (p+1)
      swap
      · rw [cnt_no ht,mul_zero]
        exact Nat.zero_le _
      obtain ⟨G, hg, hn, hg0, hs⟩ := close hne hp ht
      have hord : total H W (p+1) ≤ total G W (p+1) :=
        cnt_le fun X _ hx => change_edges hx (fun _ ha _ => hg ha)
      apply le_trans (Nat.mul_le_mul_left _ hord)
      by_cases hm : ∀ a ∈ G, a ⊆ W → 3 ≤ a.card
      · obtain ⟨v,hv,U,hu,hc,hg',hr⟩ :=
          h G W (p+1) (card_pos.mp (by omega)) hn hm hg0 hs
        have hn' : ∀ a ∈ G ∪ U, a.Nonempty := by
          intro a ha
          rcases mem_union.mp ha with ha | ha
          · exact hn a ha
          by_contra hem
          have hh := (mem_filter.mp (hu ha)).2.2
          rw [not_nonempty_iff_eq_empty.mp hem] at hh
          obtain ⟨b,hb,hb',_⟩ := pick hh
          have hsmall := card_le_card hb'
          have hlarge := hm b hb (hb'.trans (by simp [hv]))
          change b.card ≤ ({v} : Finset V).card at hsmall
          rw [card_singleton] at hsmall
          omega
        have hc' := account hv hn hg0 hs U hc hr
        have hw' : (W.erase v).card = n := by have := card_erase_add_one hv; omega
        have hres := ih hw' hn' hg'
        calc
          _ ≤ 2 ^ (p+1) * (2 * total (G ∪ U) (W.erase v) (p+1)) := Nat.mul_le_mul_left _ hc'
          _ = 2 ^ (p+1) * total (G ∪ U) (W.erase v) (p+1) * 2 := by ring
          _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right _ hres
          _ = _ := (pow_succ (2 : ℕ) n).symm
      · push Not at hm
        obtain ⟨a,ha,has,hac⟩ := hm
        have hq : Pack (small G) W (0+1) :=
          extend (mem_filter.mpr ⟨ha, Nat.le_of_lt_succ hac⟩) (hn a ha) has pack_zero
        obtain ⟨K,Y,hy,hk,hk0,_,hh⟩ := shrink hn hg0 hq
        have hin := ih (show Y.card = n by omega) hk hk0
        calc
          _ ≤ 2 ^ (p+1) * total K Y p := Nat.mul_le_mul_left _ hh
          _ = 2 ^ p * total K Y p * 2 := by rw [pow_succ]; ring
          _ ≤ 2 ^ n * 2 := Nat.mul_le_mul_right _ hin
          _ = _ := (pow_succ (2 : ℕ) n).symm

end Retain.Budget

open Retain in
theorem matching_retention_of_pivot_budget (n : ℕ) (H : Finset (Finset (Fin n)))
    (hne : ∀ e ∈ H, e.Nonempty) (hbudget : Retain.Budget.Local (Fin n)) :
    2 ^ hypergraph_matching_number H *
      ((Finset.univ : Finset (Fin n)).powerset.filter fun X =>
        hypergraph_matching_number (H.filter fun e => e ⊆ X) =
          hypergraph_matching_number H).card ≤ 2 ^ n := by
  have h0 : ¬Pack H Finset.univ (hypergraph_matching_number H + 1) := by
    unfold Pack
    rw [on_univ]
    exact Nat.not_succ_le_self _
  have h := Retain.Budget.reduces hbudget n (by simp) hne h0
  refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_)) h
  intro X hx
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hx, he.ge⟩
