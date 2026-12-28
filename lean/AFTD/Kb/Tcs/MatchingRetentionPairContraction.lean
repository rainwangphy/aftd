import AFTD.Prelude
import AFTD.Kb.Tcs.HypergraphMatchingNumber

/-!
# matching_retention_pair_contraction

Topic: combinatorics   Node: 36f169148b44

Provenance: helper lemma. OP-4566, contraction step for matching_retention_small_edges. Uses the disjoint occurrence inequality in arXiv:1801.05471 Lemma 6 and the counting of unions from OP-87. Experiment 86660.

Let v and w be different points outside a finite set W. Suppose all edges of H are nonempty, the pair {v,w} is an edge, and W together with v and w packs at most k+1 edges of H. Keep the edges in W and add the unions of {v} with all subsets S of W whose complement in W packs fewer than k edges. The new family has nonempty edges and packs at most k on W together with v. At least as many subsets there pack k new edges as subsets of the original ground set pack k+1 old edges.
-/

namespace Retain
variable {V : Type} [DecidableEq V]

private lemma splitCount {a : V} {W : Finset V} (ha : a ∉ W)
    (P : Finset V → Prop) [DecidablePred P] :
    ((insert a W).powerset.filter P).card =
      (W.powerset.filter P).card +
      (W.powerset.filter fun X => P (insert a X)).card := by
  rw [Finset.card_filter, Finset.sum_powerset_insert ha, Finset.card_filter,
    Finset.card_filter]

theorem cube (W : Finset V) (A B : Finset V → Prop) [DecidablePred A] [DecidablePred B]
    (hA : ∀ ⦃X Y⦄, X ⊆ Y → A X → A Y)
    (hB : ∀ ⦃X Y⦄, X ⊆ Y → B X → B Y) :
    (W.powerset.filter fun X => ∃ U ∈ X.powerset, A U ∧ B (X \ U)).card ≤
    (W.powerset.filter fun X => A X ∧ B (W \ X)).card := by
  induction W using Finset.induction_on generalizing A B with
  | empty =>
    apply Finset.card_le_card
    intro X h
    obtain ⟨hx, U, hu, au, bu⟩ := Finset.mem_filter.mp h
    have hx0 : X = ∅ := by simpa using hx
    subst X
    have hu0 : U = ∅ := by simpa using hu
    subst U
    exact Finset.mem_filter.mpr ⟨hx, au, bu⟩
  | @insert a W ha ih =>
    let L := W.powerset.filter fun X => ∃ U ∈ X.powerset, A U ∧ B (insert a (X \ U))
    let R := W.powerset.filter fun X => ∃ U ∈ X.powerset, A (insert a U) ∧ B (X \ U)
    have left := ih A (fun X => B (insert a X)) hA (by
      intro X Y hXY hX
      exact hB (Finset.insert_subset_insert a hXY) hX)
    have right := ih (fun X => A (insert a X)) B (by
      intro X Y hXY hX
      exact hA (Finset.insert_subset_insert a hXY) hX) hB
    have lo : (W.powerset.filter fun X => ∃ U ∈ X.powerset, A U ∧ B (X \ U)) ⊆
        L ∩ R := by
      intro X h
      obtain ⟨hX, U, hu, au, bu⟩ := Finset.mem_filter.mp h
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨hX, U, hu, au, hB (Finset.subset_insert a _) bu⟩,
         Finset.mem_filter.mpr ⟨hX, U, hu, hA (Finset.subset_insert a _) au, bu⟩⟩
    have hi : (W.powerset.filter fun X =>
        ∃ U ∈ (insert a X).powerset, A U ∧ B (insert a X \ U)) ⊆ L ∪ R := by
      intro X h
      obtain ⟨hX, U, hu, au, bu⟩ := Finset.mem_filter.mp h
      have ax := Finset.notMem_of_mem_powerset_of_notMem hX ha
      rw [Finset.powerset_insert] at hu
      rcases Finset.mem_union.mp hu with hU | hU
      · rw [Finset.insert_sdiff_of_notMem X
          (Finset.notMem_of_mem_powerset_of_notMem hU ax)] at bu
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hX, U, hU, au, bu⟩))
      · obtain ⟨T, ht, rfl⟩ := Finset.mem_image.mp hU
        rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ax] at bu
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hX, T, ht, au, bu⟩))
    have r0 : (W.powerset.filter fun X => A X ∧ B (insert a W \ X)) =
        (W.powerset.filter fun X => A X ∧ B (insert a (W \ X))) := by
      apply Finset.filter_congr
      intro X hX
      rw [Finset.insert_sdiff_of_notMem W (Finset.notMem_of_mem_powerset_of_notMem hX ha)]
    have r1 : (W.powerset.filter fun X => A (insert a X) ∧ B (insert a W \ insert a X)) =
        (W.powerset.filter fun X => A (insert a X) ∧ B (W \ X)) := by
      apply Finset.filter_congr
      intro X _
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha]
    rw [splitCount ha, splitCount ha, r0, r1]
    refine (Nat.add_le_add (Finset.card_le_card lo) (Finset.card_le_card hi)).trans ?_
    rw [Nat.add_comm, Finset.card_union_add_card_inter]
    exact Nat.add_le_add left right

end Retain

namespace Retain
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y W e : Finset V}
  {u v w : V} {k l : ℕ}

abbrev Pack (H : Finset (Finset V)) (X : Finset V) (k : ℕ) : Prop :=
  k ≤ hypergraph_matching_number (H.filter fun a => a ⊆ X)

lemma pack_iff : Pack H X k ↔ ∃ M : Finset (Finset V), k ≤ M.card ∧
    (∀ a ∈ M, a ∈ H ∧ a ⊆ X) ∧
    ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b := by
  let S := (H.filter fun a => a ⊆ X).powerset.filter
    fun M => ∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b
  change k ≤ S.sup Finset.card ↔ _
  constructor
  · intro hp
    obtain ⟨M, hm, hmax⟩ := exists_mem_eq_sup S ⟨∅, by simp [S]⟩ Finset.card
    obtain ⟨hs, hd⟩ := mem_filter.mp hm
    exact ⟨M, hmax ▸ hp, fun _ ha => mem_filter.mp (mem_powerset.mp hs ha), hd⟩
  · rintro ⟨M, hc, h, hd⟩
    refine hc.trans (le_sup (s := S) (f := Finset.card) ?_)
    exact mem_filter.mpr ⟨mem_powerset.mpr fun a ha => mem_filter.mpr (h a ha), hd⟩

lemma grow (h : Pack H X k) (hs : X ⊆ Y) : Pack H Y k := by
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  exact pack_iff.mpr ⟨M, hc, fun a ha => ⟨(hm a ha).1, (hm a ha).2.trans hs⟩, hd⟩

lemma change_edges (h : Pack H X k) (hsub : ∀ a ∈ H, a ⊆ X → a ∈ G) : Pack G X k := by
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  exact pack_iff.mpr ⟨M, hc, fun a ha =>
    ⟨hsub a (hm a ha).1 (hm a ha).2, (hm a ha).2⟩, hd⟩

lemma extend (he : e ∈ H) (hne : e.Nonempty) (hs : e ⊆ X) (h : Pack H (X \ e) k) :
    Pack H X (k+1) := by
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  have hdis : ∀ a ∈ M, Disjoint a e := fun a ha => (subset_sdiff.mp (hm a ha).2).2
  have hmem : e ∉ M := by
    obtain ⟨x,hx⟩ := hne
    exact fun he' => disjoint_left.mp (hdis e he') hx hx
  refine pack_iff.mpr ⟨insert e M, by simpa [card_insert_of_notMem hmem] using hc, ?_, ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact ⟨he, hs⟩
    · exact ⟨(hm a ha).1, (hm a ha).2.trans sdiff_subset⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | ha₁ <;> rcases mem_insert.mp hb with rfl | hb
    · exact (hab rfl).elim
    · exact (hdis b hb).symm
    · exact hdis a ha₁
    · exact hd a ha₁ b hb hab

lemma peel (h : Pack H (insert v X) (k+1)) (h0 : ¬ Pack H X (k+1)) :
    ∃ a ∈ H, v ∈ a ∧ a ⊆ insert v X ∧ Pack H (X \ a) k := by
  obtain ⟨M, hc, hm, hd⟩ := pack_iff.mp h
  have hex : ∃ a ∈ M, v ∈ a := by
    by_contra! hn
    exact h0 (pack_iff.mpr ⟨M, hc, fun a ha => ⟨(hm a ha).1,
      (subset_insert_iff_of_notMem (hn a ha)).mp (hm a ha).2⟩, hd⟩)
  obtain ⟨a, ha, hva⟩ := hex
  refine ⟨a, (hm a ha).1, hva, (hm a ha).2, pack_iff.mpr
    ⟨M.erase a, by have := card_erase_add_one ha; omega, ?_, ?_⟩⟩
  · intro b hb
    obtain ⟨hb', hb⟩ := mem_erase.mp hb
    have hba := hd b hb a ha hb'
    have hnb : v ∉ b := fun hvb => disjoint_left.mp hba hvb hva
    exact ⟨(hm b hb).1, subset_sdiff.mpr
      ⟨(subset_insert_iff_of_notMem hnb).mp (hm b hb).2, hba⟩⟩
  · exact fun a' ha' b hb => hd a' (mem_of_mem_erase ha') b (mem_of_mem_erase hb)

lemma drop (h : Pack H (insert v X) (k+1)) : Pack H X k := by
  by_cases h0 : Pack H X (k+1)
  · exact le_trans (Nat.le_succ _) h0
  obtain ⟨a, _, _, _, hp⟩ := peel h h0
  exact grow hp sdiff_subset

lemma pack_zero : Pack H X 0 := Nat.zero_le _


def cnt (W : Finset V) (P : Finset V → Prop) [DecidablePred P] :=
  (W.powerset.filter P).card

abbrev total (H : Finset (Finset V)) (W : Finset V) (k : ℕ) :=
  cnt W fun X => Pack H X k

omit [DecidableEq V] in
lemma cnt_le {P Q : Finset V → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ X ⊆ W, P X → Q X) : cnt W P ≤ cnt W Q := by
  apply card_le_card
  intro X hx
  obtain ⟨hx, hp⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx, h X (mem_powerset.mp hx) hp⟩

lemma cnt_insert (hv : v ∉ W) (P : Finset V → Prop) [DecidablePred P] :
    cnt (insert v W) P = cnt W P + cnt W (fun X => P (insert v X)) :=
  splitCount hv P

lemma cnt_no (hn : ¬Pack H W k) : total H W k = 0 := by
  unfold total cnt
  apply card_eq_zero.mpr
  exact eq_empty_of_forall_notMem fun X h =>
    hn (grow (mem_filter.mp h).2 (mem_powerset.mp (mem_filter.mp h).1))

omit [DecidableEq V] in
lemma cnt_split (W : Finset V) (P Q : Finset V → Prop) [DecidablePred P] [DecidablePred Q] :
    cnt W (fun X => P X ∧ Q X) + cnt W (fun X => P X ∧ ¬ Q X) = cnt W P := by
  unfold cnt
  simpa only [filter_filter] using card_filter_add_card_filter_not (s := W.powerset.filter P) Q

end Retain

namespace Retain
open Finset
variable {V : Type} [DecidableEq V] {H G : Finset (Finset V)} {X Y W e : Finset V}
  {u v w : V} {k l : ℕ}

lemma singles (hv : v ∉ W) (hw : w ∉ W) (hvw : v ≠ w)
    (hne : ∀ a ∈ H, a.Nonempty)
    (hp : ¬Pack H (insert v (insert w W)) (k+2))
    (hw0 : ¬Pack H W (k+1)) :
    cnt W (fun X => Pack H (insert v X) (k+1)) +
    cnt W (fun X => Pack H (insert w X) (k+1)) ≤ total H W k := by
  let A := fun X => Pack H X k
  let B := fun X => ∃ a ∈ H, a ⊆ insert w X
  have hA : ∀ ⦃X Y⦄, X ⊆ Y → A X → A Y := fun _ _ hs h => grow h hs
  have hB : ∀ ⦃X Y⦄, X ⊆ Y → B X → B Y := by
    rintro X Y hs ⟨a,ha,h⟩
    exact ⟨a, ha, h.trans (insert_subset_insert w hs)⟩
  have hwc : cnt W (fun X => Pack H (insert w X) (k+1)) ≤
      cnt W (fun X => A X ∧ B (W \ X)) := by
    refine le_trans ?_ (cube W A B hA hB)
    apply cnt_le
    intro X hx h
    obtain ⟨a, ha, _, hax, hr⟩ := peel h (fun hb => hw0 (grow hb hx))
    refine ⟨X \ a, mem_powerset.mpr sdiff_subset, hr, a, ha, ?_⟩
    intro i hi
    have := hax hi
    simp only [mem_insert, mem_sdiff] at *
    tauto
  have hvc : cnt W (fun X => Pack H (insert v X) (k+1)) ≤
      cnt W (fun X => A X ∧ ¬ B (W \ X)) := by
    apply cnt_le
    intro X hx h
    refine ⟨drop h, ?_⟩
    rintro ⟨a,ha,hax⟩
    apply hp
    apply extend ha (hne a ha) (hax.trans ((insert_subset_insert w sdiff_subset).trans (subset_insert _ _)))
    apply grow h
    intro i hi
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · exact insert_subset_insert v (hx.trans (subset_insert w W)) hi
    · intro hia
      have h' := hax hia
      have hvx : v ∉ X := fun h => hv (hx h)
      have hwx : w ∉ X := fun h => hw (hx h)
      simp only [mem_insert, mem_sdiff] at h' hi
      grind
  rw [Nat.add_comm]
  exact (Nat.add_le_add hwc hvc).trans_eq (cnt_split W A (fun X => B (W \ X)))

def fusion (H : Finset (Finset V)) (W : Finset V) (v : V) (k : ℕ) :=
  (H.filter (fun a => a ⊆ W)) ∪
    ((W.powerset.filter fun a => ¬Pack H (W \ a) k).image (insert v))

lemma core (he : e ∈ H) (hs : e ⊆ W) : e ∈ fusion H W v k :=
  mem_union.mpr (Or.inl (mem_filter.mpr ⟨he, hs⟩))

lemma nonempty (hne : ∀ e ∈ H, e.Nonempty) :
    ∀ e ∈ fusion H W v k, e.Nonempty := by
  intro e he
  rcases mem_union.mp he with h | h
  · exact hne e (mem_filter.mp h).1
  · obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact insert_nonempty _ _

lemma restrict_fusion (hv : v ∉ W) (hs : X ⊆ W) :
    Pack (fusion H W v k) X l ↔ Pack H X l := by
  constructor
  · intro h
    apply change_edges h
    intro a ha hax
    rcases mem_union.mp ha with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (hv (hs (hax (mem_insert_self _ _)))).elim
  · exact fun h => change_edges h fun _ ha hh => core ha (hh.trans hs)

lemma fusion_bound (hv : v ∉ W) (h0 : ¬ Pack H W (k+1)) :
    ¬ Pack (fusion H W v k) (insert v W) (k+1) := by
  intro h
  obtain ⟨e, he, hve, _, hr⟩ :=
    peel h (fun h' => h0 ((restrict_fusion hv (Subset.refl W)).mp h'))
  rcases mem_union.mp he with he | he
  · exact hv ((mem_filter.mp he).2 hve)
  obtain ⟨a, ha, rfl⟩ := mem_image.mp he
  apply (mem_filter.mp ha).2
  exact grow ((restrict_fusion hv sdiff_subset).mp hr)
    (sdiff_subset_sdiff (Subset.refl W) (subset_insert _ _))


lemma fuse_top (hv : v ∉ W) (hw : w ∉ W) (hvw : v ≠ w)
    (hp : ¬Pack H (insert v (insert w W)) (k+2))
    (hx : X ⊆ W) (h : Pack H (insert v (insert w X)) (k+1)) :
    Pack (fusion H W v k) (insert v X) k := by
  by_cases hk : Pack H X k
  · exact grow ((restrict_fusion hv hx).mpr hk) (subset_insert v X)
  cases k with
  | zero => exact (hk pack_zero).elim
  | succ l =>
    obtain ⟨a, ha, hva, hax, hrem⟩ := peel h (fun hh => hk (drop hh))
    have hwa : w ∉ a := by
      intro hw'
      apply hk
      apply grow hrem
      intro i hi
      obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
      exact (mem_insert.mp hi).resolve_left fun hi => hn (hi ▸ hw')
    rw [insert_sdiff_of_notMem X hwa] at hrem
    obtain ⟨b,hb,hwb,hbx,hleft⟩ := peel hrem (fun hh => hk (grow hh sdiff_subset))
    let S := X ∩ (a ∪ b)
    have hab : Disjoint b a := by
      apply disjoint_left.mpr
      intro i hi
      rcases mem_insert.mp (hbx hi) with rfl | hi
      · exact hwa
      · exact (mem_sdiff.mp hi).2
    have hbfull : b ⊆ insert v (insert w W) \ a :=
      subset_sdiff.mpr ⟨hbx.trans ((insert_subset_insert w (sdiff_subset.trans hx)).trans
        (subset_insert _ _)), hab⟩
    have hs : ¬Pack H (W \ S) (l+1) := by
      intro h'
      apply hp
      apply extend ha ⟨v,hva⟩ (hax.trans (insert_subset_insert _ (insert_subset_insert _ hx)))
      apply extend hb ⟨w,hwb⟩ hbfull
      apply grow h'
      intro i hi
      have hiw := (mem_sdiff.mp hi).1
      have hiv : i ≠ v := fun h => hv (h ▸ hiw)
      have hiw' : i ≠ w := fun h => hw (h ▸ hiw)
      have hn := (mem_sdiff.mp hi).2
      have hai := @hax i
      have hbi := @hbx i
      simp only [S, mem_inter, mem_union, mem_insert, mem_sdiff] at hn hai hbi ⊢
      tauto
    have he : insert v S ∈ fusion H W v (l+1) :=
      mem_union.mpr (Or.inr (mem_image.mpr ⟨S,mem_filter.mpr
        ⟨mem_powerset.mpr (inter_subset_left.trans hx), hs⟩,rfl⟩))
    apply extend he (insert_nonempty _ _) (insert_subset_insert v inter_subset_left)
    have hleft' : Pack (fusion H W v (l+1)) ((X \ a) \ b) l :=
      (restrict_fusion hv (sdiff_subset.trans (sdiff_subset.trans hx))).mpr hleft
    apply grow hleft'
    intro i hi
    have hiw : i ∈ W := hx (mem_sdiff.mp (mem_sdiff.mp hi).1).1
    have hiv : i ≠ v := fun h => hv (h ▸ hiw)
    simp only [S, mem_sdiff, mem_inter, mem_insert, mem_union] at hi ⊢
    tauto

lemma avoid (hv : v ∉ W) (hw : w ∉ W)
    (he : {v,w} ∈ H) (hp : ¬ Pack H (insert v (insert w W)) (k+2)) :
    ¬Pack H W (k+1) := by
  intro h
  apply hp
  apply extend he (insert_nonempty _ _) (by simp)
  apply grow h
  intro x hx
  have hxv : x ≠ v := fun h => hv (h ▸ hx)
  have hxw : x ≠ w := fun h => hw (h ▸ hx)
  simp [hxv, hxw, hx]

end Retain

open Retain in
theorem matching_retention_pair_contraction {V : Type} [DecidableEq V]
    (H : Finset (Finset V)) (W : Finset V) (v w : V) (k : ℕ)
    (hv : v ∉ W) (hw : w ∉ W) (hvw : v ≠ w) (he : {v,w} ∈ H)
    (hne : ∀ a ∈ H, a.Nonempty)
    (hp : ¬Pack H (insert v (insert w W)) (k+2)) :
    (∀ a ∈ fusion H W v k, a.Nonempty) ∧
    (¬Pack (fusion H W v k) (insert v W) (k+1)) ∧
    total H (insert v (insert w W)) (k+1) ≤ total (fusion H W v k) (insert v W) k := by
  have h0 := avoid hv hw he hp
  refine ⟨Retain.nonempty hne, fusion_bound hv h0, ?_⟩
  have h1 := singles hv hw hvw hne hp h0
  have h2 : cnt W (fun X => Pack H (insert v (insert w X)) (k+1)) ≤
      cnt W (fun X => Pack (fusion H W v k) (insert v X) k) :=
    cnt_le fun X hx h => fuse_top hv hw hvw hp hx h
  have h3 : total H W k ≤ total (fusion H W v k) W k :=
    cnt_le fun X hx h => (restrict_fusion hv hx).mpr h
  have hv' : v ∉ insert w W := by simp [hvw,hv]
  have hz := cnt_no h0
  unfold total at *
  rw [cnt_insert hv', cnt_insert hw, cnt_insert hw, cnt_insert hv]
  omega
