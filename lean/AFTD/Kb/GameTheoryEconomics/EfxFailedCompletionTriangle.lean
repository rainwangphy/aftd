import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.ExistsMinimallyEnviedSubset
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# efx_failed_completion_triangle

Topic: fair_division   Node: eb5dc60d7caa

Provenance: original. Related work: OP-7, counterexample conditions. The minimal-envied-subset argument follows arXiv:2002.05119, Observation 6 and Corollary 7, using the AFTD helper exists_minimally_envied_subset. Compare the two-set exchange for ordered profiles in https://itsdavis.com/solved-conjectures/results/efx-additive-goods/ . This test uses no ordering or rank assumption.

For a positive number n of agents, suppose a partial EFX allocation of nonnegative additive goods admits no complete EFX allocation giving every agent at least her starting utility. Then there is another partial EFX allocation improving all utilities weakly and leaving at least one good unused, with the following properties. Call a bundle safe if every agent covers all its one-good deletions at the new utility. For any two distinct agents and any unused good, their two bundles plus that good contain a safe bundle which is strictly preferred by someone, but by neither of them. At the same allocation there are three agents with pairwise incomparable families of strictly preferred safe bundles. For each pair, each agent strictly desires some safe bundle the other does not strictly desire.
-/

set_option maxHeartbeats 950000
namespace EfxLocal
open Finset
variable {n m : ℕ}
abbrev Table (n m : ℕ) := Fin n → Finset (Fin m)
variable (u : Fin n → Fin m → ℝ) (X : Table n m)
abbrev v (i : Fin n) := additive_valuation (u i)
def ok (T : Finset (Fin m)) := ∀ i, ∀ g ∈ T, v u i (T.erase g) ≤ v u i (X i)
def valid := is_partial_allocation X ∧ ∀ i, ok u X (X i)
def free (g : Fin m) : Prop := ∀ i, g ∉ X i
def more (T : Finset (Fin m)) := ∃ i, v u i (X i) < v u i T
def peak := ∀ Y : Table n m, is_partial_allocation Y → (∀ i, ok u X (Y i)) →
  (∀ i, v u i (X i) ≤ v u i (Y i)) →
  (∀ i, v u i (Y i) ≤ v u i (X i)) ∧ (∑ i, (Y i).card) ≤ ∑ i, (X i).card
lemma mono (hu : ∀ i g, 0 ≤ u i g) (i) {A B : Finset (Fin m)} (sub : A ⊆ B) :
    v u i A ≤ v u i B := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => hu i j)
lemma chosen (hx : valid u X) :
    ∃ Y, valid u Y ∧ (∀ i, v u i (X i) ≤ v u i (Y i)) ∧ peak u Y := by
  classical
  let W (Y : Table n m) := ∑ i, v u i (Y i)
  let C (Y : Table n m) := ∑ i, (Y i).card
  let F := univ.filter (fun Y : Table n m => valid u Y ∧ ∀ i, v u i (X i) ≤ v u i (Y i))
  have nn : F.Nonempty := ⟨X,mem_filter.mpr ⟨mem_univ _,hx,fun _ => le_rfl⟩⟩
  obtain ⟨Z,hz,opt⟩ := F.exists_max_image W nn
  let G := F.filter (fun Y => W Z ≤ W Y)
  obtain ⟨Y,hy,card⟩ := G.exists_max_image C ⟨Z,mem_filter.mpr ⟨hz,le_rfl⟩⟩
  obtain ⟨mem,le⟩ := mem_filter.mp hy
  obtain ⟨valY,low⟩ := (mem_filter.mp mem).2
  refine ⟨Y,valY,low,?_⟩
  intro A dis fit ge
  have ha : A ∈ F := mem_filter.mpr ⟨mem_univ _,⟨dis,
    fun j i g hg => (fit j i g hg).trans (ge i)⟩,fun i => (low i).trans (ge i)⟩
  have sum : W Y ≤ W A := sum_le_sum (fun i _ => ge i)
  refine ⟨fun i => ?_,card _ (mem_filter.mpr ⟨ha,le.trans sum⟩)⟩
  by_contra! h
  have lt : W Y < W A := sum_lt_sum (fun i _ => ge i) ⟨i,mem_univ _,h⟩
  exact not_lt_of_ge ((opt _ ha).trans le) lt

lemma single (hx : valid u X) (opt : peak u X) (i) {g} (hg : free X g)
    {T} (sub : T ⊆ insert g (X i)) (fit : ok u X T)
    (le : v u i (X i) ≤ v u i T) : v u i T ≤ v u i (X i) ∧ T.card ≤ (X i).card := by
  let Y := Function.update X i T
  have atI : Y i = T := Function.update_self _ _ _
  have eq (j) (hj : j ≠ i) : Y j = X j := Function.update_of_ne hj _ _
  have dis (j) (hj : j ≠ i) : Disjoint T (X j) := by
    apply disjoint_left.mpr
    intro h ht hxj
    rcases mem_insert.mp (sub ht) with rfl|hh
    · exact hg j hxj
    exact disjoint_left.mp (hx.1 _ _ (Ne.symm hj)) hh hxj
  have dy : is_partial_allocation Y := by
    intro j k ne
    by_cases hj : j = i
    · subst j;rw [atI,eq _ (Ne.symm ne)];exact dis k (Ne.symm ne)
    rw [eq _ hj]
    by_cases hk : k = i
    · subst k;rw [atI]; exact (dis j hj).symm
    rw [eq _ hk];exact hx.1 _ _ ne
  have h (j) : ok u X (Y j) ∧ v u j (X j) ≤ v u j (Y j) ∧ (X j).card ≤ (Y j).card ∨ j = i := by
    by_cases hj : j = i
    · exact Or.inr hj
    rw [eq _ hj]
    exact Or.inl ⟨hx.2 j,le_rfl,le_rfl⟩
  have ok' (j) : ok u X (Y j) ∧ v u j (X j) ≤ v u j (Y j) := by
    rcases h j with h|rfl
    · exact ⟨h.1,h.2.1⟩
    rw [atI];exact ⟨fit,le⟩
  obtain ⟨hi,cs⟩ := opt Y dy (fun j => (ok' j).1) (fun j => (ok' j).2)
  refine ⟨by simpa only [atI] using hi i,?_⟩
  by_contra! lt
  have le' (j) (_ : j ∈ univ) : (X j).card ≤ (Y j).card := by
    rcases h j with h|rfl
    · exact h.2.2
    rw [atI];exact lt.le
  exact not_lt_of_ge cs (sum_lt_sum le' ⟨i,mem_univ _,by rw [atI];exact lt⟩)

lemma two (hx : valid u X) (opt : peak u X) {i j} (ne : i ≠ j) {g} (hg : free X g)
    {T U} (hT : T ⊆ insert g (X i ∪ X j)) (hU : U ⊆ insert g (X i ∪ X j))
    (hdis : Disjoint T U) (t : ok u X T) (q : ok u X U)
    (le : v u i (X i) ≤ v u i T) (lt : v u j (X j) < v u j U) : False := by
  let Y := fun k => if k = i then T else if k = j then U else X k
  have di (k) (ki : k ≠ i) (kj : k ≠ j) : Disjoint (insert g (X i ∪ X j)) (X k) := by
    simp [disjoint_insert_left, hg k,disjoint_union_left,hx.1 i k (Ne.symm ki),
      hx.1 j k (Ne.symm kj)]
  have dis : is_partial_allocation Y := by
    intro k l h
    unfold Y
    split_ifs with a b c d e f m <;>
      first | contradiction | exact hdis | exact hdis.symm |
       exact (di _ (by grind) (by grind)).mono_left hT |
       exact (di _ (by grind) (by grind)).mono_left hU |
       exact ((di _ (by grind) (by grind)).mono_left hT).symm |
       exact ((di _ (by grind) (by grind)).mono_left hU).symm |
       exact hx.1 _ _ h | grind
  have good (k) : ok u X (Y k) ∧ v u k (X k) ≤ v u k (Y k) := by
    unfold Y
    split_ifs with a b
    · subst k;exact ⟨t,le⟩
    · subst k;exact ⟨q,lt.le⟩
    exact ⟨hx.2 _,le_rfl⟩
  have b := (opt Y dis (fun k => (good k).1) (fun k => (good k).2)).1 j
  rw [show Y j = U by simp [Y,Ne.symm ne]] at b
  exact not_lt_of_ge b lt
end EfxLocal
namespace EfxLocal
open Finset
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (X : Table n m)
lemma minimal {D} (h : more u X D) :
    ∃ T ⊆ D, more u X T ∧ ok u X T :=
  exists_minimally_envied_subset u (fun i => v u i (X i)) D h
lemma demand (hu : ∀ i g, 0 ≤ u i g) (hx : valid u X) (opt : peak u X)
    (i) {g} (hg : free X g) :
    ∃ T ⊆ insert g (X i), more u X T ∧ ok u X T ∧ v u i T ≤ v u i (X i) := by
  have sub := subset_insert g (X i)
  have h : more u X (insert g (X i)) := by
    by_contra no
    have fit : ok u X (insert g (X i)) := by
      intro j h _
      apply (mono u hu j (erase_subset _ _)).trans
      exact le_of_not_gt fun lt => no ⟨j,lt⟩
    have h' := (single u X hx opt i hg (Subset.refl _) fit (mono _ hu i sub)).2
    rw [card_insert_of_notMem (hg i)] at h'
    omega
  obtain ⟨T,ht,hm,ok⟩ := minimal u X h
  refine ⟨T,ht,hm,ok,?_⟩
  by_contra! greater
  exact not_lt_of_ge (single u X hx opt i hg ht ok greater.le).1 greater

lemma foreign (hu : ∀ i g, 0 ≤ u i g) (hx : valid u X) (opt : peak u X)
    {i j} (ne : i ≠ j) {g} (hg : free X g)
    (h : ∀ T ⊆ insert g (X i ∪ X j), more u X T → ok u X T →
      v u i (X i) < v u i T ∨ v u j (X j) < v u j T) :
    ∃ T ⊆ insert g (X i), v u j (X j) < v u j T ∧
      v u i T ≤ v u i (X i) ∧ v u i (X j) < v u i (X i) := by
  obtain ⟨T,ht,hm,ok,le⟩ := demand u X hu hx opt i hg
  have sub := ht.trans (insert_subset_insert g (subset_union_left (s₁:=X i) (s₂:=X j)))
  have win := (h T sub hm ok).resolve_left (not_lt_of_ge le)
  refine ⟨T,ht,win,le,?_⟩
  by_contra! gt
  have dis : Disjoint (X j) T := by
    apply Disjoint.mono_right ht
    simp [disjoint_insert_right,hg j,hx.1 j i (Ne.symm ne)]
  exact two u X hx opt ne hg (subset_union_right.trans (subset_insert _ _))
    sub dis (hx.2 j) ok gt win

lemma trim (hu : ∀ i g, 0 ≤ u i g) {i j} {g} {P}
    (h : ∀ T ⊆ insert g (X i ∪ X j), more u X T → ok u X T →
      v u i (X i) < v u i T ∨ v u j (X j) < v u j T)
    (hp : P ⊆ X i ∪ X j) (hi : v u i (X i) < v u i P) (hj : v u j P ≤ v u j (X j)) :
    ∃ A ⊆ P, ok u X A ∧ v u i (X i) < v u i A := by
  obtain ⟨A,ha,hw,ok⟩ := minimal u X (D:=P) ⟨i,hi⟩
  exact ⟨A,ha,ok,(h A (ha.trans (hp.trans (subset_insert _ _))) hw ok).resolve_right
    (not_lt_of_ge ((mono u hu _ ha).trans hj))⟩

lemma exchange {i j} (ne : i ≠ j) (hx : valid u X) {g} (hg : free X g)
    {T U : Finset (Fin m)} (ht : T ⊆ insert g (X i)) (hu : U ⊆ insert g (X j))
    (gt : g ∈ T) (gu : g ∈ U) :
    let A := (X i \ T) ∪ U.erase g
    A ⊆ X i ∪ X j ∧ ∀ k, v u k A + v u k T = v u k (X i) + v u k U := by
  have su : U.erase g ⊆ X j := by
    intro a ha
    exact (mem_insert.mp (hu (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
  have st : T.erase g ⊆ X i := by
    intro a ha
    exact (mem_insert.mp (ht (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
  refine ⟨union_subset_union sdiff_subset su,fun k => ?_⟩
  have dis : Disjoint (X i \ T) (U.erase g) := (hx.1 _ _ ne).mono sdiff_subset su
  have he : (X i \ T) = X i \ T.erase g := by
    ext a
    by_cases h : a = g
    · subst a;simp [hg i]
    simp [h]
  have ht' : v u k (X i \ T) + v u k (T.erase g) = v u k (X i) := by
    rw [he];exact sum_sdiff st
  unfold v at *
  rw [additive_valuation_erase_of_mem _ _ _ gt] at ht'
  have hv : additive_valuation (u k) ((X i \ T) ∪ U.erase g) =
      additive_valuation (u k) (X i \ T) + additive_valuation (u k) (U.erase g) :=
    sum_union dis
  rw [hv,additive_valuation_erase_of_mem _ _ _ gu]
  linarith
end EfxLocal
namespace EfxLocal
open Finset
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (X : Table n m)
lemma no_pair (hu : ∀ i g, 0 ≤ u i g) (hx : valid u X) (opt : peak u X)
    {i j} (ne : i ≠ j) {g} (hg : free X g) :
    ∃ T ⊆ insert g (X i ∪ X j), more u X T ∧ ok u X T ∧
      v u i T ≤ v u i (X i) ∧ v u j T ≤ v u j (X j) := by
  by_contra! no
  have h (T) (ht : T ⊆ insert g (X i ∪ X j)) (hm : more u X T) (ok : ok u X T) :
      v u i (X i) < v u i T ∨ v u j (X j) < v u j T := by
    exact or_iff_not_imp_left.mpr fun le => no T ht hm ok (le_of_not_gt le)
  have h' (T) (ht : T ⊆ insert g (X j ∪ X i)) (hm : more u X T) (ok : ok u X T) :
      v u j (X j) < v u j T ∨ v u i (X i) < v u i T :=
    (h T (by rwa [union_comm]) hm ok).symm
  obtain ⟨T,ht,jt,it,ij⟩ := foreign u X hu hx opt ne hg h
  obtain ⟨U,hU,iu,ju,ji⟩ := foreign u X hu hx opt (Ne.symm ne) hg h'
  have gt : g ∈ T := by
    by_contra hn
    have sub : T ⊆ X i := by
      intro k hk
      rcases mem_insert.mp (ht hk) with rfl|hh
      · exact (hn hk).elim
      exact hh
    exact not_lt_of_ge ((mono u hu j sub).trans ji.le) jt
  have gu : g ∈ U := by
    by_contra hn
    have sub : U ⊆ X j := by
      intro k hk
      rcases mem_insert.mp (hU hk) with rfl|hh
      · exact (hn hk).elim
      exact hh
    exact not_lt_of_ge ((mono u hu i sub).trans ij.le) iu
  let P := (X i \ T) ∪ U.erase g
  let Q := (X j \ U) ∪ T.erase g
  obtain ⟨p,hp⟩ := exchange u X ne hx hg ht hU gt gu
  obtain ⟨q,hq⟩ := exchange u X (Ne.symm ne) hx hg hU ht gu gt
  obtain ⟨A,ha,oka,wa⟩ := trim u X hu h p (by linarith [hp i]) (by linarith [hp j])
  obtain ⟨B,hb,okb,wb⟩ := trim u X hu h' q (by linarith [hq j]) (by linarith [hq i])
  have dis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x h1 h2
    rcases mem_union.mp h1 with h1|h1 <;> rcases mem_union.mp h2 with h2|h2
    · exact disjoint_left.mp (hx.1 _ _ ne) (mem_sdiff.mp h1).1 (mem_sdiff.mp h2).1
    · exact (mem_sdiff.mp h1).2 (mem_erase.mp h2).2
    · exact (mem_sdiff.mp h2).2 (mem_erase.mp h1).2
    have xi := (mem_insert.mp (ht (mem_erase.mp h2).2)).resolve_left (mem_erase.mp h2).1
    have xj := (mem_insert.mp (hU (mem_erase.mp h1).2)).resolve_left (mem_erase.mp h1).1
    exact disjoint_left.mp (hx.1 _ _ ne) xi xj
  exact two u X hx opt ne hg ((ha.trans p).trans (subset_insert _ _))
    ((hb.trans q).trans (by rw [union_comm];exact subset_insert _ _))
    (dis.mono ha hb) oka okb wa.le wb

lemma triangle {α β : Type*} [Fintype α] [Nonempty α] (F : α → Finset β)
    (h : ∀ i j, ∃ k, ∃ T ∈ F k, T ∉ F i ∧ T ∉ F j) :
    ∃ i j k, (¬ F i ⊆ F j ∧ ¬ F j ⊆ F i) ∧
      (¬ F i ⊆ F k ∧ ¬ F k ⊆ F i) ∧ (¬ F j ⊆ F k ∧ ¬ F k ⊆ F j) := by
  classical
  obtain ⟨i,-,oi⟩ := univ.exists_max_image (fun i => (F i).card) univ_nonempty
  let R := univ.filter (fun j => ¬ F j ⊆ F i)
  obtain ⟨a,T,ht,ni,-⟩ := h i i
  obtain ⟨j,hj,oj⟩ := R.exists_max_image (fun j => (F j).card)
    ⟨a,mem_filter.mpr ⟨mem_univ _,fun sub => ni (sub ht)⟩⟩
  have nji := (mem_filter.mp hj).2
  obtain ⟨k,U,hu,ui,uj⟩ := h i j
  have nki : ¬ F k ⊆ F i := fun s => ui (s hu)
  have nkj : ¬ F k ⊆ F j := fun s => uj (s hu)
  have hk : k ∈ R := mem_filter.mpr ⟨mem_univ _,nki⟩
  refine ⟨i,j,k,⟨fun a => ?_,nji⟩,⟨fun a => ?_,nki⟩,fun a => ?_,nkj⟩
  · exact nji (eq_of_subset_of_card_le a (oi j (mem_univ _))).symm.le
  · exact nki (eq_of_subset_of_card_le a (oi k (mem_univ _))).symm.le
  exact nkj (eq_of_subset_of_card_le a (oj k hk)).symm.le
end EfxLocal
open Finset EfxLocal

theorem efx_failed_completion_triangle {n m : ℕ} (hn : 0 < n)
    (u : Fin n → Fin m → ℝ) (hu : ∀ i g, 0 ≤ u i g)
    (X : Fin n → Finset (Fin m)) (hd : is_partial_allocation X)
    (hs : ∀ i j, i ≠ j → ∀ g ∈ X j, additive_valuation (u i) ((X j).erase g) ≤
      additive_valuation (u i) (X i))
    (hno : ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i,
        additive_valuation (u i) (X i) ≤ additive_valuation (u i) (bundle_of σ i)) :
    ∃ Y : Fin n → Finset (Fin m),
      let V := fun i => additive_valuation (u i)
      let safe := fun T : Finset (Fin m) => ∀ i, ∀ g ∈ T, V i (T.erase g) ≤ V i (Y i)
      let diff := fun i j => ∃ T, safe T ∧ V i (Y i) < V i T ∧ V j T ≤ V j (Y j)
      is_partial_allocation Y ∧ (∀ i, safe (Y i)) ∧
      (∀ i, V i (X i) ≤ V i (Y i)) ∧ (∃ g, ∀ i, g ∉ Y i) ∧
      (∀ g, (∀ i, g ∉ Y i) → ∀ i j, i ≠ j →
        ∃ T ⊆ insert g (Y i ∪ Y j), (∃ k, V k (Y k) < V k T) ∧ safe T ∧
          V i T ≤ V i (Y i) ∧ V j T ≤ V j (Y j)) ∧
      ∃ i j k, (diff i j ∧ diff j i) ∧ (diff i k ∧ diff k i) ∧ (diff j k ∧ diff k j) := by
  classical
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hx : valid u X := by
    refine ⟨hd,fun j i g hg => ?_⟩
    by_cases h : i = j
    · subst j
      exact EfxLocal.mono u hu i (erase_subset _ _)
    exact hs i j h g hg
  obtain ⟨Y,hy,ge,opt⟩ := chosen u X hx
  have spare : ∃ g, ∀ i, g ∉ Y i := by
    by_contra! h
    choose σ hσ using h
    have eq (i) : bundle_of σ i = Y i := by
      ext g
      constructor
      · intro he
        have hi : σ g = i := (mem_filter.mp he).2
        exact hi ▸ hσ g
      intro hg
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_contra hn
      exact disjoint_left.mp (hy.1 _ _ hn) (hσ g) hg
    apply hno
    refine ⟨σ,?_,fun i => by rw [eq];exact ge i⟩
    intro i j _ g hg
    rw [eq] at hg
    rw [eq,eq]
    exact hy.2 j i g hg
  refine ⟨Y,hy.1,hy.2,ge,spare,fun g hg i j h => no_pair u Y hu hy opt h hg,?_⟩
  let F := fun i => univ.filter fun T => ok u Y T ∧ v u i (Y i) < v u i T
  obtain ⟨g,hg⟩ := spare
  have cover (i j) : ∃ k, ∃ T ∈ F k, T ∉ F i ∧ T ∉ F j := by
    have obtainT : ∃ T, more u Y T ∧ ok u Y T ∧
        v u i T ≤ v u i (Y i) ∧ v u j T ≤ v u j (Y j) := by
      by_cases h : i = j
      · subst j
        obtain ⟨T,_,hm,hs,h⟩ := demand u Y hu hy opt i hg
        exact ⟨T,hm,hs,h,h⟩
      obtain ⟨T,_,rest⟩ := no_pair u Y hu hy opt h hg
      exact ⟨T,rest⟩
    obtain ⟨T,⟨k,lt⟩,ht,hi,hj⟩ := obtainT
    exact ⟨k,T,mem_filter.mpr ⟨mem_univ _,ht,lt⟩,fun h => not_lt_of_ge hi (mem_filter.mp h).2.2,
      fun h => not_lt_of_ge hj (mem_filter.mp h).2.2⟩
  have witness {i j} (h : ¬ F i ⊆ F j) :
      ∃ T, ok u Y T ∧ v u i (Y i) < v u i T ∧ v u j T ≤ v u j (Y j) := by
    obtain ⟨T,hi,hj⟩ := not_subset.mp h
    obtain ⟨ht,lt⟩ := (mem_filter.mp hi).2
    exact ⟨T,ht,lt,le_of_not_gt (fun h => hj (mem_filter.mpr ⟨mem_univ _,ht,h⟩))⟩
  obtain ⟨i,j,k,⟨a,b⟩,⟨c,d⟩,x,y⟩ := EfxLocal.triangle F cover
  exact ⟨i,j,k,⟨witness a,witness b⟩,⟨witness c,witness d⟩,witness x,witness y⟩
