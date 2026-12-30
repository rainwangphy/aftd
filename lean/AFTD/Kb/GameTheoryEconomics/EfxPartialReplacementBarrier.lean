import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.IsEfxGoods
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_partial_replacement_barrier

Topic: fair_division   Node: c0d1909021c8

Provenance: original. Related work: OP-7, first conditions stage. Assignment interpretation of partial EFX with floors. Compare arXiv:2612.45371, Theorem 9 and the jointly vacant pair threshold of Definition 5.

Take nonnegative additive values, arbitrary real utility floors, an agent e and a disjoint partial allocation seating EVERY agent on her own bundle at her floor or higher and covering every deletion from all slots. Assume no complete EFX assignment meets all floors. Then there exist disjoint partial slots X legal and maximal in the following sense. The regular agents (all except e) accept their slots at their floors and against every deletion from all slots. Some permutation of X seats all agents at their floors or higher and covers deletions from all slots. Among such legal menus, if all regular utilities weakly improve on X, none increases strictly and the cardinality of slot E=X(e) cannot increase. The unused set G is nonempty. Let S be the least group containing e closed under acceptance of nonvacant slots, with acceptance hereafter meaning the floor and deletion tests on every slot except e. A permutation seating everyone at their floors or higher against ALL slots can fix all agents outside S. Some agent in S accepts E. No agent in S accepts an outside slot. Each regular agent values her own bundle at least as much as E and at least as much as G. For every subset T of E union G, if all regular agents cover every deletion from T and some regular strictly prefers T to her own bundle, no agent in S accepts T. For each g in G such a T exists inside E plus g containing g, strictly preferred by someone outside S.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 3600
namespace EfxReach
open Finset
variable {n m : ℕ}
variable (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ) (e : Fin n) (X : Table n m)
def safe (T : Finset (Fin m)) : Prop :=
  ∀ i, i ≠ e → ∀ g ∈ T, additive_valuation (u i) (T.erase g) ≤ additive_valuation (u i) (X i)
def want (T : Finset (Fin m)) : Prop :=
  ∃ i, i ≠ e ∧ additive_valuation (u i) (X i) < additive_valuation (u i) T
def best : Prop :=
  ∀ Y, legal u f e Y →
    (∀ i, i ≠ e → additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i)) →
    (∀ i, i ≠ e → additive_valuation (u i) (Y i) ≤ additive_valuation (u i) (X i)) ∧
      (Y e).card ≤ (X e).card
lemma fixed (hx : legal u f e X) :
    ∃ p : Equiv.Perm (Fin n), (∀ i, efx_slot_accepts u f X univ i (X (p i))) ∧
      ∀ i, i ∉ group u f X e → p i = i := by
  classical
  obtain ⟨_,diag,p,hp⟩ := hx
  let S := group u f X e
  have sp (i) (hi : i ∈ S) : p i ∈ S := by
    by_cases he : p i = e
    · rw [he];exact inside u f X e
    exact stable u f X e i hi _ he (restrict u f X e (hp i))
  let q (i : Fin n) := if i ∈ S then p i else i
  have inj : Function.Injective q := by
    intro i j h
    unfold q at h
    split_ifs at h with a b b
    · exact p.injective h
    · exact (b (h ▸ sp i a)).elim
    · exact (a (h.symm ▸ sp j b)).elim
    exact h
  let q' := Equiv.ofBijective q (Finite.injective_iff_bijective.mp inj)
  refine ⟨q',fun i => ?_,fun i hi => if_neg hi⟩
  change efx_slot_accepts u f X univ i (X (q i))
  unfold q
  split_ifs with hi
  · exact hp i
  exact diag i (by rintro rfl;exact hi (inside u f X i))

lemma separate (hd : is_partial_allocation X) {T : Finset (Fin m)}
    (ht : T ⊆ X e ∪ spare X) : is_partial_allocation (Function.update X e T) := by
  have dis (j) (ne : e ≠ j) : Disjoint T (X j) := by
    apply disjoint_left.mpr
    intro g hg hj
    rcases mem_union.mp (ht hg) with h|h
    · exact disjoint_left.mp (hd e j ne) h hj
    exact (mem_filter.mp h).2 j hj
  intro i j ne
  by_cases hi : i = e
  · subst i
    rw [Function.update_self,Function.update_of_ne (Ne.symm ne)]
    exact dis j ne
  rw [Function.update_of_ne hi]
  by_cases hj : j = e
  · subst j;rw [Function.update_self];exact (dis i (Ne.symm hi)).symm
  rw [Function.update_of_ne hj]
  exact hd i j ne

lemma vacancy (opt : best u f e X)
    {Y : Table n m} (hy : legal u f e Y) (same : ∀ i, i ≠ e → Y i = X i) :
    (Y e).card ≤ (X e).card ∧ ∀ i, i ≠ e →
      additive_valuation (u i) (Y e) ≤ additive_valuation (u i) (X i) := by
  refine ⟨(opt Y hy (fun i hi => by rw [same i hi])).2,fun k hk => ?_⟩
  by_contra! h
  have h' := h
  rw [← same k hk] at h'
  let Z := fun i => Y (Equiv.swap k e i)
  have eq : Z k = Y e := by simp [Z]
  have ge (i) (hi : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Z i) := by
    by_cases hki : i = k
    · subst i;rw [eq];exact h.le
    rw [show Z i = X i by simpa [Z,Equiv.swap_apply_of_ne_of_ne hki hi] using same i hi]
  have le := (opt Z (switch u f e hy k h') ge).1 k hk
  rw [eq] at le
  exact (not_lt_of_ge le) h

lemma base (hx : legal u f e X) : ∃ a ∈ group u f X e, efx_slot_accepts u f X (univ.erase e) a (X e) := by
  obtain ⟨p,hp,out⟩ := fixed u f e X hx
  let a := p.symm e
  have ha : p a = e := p.apply_symm_apply _
  have mem : a ∈ group u f X e := by
    by_contra h
    have he : a = e := (out _ h).symm.trans ha
    apply h;rw [he];exact inside u f X e
  exact ⟨a,mem,by rw [← show X (p a) = X e by rw [ha]];exact restrict u f X e (hp a)⟩

lemma change_vacancy (hu : ∀ i g, 0 ≤ u i g) (hx : legal u f e X) (opt : best u f e X)
    {T} (sub : T ⊆ X e ∪ spare X) (hs : safe u e X T)
    {a} (ha : a ∈ group u f X e) (ok : efx_slot_accepts u f X (univ.erase e) a T) :
    T.card ≤ (X e).card ∧ ¬ want u e X T := by
  let Y := Function.update X e T
  have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (X i) :=
    EfxReach.update u f X e (restrict u f X e (hx.2.1 i hi)) (hs i hi)
  have same (i) (hi : i ≠ e) : Y i = X i := Function.update_of_ne hi _ _
  have hy : legal u f e Y := ⟨separate e X hx.1 sub,
    fun i hi => by rw [same _ hi];exact diag i hi,
    (efx_slot_augment u hu f X e T diag).mpr ⟨a,ha,ok⟩⟩
  obtain ⟨le,no⟩ := vacancy u f e X opt hy same
  rw [show Y e = T from Function.update_self _ _ _] at le no
  exact ⟨le,fun ⟨i,hi,h⟩ => (not_lt_of_ge (no i hi)) h⟩

lemma outside (hx : legal u f e X) {T} {i} (hi : i ≠ e)
    (win : additive_valuation (u i) (X i) < additive_valuation (u i) T)
    (rej : ∀ a ∈ group u f X e, ¬efx_slot_accepts u f X (univ.erase e) a T) :
    i ∉ group u f X e :=
  fun h => rej i h (restrict u f X e (transfer u f X (hx.2.1 i hi) win.le))

lemma replace (hu : ∀ i g, 0 ≤ u i g) (hx : legal u f e X) (opt : best u f e X)
    {T} (sub : T ⊆ spare X) (hs : safe u e X T)
    (rej : ∀ a ∈ group u f X e, ¬efx_slot_accepts u f X (univ.erase e) a T) :
    ¬ want u e X T := by
  rintro ⟨b,hb,win⟩
  have bo := outside u f e X hx hb win rej
  obtain ⟨p,hp,out⟩ := fixed u f e X hx
  let Y := Function.update X b T
  have atB : Y b = T := Function.update_self _ _ _
  have same (i) (hi : i ≠ b) : Y i = X i := Function.update_of_ne hi _ _
  have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) := by
    have h := EfxReach.update u f X b (restrict u f X b (hx.2.1 i hi)) (hs i hi)
    by_cases h' : i = b
    · subst i; rw [atB];exact transfer u f Y h win.le
    rw [same i h']; exact h
  have feasible (i) : efx_slot_accepts u f Y univ i (Y (p i)) := by
    by_cases hi : i ∈ group u f X e
    · have hpi : p i ≠ b := by
        intro h; exact bo ((p.injective (h.trans (out b bo).symm)) ▸ hi)
      rw [same _ hpi]
      apply EfxReach.update u f X b (restrict u f X b (hp i))
      intro g hg
      rw [additive_valuation_erase_of_mem _ _ _ hg]
      apply (sub_le_self _ (hu i g)).trans
      by_contra! lt
      exact rej i hi (restrict u f X e (transfer u f X (hp i) lt.le))
    rw [out i hi]
    exact diag i (by rintro rfl;exact hi (inside u f X i))
  have hy : legal u f e Y := ⟨separate b X hx.1 (sub.trans subset_union_right),diag,p,feasible⟩
  have ge (i) (_ : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
    by_cases hi : i = b
    · subst i;rw [atB];exact win.le
    rw [same _ hi]
  have le := (opt Y hy ge).1 b hb
  rw [atB] at le
  exact not_lt_of_ge le win

lemma minimal {D} (hw : want u e X D) :
    ∃ T ⊆ D, safe u e X T ∧ want u e X T := by
  classical
  let F := D.powerset.filter (want u e X)
  obtain ⟨T,ht,opt⟩ := F.exists_min_image card
    ⟨D,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),hw⟩⟩
  obtain ⟨hd,good⟩ := mem_filter.mp ht
  refine ⟨T,mem_powerset.mp hd,?_,good⟩
  intro i hi g hg
  by_contra! h
  exact (not_lt_of_ge (opt (T.erase g) (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp hd)),i,hi,h⟩)))
    (card_erase_lt_of_mem hg)
end EfxReach
open Finset EfxReach

theorem efx_partial_replacement_barrier {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 ≤ u i g) (f : Fin n → ℝ) (e : Fin n) (X₀ : Fin n → Finset (Fin m))
    (hd : is_partial_allocation X₀)
    (hs : ∀ i, efx_slot_accepts u f X₀ Finset.univ i (X₀ i))
    (hno : ¬ ∃ σ, is_efx_goods u σ ∧ ∀ i, f i ≤ additive_valuation (u i) (bundle_of σ i)) :
    ∃ X : Fin n → Finset (Fin m),
      let S := EfxReach.group u f X e
      let G := EfxReach.spare X
      let V := fun i => additive_valuation (u i)
      let A := efx_slot_accepts u f X (Finset.univ.erase e)
      EfxReach.legal u f e X ∧ EfxReach.best u f e X ∧ G.Nonempty ∧ e ∈ S ∧
      (∃ p : Equiv.Perm (Fin n), (∀ i, efx_slot_accepts u f X Finset.univ i (X (p i))) ∧
        ∀ i, i ∉ S → p i = i) ∧
      (∃ a ∈ S, A a (X e)) ∧
      (∀ a ∈ S, ∀ j, j ∉ S → ¬ A a (X j)) ∧
      (∀ i, i ≠ e → V i (X e) ≤ V i (X i) ∧ V i G ≤ V i (X i)) ∧
      (∀ T ⊆ X e ∪ G, EfxReach.safe u e X T → EfxReach.want u e X T →
        ∀ a ∈ S, ¬ A a T) ∧
      ∀ g ∈ G, ∃ T ⊆ insert g (X e), g ∈ T ∧ EfxReach.safe u e X T ∧
        (∃ i, i ∉ S ∧ V i (X i) < V i T) ∧ ∀ a ∈ S, ¬ A a T := by
  classical
  obtain ⟨X,hx,opt⟩ := efx_regular_vacancy_maximal u f e X₀ hd hs
  let S := group u f X e
  let G := spare X
  let V := fun i => additive_valuation (u i)
  let A := efx_slot_accepts u f X (univ.erase e)
  have he : e ∈ S := inside u f X e
  have reject (T) (sub : T ⊆ X e ∪ G) (ok : safe u e X T) (win : want u e X T)
      (a) (ha : a ∈ S) (acc : A a T) : False :=
    (change_vacancy u f e X hu hx opt sub ok ha acc).2 win
  have low := (vacancy u f e X opt hx (fun _ _ => rfl)).2
  have orig := base u f e X hx
  refine ⟨X,hx,opt,nonempty_iff_ne_empty.mpr (fun h => hno (covers u f e hx h)),
    he,fixed u f e X hx,orig,?_,?_,reject,?_⟩
  · intro a ha j hj acc
    exact hj (stable u f X e a ha j (by rintro rfl;exact hj he) acc)
  · intro i hi
    refine ⟨low i hi,?_⟩
    by_contra! h
    obtain ⟨T,sub,ok,win⟩ := EfxReach.minimal u e X (D:=G) ⟨i,hi,h⟩
    exact EfxReach.replace u f e X hu hx opt sub ok
      (reject T (sub.trans subset_union_right) ok win) win
  intro g hg
  let D := insert g (X e)
  have ex : X e ⊆ D := subset_insert _ _
  have sub : D ⊆ X e ∪ G := insert_subset (mem_union_right _ hg) subset_union_left
  have nmem : g ∉ X e := (mem_filter.mp hg).2 e
  have not_safe : ¬ safe u e X D := by
    intro ok
    obtain ⟨a,ha,acc⟩ := orig
    have le : V a (X e) ≤ V a D :=
      sum_le_sum_of_subset_of_nonneg ex (fun j _ _ => hu a j)
    have ok' : A a D := ⟨acc.1.trans le,fun j hj k hk => (acc.2 j hj k hk).trans le⟩
    have bound := (change_vacancy u f e X hu hx opt sub ok ha ok').1
    rw [show D.card = (X e).card + 1 from card_insert_of_notMem nmem] at bound
    omega
  unfold EfxReach.safe at not_safe
  push Not at not_safe
  obtain ⟨i,hi,x,hx',lt⟩ := not_safe
  obtain ⟨T,hT,ok,win⟩ := EfxReach.minimal u e X (D:=D.erase x) ⟨i,hi,lt⟩
  have hTD := hT.trans (erase_subset _ _)
  have rej := reject T (hTD.trans sub) ok win
  obtain ⟨j,hj,hwin⟩ := win
  refine ⟨T,hTD,?_,ok,⟨j,outside u f e X hx hj hwin rej,hwin⟩,rej⟩
  by_contra hn
  have subset : T ⊆ X e := by
    intro k hk
    rcases mem_insert.mp (hTD hk) with rfl|hh
    · exact (hn hk).elim
    exact hh
  have le : V j T ≤ V j (X e) :=
    sum_le_sum_of_subset_of_nonneg subset (fun k _ _ => hu j k)
  exact (not_lt_of_ge (le.trans (low j hj))) hwin
