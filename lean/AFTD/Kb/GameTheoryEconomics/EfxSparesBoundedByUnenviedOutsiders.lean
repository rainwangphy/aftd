import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.FiniteAssignmentClosedVacancy
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.AdditiveValuationEraseOfMem

/-!
# efx_spares_bounded_by_unenvied_outsiders

Topic: fair_division   Node: f221110ad16c

Provenance: helper lemma. OP-7 IN-3602, N35. Adapt the distinct-source path of arXiv:1907.04596, Section 2, to the two simultaneous seatings of a table with a distinguished slot and prescribed floors. Compare arXiv:2102.10654 for ordinary partial EFX.

Fix strictly positive additive item values for n agents on m goods, arbitrary real floors f, a distinguished agent e, and a table X of bundles, satisfying EfxReach.legal u f e X and EfxReach.best u f e X. In other words the bundles are disjoint, agents other than e accept their own seats, and a permutation serves all agents. Acceptance requires the floor and all one-good deletion tests. For every other legal table weakly improving all agents other than e in their own positions, none of those agents strictly improves and the seat at e is no larger in cardinality. Then the number of goods in EfxReach.spare X is at most the number of agents j outside EfxReach.group u f X e such that every i distinct from e values X(j) at most as much as X(i). The group starts at e and closes under acceptance of non-e seats using the floors and deletion tests on all non-e seats.
-/

set_option maxHeartbeats 1500000
namespace EfxSparePath
open Finset EfxReach
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
  (X : Table n m) (e : Fin n)
abbrev atOld (a : Fin n) (T : Finset (Fin m)) := efx_slot_accepts u f X (univ.erase e) a T
def accepts (T : Finset (Fin m)) : Prop := ∃ a ∈ group u f X e, atOld u f X e a T
def gain (i : Fin n) (T : Finset (Fin m)) : Prop :=
  i ∉ group u f X e ∧ safe u e X T ∧ ¬ accepts u f X e T ∧
  additive_valuation (u i) (X i) < additive_valuation (u i) T
def allowed (i : Fin n) (T : Finset (Fin m)) : Prop :=
  T = X i ∨ gain u f X e i T

lemma close (hu : ∀ i g, 0 ≤ u i g)
    (hx : legal u f e X) (opt : best u f e X) (Y : Table n m)
    (hd : is_partial_allocation Y)
    (rest : ∀ i, i ≠ e → allowed u f X e i (Y i))
    (ok : safe u e X (Y e)) (acc : accepts u f X e (Y e)) :
    (∀ i, i ≠ e → Y i = X i) ∧ ¬ want u e X (Y e) := by
  classical
  let S := group u f X e
  have same (i) (hi : i ∈ S) (ne : i ≠ e) : Y i = X i := by
    rcases rest i ne with eq|w
    · exact eq
    exact (w.1 hi).elim
  have ge (i) (ne : i ≠ e) : additive_valuation (u i) (X i) ≤ additive_valuation (u i) (Y i) := by
    rcases rest i ne with eq|w
    · rw [eq]
    exact w.2.2.2.le
  have diag (i) (hi : i ≠ e) : efx_slot_accepts u f Y univ i (Y i) := by
    apply transfer u f Y (B:=X i) _ (ge i hi)
    refine ⟨(hx.2.1 _ hi).1,fun j _ => ?_⟩
    by_cases hj : j = e
    · subst j;exact ok i hi
    rcases rest j hj with eq|w
    · rw [eq];exact (hx.2.1 _ hi).2 j (mem_univ _)
    exact w.2.1 i hi
  let R := fun i j => efx_slot_accepts u f Y univ i (Y j)
  have hall : ∃ p : Equiv.Perm (Fin n), ∀ i, R i (p i) := by
    apply finite_assignment_closed_vacancy R e diag
    intro B he hc
    by_contra! no
    have step (i) (hi : i ∈ B ∩ S) (V) (ha : atOld u f X e i V) :
        efx_slot_accepts u f Y univ i V := by
      have lift (T) (ht : additive_valuation (u i) V ≤ additive_valuation (u i) T)
          (ht' : additive_valuation (u i) (Y e) ≤ additive_valuation (u i) T) :
          efx_slot_accepts u f Y univ i T := by
        refine ⟨ha.1.trans ht,fun j _ g hg => ?_⟩
        by_cases hj : j = e
        · subst j
          rw [additive_valuation_erase_of_mem _ _ _ hg]
          exact (sub_le_self _ (hu i g)).trans ht'
        rcases rest j hj with eq|w
        · rw [eq] at hg ⊢
          exact (ha.2 j (mem_erase.mpr ⟨hj,mem_univ _⟩) g hg).trans ht
        rw [additive_valuation_erase_of_mem _ _ _ hg]
        apply (sub_le_self _ (hu i g)).trans
        by_contra! lt
        have le := ht.trans lt.le
        exact w.2.2.1 ⟨i,(mem_inter.mp hi).2,ha.1.trans le,
          fun k hk x h => (ha.2 k hk x h).trans le⟩
      rcases le_total (additive_valuation (u i) (Y e)) (additive_valuation (u i) V) with le|le
      · exact lift _ le_rfl le
      exact (no i (mem_inter.mp hi).1 (lift _ le le_rfl)).elim
    have hs : closed u f X e (B ∩ S) := by
      intro i hi j ne h
      have sj := stable u f X e _ (mem_inter.mp hi).2 j ne h
      refine mem_inter.mpr ⟨hc i (mem_inter.mp hi).1 j ne ?_,sj⟩
      unfold R
      rw [same j sj ne]
      exact step i hi _ h
    obtain ⟨a,ha,h⟩ := acc
    have hB : a ∈ B ∩ S := (mem_filter.mp ha).2 (B ∩ S)
      (mem_inter.mpr ⟨he,inside u f X e⟩) hs
    exact no a (mem_inter.mp hB).1 (step a hB _ h)
  have hy : legal u f e Y := ⟨hd,diag,hall⟩
  have eq (i) (ne : i ≠ e) : Y i = X i := by
    rcases rest i ne with h|w
    · exact h
    exact (not_lt_of_ge ((opt Y hy ge).1 i ne) w.2.2.2).elim
  exact ⟨eq,fun ⟨i,ne,h⟩ => not_lt_of_ge ((vacancy u f e X opt hy eq).2 i ne) h⟩

def trail (R : Finset (Fin n)) (W : Finset (Fin m)) (l q : Fin n) : Prop :=
  ∃ Y : Table n m, is_partial_allocation Y ∧ W ⊆ spare Y ∧ Y q = X l ∧
    (∀ i, i ≠ q → allowed u f X e i (Y i)) ∧ (∀ i, i ∉ R → Y i = X i)

lemma start (hx : legal u f e X) (R : Finset (Fin n)) (W : Finset (Fin m))
    (hw : W ⊆ spare X) (l : Fin n) : trail u f X e R W l l :=
  ⟨X,hx.1,hw,rfl,fun _ _ => Or.inl rfl,fun _ _ => rfl⟩

lemma fill {R W l q} (h : trail u f X e R W l q) {L} (hsw : L ⊆ W)
    {T} (ht : T ⊆ X l ∪ (W \ L)) :
    ∃ Y : Table n m, is_partial_allocation Y ∧ L ⊆ spare Y ∧ Y q = T ∧
      (∀ i, i ≠ q → allowed u f X e i (Y i)) ∧ (∀ i, i ∉ R → i ≠ q → Y i = X i) := by
  obtain ⟨Y,hd,hw,hq,ha,hb⟩ := h
  let Z := Function.update Y q T
  have hz : Z q = T := Function.update_self _ _ _
  have eq (i) (hi : i ≠ q) : Z i = Y i := Function.update_of_ne hi _ _
  have sub : T ⊆ Y q ∪ spare Y := by
    rw [hq]
    exact ht.trans (union_subset_union (Subset.refl _) ((sdiff_subset).trans hw))
  refine ⟨Z,separate q Y hd sub,?_,hz,?_,?_⟩
  · intro x hx
    have old := (mem_filter.mp (hw (hsw hx))).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun i => ?_⟩
    by_cases hi : i = q
    · subst i;rw [hz]
      intro hh
      apply old q
      rw [hq]
      exact (mem_union.mp (ht hh)).resolve_right (fun bad => (mem_sdiff.mp bad).2 hx)
    rw [eq i hi];exact old i
  · intro i hi;rw [eq i hi];exact ha _ hi
  intro i h hi;rw [eq i hi];exact hb i h

lemma extend {R W l q} (h : trail u f X e R W l q) (hq : q ∈ R)
    {L} (hsw : L ⊆ W) {T} (ht : T ⊆ X l ∪ (W \ L))
    {b} (hb : b ∉ R) (win : gain u f X e b T) :
    trail u f X e (insert b R) (L) b q := by
  obtain ⟨Y,hd,hw,eq,ha,hs⟩ := fill u f X e h hsw ht
  let p := Equiv.swap b q
  have ne : b ≠ q := by rintro rfl;exact hb hq
  have pb : p b = q := Equiv.swap_apply_left _ _
  have pq : p q = b := Equiv.swap_apply_right _ _
  have ps (i) (ib : i ≠ b) (iq : i ≠ q) : p i = i := Equiv.swap_apply_of_ne_of_ne ib iq
  refine ⟨fun i => Y (p i),fun i j hij => hd _ _ (p.injective.ne hij),?_,?_,?_,?_⟩
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,fun i => (mem_filter.mp (hw hx)).2 (p i)⟩
  · change Y (p q) = X b;rw [pq];exact hs b hb ne
  · intro i hi
    change allowed u f X e i (Y (p i))
    by_cases ib : i = b
    · subst i;rw [pb,eq];exact Or.inr win
    rw [ps i ib hi];exact ha i hi
  intro i hi
  have ib : i ≠ b := fun h => hi (mem_insert.mpr (Or.inl h))
  have ir : i ∉ R := fun h => hi (mem_insert.mpr (Or.inr h))
  have iq : i ≠ q := by rintro rfl;exact ir hq
  change Y (p i) = X i;rw [ps i ib iq];exact hs i ir iq
end EfxSparePath
namespace EfxSparePath
open Finset EfxReach
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
  (X : Table n m) (e : Fin n)

lemma wants_spare (hu : ∀ i g, 0 < u i g)
    (hx : legal u f e X) (opt : best u f e X)
    (W : Finset (Fin m)) (hw : W ⊆ spare X) (l : Fin n)
    (g : Fin m) (hg : g ∈ W) :
    want u e X (insert g (X l)) := by
  classical
  have nn (i j) := (hu i j).le
  have fresh := (mem_filter.mp (hw hg)).2
  have wants : want u e X (insert g (X l)) := by
    by_cases h : l = e
    · subst l
      by_contra no
      have safeD : safe u e X (insert g (X e)) := by
        intro i hi j hj
        rw [additive_valuation_erase_of_mem _ _ _ hj]
        apply (sub_le_self _ (nn i j)).trans
        by_contra! lt
        exact no ⟨i,hi,lt⟩
      obtain ⟨a,ha,acc⟩ := base u f e X hx
      have le : additive_valuation (u a) (X e) ≤ additive_valuation (u a) (insert g (X e)) :=
        sum_le_sum_of_subset_of_nonneg (subset_insert _ _) (fun j _ _ => nn a j)
      have sub : insert g (X e) ⊆ X e ∪ spare X :=
        insert_subset (mem_union_right _ (hw hg)) subset_union_left
      have hsize := (change_vacancy u f e X nn hx opt sub safeD ha
        ⟨acc.1.trans le,fun j hj k hk => (acc.2 j hj k hk).trans le⟩).1
      rw [card_insert_of_notMem (fresh e)] at hsize
      omega
    refine ⟨l,h,?_⟩
    simp only [additive_valuation,sum_insert (fresh l)]
    exact lt_add_of_pos_left _ (hu l g)
  exact wants
lemma chooseStep (hu : ∀ i g, 0 < u i g)
    (hx : legal u f e X) (opt : best u f e X)
    (R : Finset (Fin n)) (he : e ∈ R)
    (W : Finset (Fin m)) (l : Fin n) (allT : ∀ q ∈ R, trail u f X e R W l q)
    (L : Finset (Fin m)) (hsw : L ⊆ W)
    (D) (sub : D ⊆ X l ∪ (W \ L)) (wants : want u e X D) :
    ∃ b, b ∉ R ∧ b ∉ group u f X e ∧ ∀ q ∈ R, trail u f X e (insert b R) L b q := by
  classical
  have nn (i j) := (hu i j).le
  obtain ⟨T,ht0,ok,win⟩ := EfxReach.minimal u e X wants
  have ht := ht0.trans sub
  have rej : ¬ accepts u f X e T := by
    intro ha
    obtain ⟨Y,hd,_,eq,rest,_⟩ := fill u f X e (allT e he) hsw ht
    exact (close u f X e nn hx opt Y hd rest (eq.symm ▸ ok) (eq.symm ▸ ha)).2 (eq.symm ▸ win)
  obtain ⟨b,ne,lt⟩ := win
  have out := outside u f e X hx ne lt (fun i hi acc => rej ⟨i,hi,acc⟩)
  have inc : gain u f X e b T := ⟨out,ok,rej,lt⟩
  suffices fresh : b ∉ R from ⟨b,fresh,out,fun q hq => EfxSparePath.extend u f X e (allT q hq) hq hsw ht fresh inc⟩
  intro hb
  obtain ⟨Y,hd,_,eq,rest,_⟩ := fill u f X e (allT b hb) hsw ht
  have ye : Y e = X e := by
    rcases rest e (Ne.symm ne) with h|w
    · exact h
    exact (w.1 (inside u f X e)).elim
  have ok' : safe u e X (Y e) := by
    rw [ye];exact fun i hi => (hx.2.1 i hi).2 e (mem_univ _)
  have acc' : accepts u f X e (Y e) := by rw [ye];exact base u f e X hx
  have rest' (i) (_ : i ≠ e) : allowed u f X e i (Y i) := by
    by_cases h : i = b
    · subst i;rw [eq];exact Or.inr inc
    exact rest i h
  have old := (close u f X e nn hx opt Y hd rest' ok' acc').1 b ne
  exact (ne_of_lt lt) (congrArg (additive_valuation (u b)) (old.symm.trans eq))
end EfxSparePath
open Finset EfxReach EfxSparePath

theorem efx_spares_bounded_by_unenvied_outsiders {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : Fin n → Finset (Fin m))
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X) :
    (EfxReach.spare X).card ≤
      (Finset.univ.filter fun j => j ∉ EfxReach.group u f X e ∧
        ∀ i, i ≠ e → additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i)).card := by
  classical
  let S := group u f X e
  let U := univ.filter fun j => j ∉ S ∧
    ∀ i, i ≠ e → additive_valuation (u i) (X j) ≤ additive_valuation (u i) (X i)
  have bound (k : ℕ) (W : Finset (Fin m)) (hw : W ⊆ spare X)
      (R : Finset (Fin n)) (he : e ∈ R) (l : Fin n)
      (paths : ∀ q ∈ R, trail u f X e R W l q)
      (delay : n + 1 ≤ R.card + k) :
      W.card + (if want u e X (X l) then 1 else 0) ≤ (U \ R).card := by
    induction k generalizing W R l with
    | zero =>
      have cap : R.card ≤ n := by simpa using card_le_univ R
      omega
    | succ k ih =>
      have step (L : Finset (Fin m)) (hsw : L ⊆ W) (D)
          (sub : D ⊆ X l ∪ (W \ L)) (win : want u e X D) :
          L.card + 1 ≤ (U \ R).card := by
        obtain ⟨b,hb,out,ext⟩ := chooseStep u f X e hu hx opt R he W l paths L hsw D sub win
        have paths' (q) (hq : q ∈ insert b R) : trail u f X e (insert b R) L b q := by
          rcases mem_insert.mp hq with rfl|h
          · exact EfxSparePath.start u f X e hx _ _ (hsw.trans hw) _
          exact ext _ h
        have le := ih L (hsw.trans hw) (insert b R) (mem_insert_of_mem he) b paths'
          (by rw [card_insert_of_notMem hb]; omega)
        have eq : U \ insert b R = (U \ R).erase b := by
          ext x
          simp only [mem_sdiff,mem_insert,mem_erase]
          tauto
        rw [eq] at le
        by_cases env : want u e X (X b)
        · rw [if_pos env] at le
          exact le.trans (card_le_card (erase_subset _ _))
        have bm : b ∈ U \ R := by
          refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,out,fun i hi => ?_⟩,hb⟩
          exact le_of_not_gt (fun h => env ⟨i,hi,h⟩)
        rw [card_erase_of_mem bm] at le
        have pos := card_pos.mpr (show (U \ R).Nonempty from ⟨b,bm⟩)
        omega
      by_cases env : want u e X (X l)
      · rw [if_pos env]
        exact step W (Subset.refl _) _ subset_union_left env
      rw [if_neg env,add_zero]
      rcases W.eq_empty_or_nonempty with rfl|⟨g,hg⟩
      · simp
      have win := wants_spare u f X e hu hx opt W hw l g hg
      have le := step (W.erase g) (erase_subset _ _) _ (insert_subset
        (mem_union_right _ (mem_sdiff.mpr ⟨hg,notMem_erase _ _⟩)) subset_union_left) win
      rw [card_erase_of_mem hg] at le
      omega
  have h := bound (n + 1) (spare X) (Subset.refl _) {e} (mem_singleton_self _) e
    (fun q hq => by
      rw [mem_singleton.mp hq];exact EfxSparePath.start u f X e hx _ _ (Subset.refl _) _)
    (by omega)
  exact (Nat.le_add_right _ _).trans (h.trans (card_le_card sdiff_subset))
