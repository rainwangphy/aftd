import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxSparesBoundedByUnenviedOutsiders
import AFTD.Kb.GameTheoryEconomics.EfxPartialReplacementBarrier
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.EfxSlotAugment
import AFTD.Kb.GameTheoryEconomics.EfxSlotAccepts
import AFTD.Kb.GameTheoryEconomics.AdditiveValuation
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation

/-!
# efx_spare_path_gains

Topic: fair_division   Node: 92328a9965a2

Provenance: helper lemma. IN-3662, OP-7 stage 2. Helper for efx_additive_exists_of_five_le, arXiv:2208.08782 §4.1 question 2. N38 of the conditions graph. Simultaneous gains on the terminal partition in sources.md. Adapt the proof of efx_spares_bounded_by_unenvied_outsiders.

A positive legal best regular table with spares admits a disjoint table of unchanged regular seats or rejected safe gains, with at least as many gains as initial spares. Slot e holds the original seat of a gaining outsider, and at least one good remains unused.
-/

set_option maxHeartbeats 1700000
set_option maxRecDepth 3600

namespace EfxSpareGains
open Finset EfxReach EfxSparePath
variable {n m : ℕ} (u : Fin n → Fin m → ℝ) (f : Fin n → ℝ)
  (X : Table n m) (e : Fin n)

-- For a spare g, keep the actual offer selected in the path argument.
lemma chooseGain (hu : ∀ i g, 0 < u i g) (hx : legal u f e X) (opt : best u f e X)
    {R : Finset (Fin n)} (he : e ∈ R)
    {W : Finset (Fin m)} (hw : W ⊆ spare X) {l : Fin n}
    (paths : ∀ q ∈ R, trail u f X e R W l q)
    {g} (hg : g ∈ W) :
    ∃ b T, b ∉ R ∧ T ⊆ X l ∪ (W \ W.erase g) ∧ gain u f X e b T := by
  classical
  have nn (i j) := (hu i j).le
  have hsw := erase_subset g W
  have wants := wants_spare u f X e hu hx opt W hw l g hg
  obtain ⟨T,ht0,ok,win⟩ := EfxReach.minimal u e X wants
  have ht : T ⊆ X l ∪ (W \ W.erase g) := ht0.trans (insert_subset
    (mem_union_right _ (mem_sdiff.mpr ⟨hg,notMem_erase _ _⟩)) subset_union_left)
  have rej : ¬ accepts u f X e T := by
    intro ha
    obtain ⟨Y,hd,_,eq,rest,_⟩ := EfxSparePath.fill u f X e (paths e he) hsw ht
    exact (EfxSparePath.close u f X e nn hx opt Y hd rest (eq.symm ▸ ok) (eq.symm ▸ ha)).2
      (eq.symm ▸ win)
  obtain ⟨b,ne,lt⟩ := win
  have out := outside u f e X hx ne lt (fun i hi acc => rej ⟨i,hi,acc⟩)
  have inc : gain u f X e b T := ⟨out,ok,rej,lt⟩
  refine ⟨b,T,?_,ht,inc⟩
  intro hb
  obtain ⟨Y,hd,_,eq,rest,_⟩ := EfxSparePath.fill u f X e (paths b hb) hsw ht
  have ye : Y e = X e := by
    rcases rest e (Ne.symm ne) with h|w
    · exact h
    exact (w.1 (inside u f X e)).elim
  have ok' : safe u e X (Y e) := by
    rw [ye]; exact fun i hi => (hx.2.1 i hi).2 e (mem_univ _)
  have acc' : accepts u f X e (Y e) := by rw [ye]; exact EfxReach.base u f e X hx
  have rest' (i) (_ : i ≠ e) : allowed u f X e i (Y i) := by
    by_cases h : i = b
    · subst i; rw [eq]; exact Or.inr inc
    exact rest i h
  have old := (EfxSparePath.close u f X e nn hx opt Y hd rest' ok' acc').1 b ne
  exact (ne_of_lt lt) (congrArg (additive_valuation (u b)) (old.symm.trans eq))

-- In the path begun at e, retain every improvement and a spare from the original X e.
def front (R : Finset (Fin n)) (W : Finset (Fin m)) (l : Fin n) : Prop :=
  ∃ Y : Table n m, is_partial_allocation Y ∧ W ⊆ spare Y ∧ Y e = X l ∧
    (∀ i ∈ R, i ≠ e → gain u f X e i (Y i)) ∧ (∀ i, i ∉ R → Y i = X i) ∧
    (l ≠ e → ∃ z ∈ X e, z ∈ spare Y)

lemma advance (hu : ∀ i g, 0 < u i g) (hx : legal u f e X)
    {R : Finset (Fin n)} (he : e ∈ R)
    {W : Finset (Fin m)} (hw : W ⊆ spare X) {l : Fin n}
    (fr : front u f X e R W l) {b} (hb : b ∉ R)
    {L : Finset (Fin m)} (hl : L ⊆ W)
    {T} (ht : T ⊆ X l ∪ (W \ L)) (win : gain u f X e b T) :
    front u f X e (insert b R) L b := by
  classical
  obtain ⟨Y,hd,held,ye,gains,fixed',extra⟩ := fr
  let Z := Function.update Y e T
  have ze : Z e = T := Function.update_self _ _ _
  have same (i) (hi : i ≠ e) : Z i = Y i := Function.update_of_ne hi _ _
  have sub : T ⊆ Y e ∪ spare Y := by
    rw [ye]
    exact ht.trans (union_subset_union (Subset.refl _) ((sdiff_subset).trans held))
  have hd' : is_partial_allocation Z := separate e Y hd sub
  let p := Equiv.swap b e
  have ne : b ≠ e := by rintro rfl; exact hb he
  have pb : p b = e := Equiv.swap_apply_left _ _
  have pe : p e = b := Equiv.swap_apply_right _ _
  have ps (i) (ib : i ≠ b) (ie : i ≠ e) : p i = i := Equiv.swap_apply_of_ne_of_ne ib ie
  have keep (z) (nz : z ∉ T) (old : ∀ i, i ≠ e → z ∉ Y i) :
      z ∈ spare (fun i => Z (p i)) := by
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    change z ∉ Z (p i)
    by_cases h : p i = e
    · rw [h,ze]; exact nz
    rw [same _ h]; exact old _ h
  refine ⟨fun i => Z (p i),fun i j hij => hd' _ _ (p.injective.ne hij),?_,?_,?_,?_,?_⟩
  · intro z hz
    have old := (mem_filter.mp (held (hl hz))).2
    refine keep z ?_ (fun i _ => old i)
    intro hit
    rcases mem_union.mp (ht hit) with h|h
    · apply old e; rw [ye]; exact h
    exact (mem_sdiff.mp h).2 hz
  · change Z (p e) = X b
    rw [pe,same b ne,fixed' b hb]
  · intro i hi ie
    change gain u f X e i (Z (p i))
    by_cases ib : i = b
    · subst i; rw [pb,ze]; exact win
    rw [ps i ib ie,same i ie]
    exact gains i ((mem_insert.mp hi).resolve_left ib) ie
  · intro i hi
    have ib : i ≠ b := fun h => hi (mem_insert.mpr (Or.inl h))
    have ir : i ∉ R := fun h => hi (mem_insert.mpr (Or.inr h))
    have ie : i ≠ e := by rintro rfl; exact ir he
    change Z (p i) = X i
    rw [ps i ib ie,same i ie,fixed' i ir]
  · intro _
    by_cases le : l = e
    · have miss : ¬ X e ⊆ T := by
        intro sube
        obtain ⟨a,ha,acc⟩ := EfxReach.base u f e X hx
        have val : additive_valuation (u a) (X e) ≤ additive_valuation (u a) T :=
          sum_le_sum_of_subset_of_nonneg sube (fun j _ _ => (hu a j).le)
        exact win.2.2.1 ⟨a,ha,acc.1.trans val,fun j hj k hk => (acc.2 j hj k hk).trans val⟩
      obtain ⟨z,hz,missT⟩ := Finset.not_subset.mp miss
      refine ⟨z,hz,keep z missT (fun i ie => ?_)⟩
      apply disjoint_left.mp (hd e i (Ne.symm ie))
      rw [ye,le]; exact hz
    obtain ⟨z,hz,free⟩ := extra le
    have old := (mem_filter.mp free).2
    refine ⟨z,hz,keep z ?_ (fun i _ => old i)⟩
    intro hit
    rcases mem_union.mp (ht hit) with h|h
    · apply old e; rw [ye]; exact h
    exact (mem_filter.mp (hw (mem_sdiff.mp h).1)).2 e hz

end EfxSpareGains

open Finset EfxReach EfxSparePath EfxSpareGains
open scoped Classical

theorem efx_spare_path_gains {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ i g, 0 < u i g) (f : Fin n → ℝ) (e : Fin n) (X : EfxReach.Table n m)
    (hx : EfxReach.legal u f e X) (opt : EfxReach.best u f e X)
    (pos : (EfxReach.spare X).Nonempty) :
    ∃ (Y : EfxReach.Table n m) (a : Fin n), is_partial_allocation Y ∧
      (EfxReach.spare Y).Nonempty ∧ Y e = X a ∧ EfxSparePath.gain u f X e a (Y a) ∧
      (∀ i, i ≠ e → EfxSparePath.allowed u f X e i (Y i)) ∧
      (EfxReach.spare X).card ≤ (Finset.univ.filter fun i => EfxSparePath.gain u f X e i (Y i)).card := by
  classical
  suffices go : ∀ (k : ℕ) (R : Finset (Fin n)) (W : Finset (Fin m)) (l : Fin n),
      W.card = k → W ⊆ spare X → e ∈ R → l ∈ R → (l = e → R.card = 1) →
      W.card + R.card = (spare X).card + 1 → front u f X e R W l →
      (∀ q ∈ R, trail u f X e R W l q) →
      ∃ (Y : Table n m) (a : Fin n), is_partial_allocation Y ∧
        (spare Y).Nonempty ∧ Y e = X a ∧ gain u f X e a (Y a) ∧
        (∀ i, i ≠ e → allowed u f X e i (Y i)) ∧
        (spare X).card ≤ (univ.filter fun i => gain u f X e i (Y i)).card by
    apply go (spare X).card {e} (spare X) e rfl (Subset.refl _)
      (mem_singleton_self _) (mem_singleton_self _) (fun _ => card_singleton _) (by simp)
    · refine ⟨X,hx.1,Subset.refl _,rfl,?_,fun _ _ => rfl,fun no => (no rfl).elim⟩
      intro i hi ie
      exact (ie (mem_singleton.mp hi)).elim
    intro q hq
    rw [mem_singleton.mp hq]
    exact EfxSparePath.start u f X e hx _ _ (Subset.refl _) _
  intro k
  induction k with
  | zero =>
    intro R W l size _ he hl first count fr _
    have ne : l ≠ e := by
      intro le
      have := first le
      have hp := card_pos.mpr pos
      omega
    obtain ⟨Y,hd,_,eq,gains,fixed',extra⟩ := fr
    obtain ⟨z,_,hz⟩ := extra ne
    refine ⟨Y,l,hd,⟨z,hz⟩,eq,gains _ hl ne,?_,?_⟩
    · intro i ie
      by_cases hi : i ∈ R
      · exact Or.inr (gains i hi ie)
      exact Or.inl (fixed' i hi)
    have sb : R.erase e ⊆ univ.filter (fun i => gain u f X e i (Y i)) := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,gains _ (mem_erase.mp hi).2 (mem_erase.mp hi).1⟩
    have card := card_le_card sb
    rw [card_erase_of_mem he] at card
    omega
  | succ k ih =>
    intro R W l size hw he _ _ count fr paths
    obtain ⟨g,hg⟩ := card_pos.mp (show 0 < W.card by omega)
    obtain ⟨b,T,hb,ht,inc⟩ := chooseGain u f X e hu hx opt he hw paths hg
    have hsw := erase_subset g W
    have ne : b ≠ e := by rintro rfl; exact hb he
    apply ih (insert b R) (W.erase g) b (by rw [card_erase_of_mem hg]; omega) (hsw.trans hw)
      (mem_insert_of_mem he) (mem_insert_self _ _) (fun h => (ne h).elim)
      (by rw [card_insert_of_notMem hb,card_erase_of_mem hg]; omega)
      (EfxSpareGains.advance u f X e hu hx he hw fr hb hsw ht inc)
    intro q hq
    rcases mem_insert.mp hq with rfl|h
    · exact EfxSparePath.start u f X e hx _ _ (hsw.trans hw) _
    exact EfxSparePath.extend u f X e (paths q h) h hsw ht hb inc
