import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PartialEfxEnvyFreeableFewLeftovers
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.EfcSubsidiesRealizeSplitConstraints

/-!
# partial_efx_envy_freeable_sharp_many

Topic: fair_division   Node: 95b3520f22a6

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. Matching lower bound for partial_efx_leftover_expansion. Uses the cyclic propagation of efc_subsidies_realize_split_constraints. Experiments 97609 and 97619. Compare arXiv:1907.04596.

For every 2 ≤ r ≤ n there are n normalized monotone real valuations on n+r−1 goods. All scores are zero or one except that agents with index below r may also score three. Some pairwise disjoint bundles are envy-free even without payments, leave exactly r−1 unassigned goods, and satisfy EFX and no envy of the unassigned pool. For every choice of pairwise disjoint bundles and nonnegative subsidies, if adding the subsidies eliminates envy and before subsidies each agent values its own bundle at least as much as both the unassigned pool and any bundle after any single deletion, at least r−1 goods are unassigned.
-/

set_option maxHeartbeats 1000000

namespace SharpMany
open Finset
open scoped Classical
variable {n r : ℕ}

abbrev Lot (n r : ℕ) := Finset (Fin (n + r - 1))

def anchor (hr : 2 ≤ r) (i : Fin n) : Fin (n + r - 1) := ⟨i.val, by omega⟩

lemma anchor_inj (hr : 2 ≤ r) :
    Function.Injective (anchor hr : Fin n → Fin (n + r - 1)) := by
  intro i j h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

def spare (n : ℕ) (hr : 2 ≤ r) : Lot n r :=
  ((univ : Finset (Fin n)).image (anchor hr))ᶜ

lemma spare_card (n : ℕ) (hr : 2 ≤ r) : (spare n hr).card = r - 1 := by
  rw [spare, card_compl, card_image_of_injective _ (anchor_inj hr), card_univ,
    Fintype.card_fin, Fintype.card_fin]
  omega

lemma off (hr : 2 ≤ r) (i : Fin n) : anchor hr i ∉ spare n hr :=
  fun h => mem_compl.mp h (mem_image_of_mem (anchor hr) (mem_univ i))

def core (hrn : r ≤ n) (k : Fin r) : Fin n := ⟨k.val, k.isLt.trans_le hrn⟩

lemma core_inj (hrn : r ≤ n) : Function.Injective (core hrn) := by
  intro i j h
  have hv := congrArg Fin.val h
  exact Fin.ext hv

lemma successor_ne (hr : 2 ≤ r) (k : Fin r) : k ≠ finRotate r k := by
  let : NeZero r := k.neZero
  rw [finRotate_apply]
  intro a
  have l : (0 : Fin r) = 1 := add_left_cancel ((add_zero k).trans a)
  have u := congrArg Fin.val l
  simp only [Fin.val_zero, Fin.val_one'] at u
  rw [Nat.mod_eq_of_lt hr] at u
  omega

variable (hr : 2 ≤ r) (hrn : r ≤ n)

def trigger (i : Fin n) (S : Lot n r) : Prop :=
  (∃ x ∈ S, x ∈ spare n hr) ∧
    ∃ k : Fin r, i = core hrn k ∧
      ∃ j : Fin n, (j = core hrn (finRotate r k) ∨ r ≤ j.val) ∧ anchor hr j ∈ S

lemma trigger_lt {i : Fin n} {S : Lot n r} (h : trigger hr hrn i S) : i.val < r := by
  obtain ⟨k, e, _⟩ := h.2
  rw [e]
  exact k.isLt

noncomputable def score (i : Fin n) (S : Lot n r) : ℝ :=
  if trigger hr hrn i S then 3 else if anchor hr i ∈ S then 1 else 0

lemma nonneg (i : Fin n) (S : Lot n r) : 0 ≤ score hr hrn i S := by
  unfold score
  split_ifs <;> norm_num

lemma unit (i : Fin n) {S : Lot n r} (h : anchor hr i ∈ S) : 1 ≤ score hr hrn i S := by
  rw [score, if_pos h]
  split <;> norm_num

lemma profile (i : Fin n) :
    score hr hrn i ∅ = 0 ∧ is_monotone_valuation (score hr hrn i) ∧
    ∀ S, score hr hrn i S = 0 ∨ score hr hrn i S = 1 ∨
      (i.val < r ∧ score hr hrn i S = 3) := by
  refine ⟨by simp [score, trigger], ⟨nonneg hr hrn i _, ?_⟩, ?_⟩
  · intro S T sub
    by_cases hit : trigger hr hrn i S
    · have hit' : trigger hr hrn i T := by
        obtain ⟨⟨x, hx, xs⟩, k, e, j, h, hj⟩ := hit
        exact ⟨⟨x, sub hx, xs⟩, k, e, j, h, sub hj⟩
      rw [score, if_pos hit, score, if_pos hit']
    rw [score, if_neg hit]
    split
    · rename_i h
      exact unit hr hrn i (sub h)
    · exact nonneg hr hrn i T
  · intro S
    by_cases hit : trigger hr hrn i S
    · exact Or.inr (Or.inr ⟨trigger_lt hr hrn hit, by rw [score, if_pos hit]⟩)
    by_cases h : anchor hr i ∈ S
    · exact Or.inr (Or.inl (by rw [score, if_neg hit, if_pos h]))
    exact Or.inl (by rw [score, if_neg hit, if_neg h])

lemma pool_eq (B : Fin n → Lot n r) (h : ∀ i, B i = {anchor hr i}) :
    (univ.biUnion B)ᶜ = spare n hr := by
  have eq : univ.biUnion B = (univ : Finset (Fin n)).image (anchor hr) := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, h, mem_singleton, mem_image]
    exact exists_congr fun i => eq_comm
  exact congrArg (fun S : Lot n r => Sᶜ) eq

variable (B : Fin n → Lot n r)

lemma no_own (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (fair : ∀ i j, ∀ g ∈ B j, score hr hrn i ((B j).erase g) ≤ score hr hrn i (B i)) :
    ∀ i, ¬ trigger hr hrn i (B i) := by
  have pass (i j : Fin n) (ne : i ≠ j) (hj : anchor hr j ∈ B i)
      (sp : ∃ x ∈ B i, x ∈ spare n hr) : trigger hr hrn j (B j) := by
    obtain ⟨x, hx, xs⟩ := sp
    have miss : anchor hr j ∉ B j := disjoint_left.mp (sep i j ne) hj
    have diff : anchor hr j ≠ x := by
      intro e
      exact off hr j (e.symm ▸ xs)
    have le := (unit hr hrn j (mem_erase.mpr ⟨diff, hj⟩)).trans (fair j i x hx)
    by_contra bad
    rw [score, if_neg bad, if_neg miss] at le
    norm_num at le
  let Q (k : Fin r) := trigger hr hrn (core hrn k) (B (core hrn k))
  have step (k : Fin r) (hit : Q k) : Q (finRotate r k) := by
    obtain ⟨sp, l, e, j, target, hj⟩ := hit
    have kl : k = l := core_inj hrn e
    subst l
    rcases target with eq | outside
    · subst j
      have ne : core hrn k ≠ core hrn (finRotate r k) :=
        fun h => successor_ne hr k (core_inj hrn h)
      exact pass _ _ ne hj sp
    · have ne : core hrn k ≠ j := by
        intro eq
        rw [← eq] at outside
        exact (not_le_of_gt k.isLt) outside
      exact (not_lt_of_ge outside (trigger_lt hr hrn (pass _ _ ne hj sp))).elim
  intro i hi
  obtain ⟨k, eq, _⟩ := hi.2
  subst i
  have allhit := SplitConstraints.all_rows Q step k hi
  have pick (l : Fin r) : ∃ x ∈ B (core hrn l), x ∈ spare n hr := (allhit l).1
  choose f hf hs using pick
  have inj : Function.Injective f := by
    intro a b e
    by_contra ne
    have ab : core hrn a ≠ core hrn b := fun h => ne (core_inj hrn h)
    exact disjoint_left.mp (sep _ _ ab) (hf a) (e.symm ▸ hf b)
  have sub : univ.image f ⊆ spare n hr := by
    intro x hx
    obtain ⟨l, _, rfl⟩ := mem_image.mp hx
    exact hs l
  have c := card_le_card sub
  rw [card_image_of_injective _ inj, card_univ, Fintype.card_fin, spare_card] at c
  omega

lemma forced (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (safe : ∀ i, score hr hrn i (univ.biUnion B)ᶜ ≤ score hr hrn i (B i))
    (fair : ∀ i j, ∀ g ∈ B j, score hr hrn i ((B j).erase g) ≤ score hr hrn i (B i))
    (p : Fin n → ℝ)
    (paid : ∀ i j, score hr hrn i (B j) + p j ≤ score hr hrn i (B i) + p i) :
    ∀ i, B i = {anchor hr i} := by
  have low := no_own hr hrn B sep fair
  have small (i : Fin n) : score hr hrn i (B i) ≤ 1 := by
    rw [score, if_neg (low i)]
    split <;> norm_num
  have swap (i j : Fin n) :
      score hr hrn i (B j) ≤ score hr hrn i (B i) + score hr hrn j (B j) := by
    linarith only [paid i j, paid j i, nonneg hr hrn j (B i)]
  have nohit (i j : Fin n) : ¬ trigger hr hrn i (B j) := by
    intro hit
    have hi : score hr hrn i (B j) = 3 := by rw [score, if_pos hit]
    linarith only [swap i j, small i, small j, hi]
  have zero (i : Fin n) (miss : anchor hr i ∉ B i) : score hr hrn i (B i) = 0 := by
    rw [score, if_neg (low i), if_neg miss]
  have own (i : Fin n) : anchor hr i ∈ B i := by
    by_contra miss
    have zi := zero i miss
    have held : anchor hr i ∈ univ.biUnion B := by
      by_contra out
      have h := (unit hr hrn i (mem_compl.mpr out)).trans (safe i)
      linarith only [h, zi]
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp held
    have ne : i ≠ j := by rintro rfl; exact miss hj
    have other : anchor hr j ∉ B j := by
      intro h
      have diff : anchor hr i ≠ anchor hr j := fun e => ne (anchor_inj hr e)
      have le := (unit hr hrn i (mem_erase.mpr ⟨diff, hj⟩)).trans (fair i j _ h)
      linarith only [le, zi]
    linarith only [swap i j, unit hr hrn i hj, zi, zero j other]
  intro i
  ext x
  rw [mem_singleton]
  refine ⟨fun hx => ?_, fun e => e.symm ▸ own i⟩
  have h : x ∈ (univ : Finset (Fin n)).image (anchor hr) := by
    by_contra out
    have sp : ∃ y ∈ B i, y ∈ spare n hr := ⟨x, hx, mem_compl.mpr out⟩
    by_cases hi : i.val < r
    · let k : Fin r := ⟨i.val, hi⟩
      let l := (finRotate r).symm k
      have target : i = core hrn (finRotate r l) := by
        have e : i = core hrn k := Fin.ext rfl
        exact e.trans (congrArg (core hrn) ((finRotate r).apply_symm_apply k)).symm
      exact nohit (core hrn l) i ⟨sp, l, rfl, i, Or.inl target, own i⟩
    · let k : Fin r := ⟨0, by omega⟩
      exact nohit (core hrn k) i ⟨sp, k, rfl, i, Or.inr (le_of_not_gt hi), own i⟩
  obtain ⟨j, _, rfl⟩ := mem_image.mp h
  have eq : j = i := by
    by_contra ne
    exact disjoint_left.mp (sep j i ne) (own j) hx
  rw [eq]

lemma witness :
    ∃ A : Fin n → Lot n r,
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ((univ.biUnion A)ᶜ).card = r - 1 ∧
      (∀ i, score hr hrn i (univ.biUnion A)ᶜ ≤ score hr hrn i (A i)) ∧
      (∀ i j, ∀ g ∈ A j, score hr hrn i ((A j).erase g) ≤ score hr hrn i (A i)) ∧
      (∀ i j, score hr hrn i (A j) ≤ score hr hrn i (A i)) := by
  let A (i : Fin n) : Lot n r := {anchor hr i}
  have pool := pool_eq hr A (fun _ => rfl)
  have own (i : Fin n) : 1 ≤ score hr hrn i (A i) :=
    unit hr hrn i (mem_singleton_self _)
  have envy (i j : Fin n) : score hr hrn i (A j) ≤ score hr hrn i (A i) := by
    have nohit : ¬ trigger hr hrn i (A j) := by
      intro hit
      obtain ⟨x, hx, xs⟩ := hit.1
      exact off hr j ((mem_singleton.mp hx) ▸ xs)
    refine le_trans ?_ (own i)
    rw [score, if_neg nohit]
    split <;> norm_num
  refine ⟨A, ?_, by rw [pool, spare_card], ?_, ?_, envy⟩
  · intro i j ne
    apply disjoint_left.mpr
    intro x hi hj
    exact ne (anchor_inj hr ((mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)))
  · intro i
    have nohit : ¬ trigger hr hrn i (spare n hr) := by
      intro hit
      obtain ⟨_, _, j, _, hj⟩ := hit.2
      exact off hr j hj
    rw [pool, score, if_neg nohit, if_neg (off hr i)]
    exact nonneg hr hrn i _
  · intro i j g _
    exact ((profile hr hrn i).2.1.2 _ _ (erase_subset _ _)).trans (envy i j)

end SharpMany

open Finset in
/-- For every 2 ≤ r ≤ n there are n normalized monotone real valuations on n+r−1 goods. All scores are zero or one except that agents with index below r may also score three. Some pairwise disjoint bundles are envy-free even without payments, leave exactly r−1 unassigned goods, and satisfy EFX and no envy of the unassigned pool. For every choice of pairwise disjoint bundles and nonnegative subsidies, if adding the subsidies eliminates envy and before subsidies each agent values its own bundle at least as much as both the unassigned pool and any bundle after any single deletion, at least r−1 goods are unassigned. -/
theorem partial_efx_envy_freeable_sharp_many {n r : ℕ} (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ v : Fin n → Finset (Fin (n + r - 1)) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
        ∀ S, v i S = 0 ∨ v i S = 1 ∨ (i.val < r ∧ v i S = 3)) ∧
      (∃ A : Fin n → Finset (Fin (n + r - 1)),
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        ((univ.biUnion A)ᶜ).card = r - 1 ∧
        (∀ i, v i (univ.biUnion A)ᶜ ≤ v i (A i)) ∧
        (∀ i j, ∀ g ∈ A j, v i ((A j).erase g) ≤ v i (A i)) ∧
        (∀ i j, v i (A j) ≤ v i (A i))) ∧
      ∀ (B : Fin n → Finset (Fin (n + r - 1))) (p : Fin n → ℝ),
        (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
        (∀ i, v i (univ.biUnion B)ᶜ ≤ v i (B i)) →
        (∀ i j, ∀ g ∈ B j, v i ((B j).erase g) ≤ v i (B i)) →
        (∀ i, 0 ≤ p i) → (∀ i j, v i (B j) + p j ≤ v i (B i) + p i) →
        r - 1 ≤ ((univ.biUnion B)ᶜ).card := by
  refine ⟨SharpMany.score hr hrn, SharpMany.profile hr hrn, SharpMany.witness hr hrn, ?_⟩
  intro B p sep safe fair _ paid
  have h := SharpMany.forced hr hrn B sep safe fair p paid
  rw [SharpMany.pool_eq hr B h]
  exact (SharpMany.spare_card n hr).ge
