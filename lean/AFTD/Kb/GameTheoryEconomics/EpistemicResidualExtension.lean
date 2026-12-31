import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.EpistemicSlotMatching
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# epistemic_residual_extension

Topic: fair_division   Node: f171bb95fe60

Provenance: helper lemma. OP-4721, IN-3658. Simultaneous forward and reverse epistemic EFX, arXiv:2612.44756 Section 5. Strengthen the residual step of arXiv:2405.14463 Section 3 by keeping the full exterior as a comparison threshold.

An active set of agents is given part of a partition to redistribute. Suppose no active agent would accept a fixed exterior bundle, where acceptance requires a global EEFX witness and value at least that of every fixed exterior bundle. The active goods can be redistributed into bundles each accepted by its recipient, leaving the exterior bundles unchanged.
-/

namespace JointCut
open Finset
open scoped Classical
variable {n m : ℕ}

def Part (X : Fin n → Finset (Fin m)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ ∀ g, ∃ i, g ∈ X i

theorem divide (u : Finset (Fin m) → ℝ) (hu : is_monotone_valuation u)
    (A : Finset (Fin n)) (P : Fin n → Finset (Fin m)) (hp : Part P) :
    ∃ X, Part X ∧ (∀ i, i ∉ A → X i = P i) ∧
      ∀ i ∈ A, ∀ j ∈ A, ∀ g ∈ X j, u ((X j).erase g) ≤ u (X i) := by
  by_cases ha : A.Nonempty
  swap
  · exact ⟨P, hp, fun _ _ => rfl, fun i hi => (ha ⟨i, hi⟩).elim⟩
  -- Optimize the least active bundle, ranking bundles of equal value by size.
  let score (B : Finset (Fin m)) := toLex (u B, B.card)
  let ok (B : Finset (Fin m)) (X : Fin n → Finset (Fin m)) :=
    Part X ∧ (∀ i, i ∉ A → X i = P i) ∧ ∀ i ∈ A, score B ≤ score (X i)
  let bounds := univ.filter fun B => ∃ X, ok B X
  have init : bounds.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, P, hp, fun _ _ => rfl, ?_⟩⟩
    intro i _
    exact Prod.Lex.toLex_le_toLex'.mpr
      ⟨hu.2 _ _ (empty_subset _), fun _ => card_le_card (empty_subset _)⟩
  obtain ⟨B, hb, best⟩ := bounds.exists_max_image score init
  obtain ⟨Z, hz⟩ := (mem_filter.mp hb).2
  -- At the best lower bound minimize the number of active bundles attaining it.
  let feasible := univ.filter (ok B)
  let tight (X : Fin n → Finset (Fin m)) := A.filter fun k => score (X k) ≤ score B
  obtain ⟨X, hx, few⟩ := feasible.exists_min_image (fun W => (tight W).card)
    ⟨Z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  obtain ⟨part, fixed, floorX⟩ := (mem_filter.mp hx).2
  obtain ⟨p, hpa, least⟩ := A.exists_min_image (fun k => score (X k)) ha
  have attain : score (X p) ≤ score B :=
    best (X p) (mem_filter.mpr ⟨mem_univ _, X, part, fixed, least⟩)
  refine ⟨X, part, fixed, ?_⟩
  intro i hi j hj g hg
  by_contra! envy
  have hhigh : score B < score ((X j).erase g) :=
    lt_of_le_of_lt (floorX i hi) (Prod.Lex.toLex_lt_toLex.mpr (Or.inl envy))
  have hpj : p ≠ j := by
    intro e
    have le : score ((X j).erase g) ≤ score (X j) :=
      Prod.Lex.toLex_le_toLex'.mpr ⟨hu.2 _ _ (erase_subset _ _),
        fun _ => card_le_card (erase_subset _ _)⟩
    rw [e] at attain
    exact (not_lt_of_ge (le.trans attain)) hhigh
  have fresh : ∀ k, k ≠ j → g ∉ X k :=
    fun k ne h => disjoint_left.mp (part.1 k j ne) h hg
  -- Move g to a least bundle. Both affected bundles now exceed the bound.
  let Y (k : Fin n) := if k = p then insert g (X k) else (X k).erase g
  have moved (k : Fin n) : g ∈ Y k ↔ k = p := by
    by_cases e : k = p <;> simp [Y, e]
  have kept (k : Fin n) (a : Fin m) (ne : a ≠ g) : a ∈ Y k ↔ a ∈ X k := by
    by_cases e : k = p <;> simp [Y, e, ne]
  have partY : Part Y := by
    constructor
    · intro k l ne
      refine disjoint_left.mpr ?_
      intro a hk hl
      by_cases e : a = g
      · subst a
        exact ne (((moved k).mp hk).trans ((moved l).mp hl).symm)
      · exact disjoint_left.mp (part.1 k l ne) ((kept k a e).mp hk) ((kept l a e).mp hl)
    · intro a
      by_cases e : a = g
      · subst a
        exact ⟨p, (moved p).mpr rfl⟩
      · obtain ⟨k, hk⟩ := part.2 a
        exact ⟨k, (kept k a e).mpr hk⟩
  have other (k : Fin n) (np : k ≠ p) (nj : k ≠ j) : Y k = X k := by
    simp only [Y, if_neg np, erase_eq_of_notMem (fresh k nj)]
  have rp : score B < score (Y p) := by
    refine lt_of_le_of_lt (floorX p hpa) ?_
    have yp : Y p = insert g (X p) := if_pos rfl
    rw [yp]
    apply Prod.Lex.toLex_lt_toLex'.mpr
    refine ⟨hu.2 _ _ (subset_insert _ _), ?_⟩
    intro _
    change (X p).card < (insert g (X p)).card
    rw [card_insert_of_notMem (fresh p hpj)]
    exact Nat.lt_succ_self _
  have rj : score B < score (Y j) := by
    simpa only [Y, if_neg hpj.symm] using hhigh
  have hy : Y ∈ feasible := by
    refine mem_filter.mpr ⟨mem_univ _, partY, ?_, ?_⟩
    · intro k hk
      have np : k ≠ p := fun e => hk (e.symm ▸ hpa)
      have nj : k ≠ j := fun e => hk (e.symm ▸ hj)
      exact (other k np nj).trans (fixed k hk)
    · intro k hk
      by_cases np : k = p
      · subst k
        exact rp.le
      by_cases nj : k = j
      · subst k
        exact rj.le
      rw [other k np nj]
      exact floorX k hk
  have smaller : tight Y ⊂ tight X := by
    constructor
    · intro k hk
      obtain ⟨ha', hl⟩ := mem_filter.mp hk
      have np : k ≠ p := by
        intro e
        subst k
        exact rp.not_ge hl
      have nj : k ≠ j := by
        intro e
        subst k
        exact rj.not_ge hl
      rw [other k np nj] at hl
      exact mem_filter.mpr ⟨ha', hl⟩
    · intro rev
      have h : p ∈ tight X := mem_filter.mpr ⟨hpa, attain⟩
      exact rp.not_ge (mem_filter.mp (rev h)).2
  exact (card_lt_card smaller).not_ge (few Y hy)

end JointCut


namespace JointCut
open Finset
open scoped Classical
variable {n m : ℕ}
abbrev ProfileM (n m : ℕ) := Fin n → Finset (Fin m) → ℝ
abbrev PartsM (n m : ℕ) := Fin n → Finset (Fin m)

lemma permute {P : PartsM n m} (hp : Part P) (p : Equiv.Perm (Fin n)) :
    Part (P ∘ p) := by
  refine ⟨fun i j ne => hp.1 _ _ (p.injective.ne ne),fun g => ?_⟩
  obtain ⟨i,hi⟩ := hp.2 g
  exact ⟨p.symm i,by simpa using hi⟩

lemma forward (v : ProfileM n m) {P : PartsM n m} (hp : Part P) (i j : Fin n)
    (safe : ∀ l, ∀ g ∈ P l, v i ((P l).erase g) ≤ v i (P j)) :
    is_alpha_eefx_bundle (v i) n 1 (P j) := by
  let p := Equiv.swap i j
  have pp := permute hp p
  obtain ⟨σ,hs⟩ := EpistemicBridge.realize _ pp.1 pp.2
  have he : bundle_of σ i = P j := by rw [hs]; simp [p]
  rw [← he]
  apply EpistemicBridge.forward v σ i
  intro k _ g hg
  rw [hs] at hg
  rw [hs,he]
  exact safe (p k) g hg

def Accept (v : ProfileM n m) (P : PartsM n m) (A : Finset (Fin n)) (i : Fin n)
    (X : Finset (Fin m)) : Prop :=
  is_alpha_eefx_bundle (v i) n 1 X ∧ ∀ j, j ∉ A → v i (P j) ≤ v i X

def Reject (v : ProfileM n m) (P : PartsM n m) (A : Finset (Fin n)) : Prop :=
  ∀ i ∈ A, ∀ j, j ∉ A → ¬Accept v P A i (P j)

lemma enough {v : ProfileM n m} (hv : ∀ i, is_monotone_valuation (v i))
    {A : Finset (Fin n)} {P X : PartsM n m} (hx : Part X)
    (fixed : ∀ j, j ∉ A → X j = P j)
    (rej : Reject v P A) (i : Fin n) (hi : i ∈ A)
    (fair : ∀ j ∈ A, ∀ k ∈ A, ∀ g ∈ X k, v i ((X k).erase g) ≤ v i (X j)) :
    ∀ j ∈ A, Accept v P A i (X j) := by
  intro j hj
  have high (l) (hl : l ∉ A) : v i (P l) ≤ v i (X j) := by
    by_contra! gt
    obtain ⟨t,ht,top⟩ := exists_max_image (univ \ A) (fun z => v i (P z))
      ⟨l,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩
    have tn := (mem_sdiff.mp ht).2
    have pay (z) (hz : z ∉ A) := top z (mem_sdiff.mpr ⟨mem_univ _,hz⟩)
    apply rej i hi t tn
    refine ⟨?_,pay⟩
    rw [← fixed t tn]
    apply forward v hx i t
    intro k g hg
    rw [fixed t tn]
    by_cases hk : k ∈ A
    · exact (fair j hj k hk g hg).trans (gt.le.trans (pay l hl))
    · exact ((hv i).2 _ _ (erase_subset _ _)).trans (by rw [fixed k hk]; exact pay k hk)
  refine ⟨forward v hx i j ?_,high⟩
  intro k g hg
  by_cases hk : k ∈ A
  · exact fair j hj k hk g hg
  · exact ((hv i).2 _ _ (erase_subset _ _)).trans (by rw [fixed k hk]; exact high k hk)

lemma kept {A : Finset (Fin n)} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i, i ∉ A → p i = i) (i : Fin n) (hi : i ∈ A) : p i ∈ A := by
  by_contra no
  have e := p.injective (hp _ no)
  exact no (e.symm ▸ hi)

end JointCut

open JointCut Finset
open scoped Classical

theorem epistemic_residual_extension {n m : ℕ} {v : ProfileM n m} (hv : ∀ i, is_monotone_valuation (v i))
    (A : Finset (Fin n)) (P : PartsM n m) (hp : Part P) (rej : Reject v P A) :
    ∃ X, Part X ∧ (∀ i, i ∉ A → X i = P i) ∧ ∀ i ∈ A, Accept v P A i (X i) := by
  induction A using Finset.strongInductionOn generalizing P with
  | _ A ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨r,hr⟩ := ha
      obtain ⟨Z,hz,fix,bal⟩ := divide _ (hv r) A P hp
      let E (i j : Fin n) := Accept v P A i (Z j)
      obtain ⟨B,hb,ba,p,fr,good,avoid,_⟩ := epistemic_slot_matching A r hr E
      let Y := Z ∘ p
      have outside (j) (hj : j ∉ A) : Y j = P j := by
        dsimp [Y]
        rw [fr j hj,fix j hj]
      have reject : Reject v Y (A \ B) := by
        intro i hi j hj acc
        obtain ⟨ia,ib⟩ := mem_sdiff.mp hi
        have old : Accept v P A i (Y j) := by
          refine ⟨acc.1,fun k hk => ?_⟩
          rw [← outside k hk]
          exact acc.2 k (fun h => hk (mem_sdiff.mp h).1)
        by_cases ja : j ∈ A
        · exact avoid i ia ib j (by by_contra jn; exact hj (mem_sdiff.mpr ⟨ja,jn⟩)) old
        · rw [outside _ ja] at old
          exact rej i ia j ja old
      have smaller : A \ B ⊂ A := ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hr)).2 hb⟩
      obtain ⟨X,hx,lock,paid⟩ := ih _ smaller Y (permute hz p) reject
      refine ⟨X,hx,fun i ni => (lock i (fun h => ni (mem_sdiff.mp h).1)).trans (outside i ni),?_⟩
      intro i hi
      by_cases ib : i ∈ B
      · rw [lock i (fun h => (mem_sdiff.mp h).2 ib)]
        by_cases ir : i = r
        · subst i
          exact enough hv hz fix rej r hr bal (p r) (kept fr r hr)
        · exact good i ib ir
      · have acc := paid i (mem_sdiff.mpr ⟨hi,ib⟩)
        refine ⟨acc.1,fun j nj => ?_⟩
        rw [← outside j nj]
        exact acc.2 j (fun h => nj (mem_sdiff.mp h).1)
    · exact ⟨P,hp,fun _ _ => rfl,fun i hi => (ha ⟨i,hi⟩).elim⟩
