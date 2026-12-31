import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfFundedCores

/-!
# ejr_path_gap_iff

Topic: social_choice   Node: 5cd09b360015

Provenance: helper lemma. IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

Take a finite type of choices, a natural horizon m and predicates ok and pay on times and chosen sets. Coverage ok persists for earlier times and larger sets. Affordability pay persists under taking subsets and holds on the empty set. A nested sequence meeting both predicates at every time up to m fails to exist exactly if there is a family R containing the empty set with these properties. No member covers at m. Each insertion leaving R has a time through m when the source fails coverage and the enlarged set is unaffordable. Every member is affordable at each time through m where it fails coverage.
-/

namespace EJRPaths
open Finset EJRCamp
variable {C : Type} [Fintype C] [DecidableEq C]
def pass (m : ℕ) (ok pay : ℕ → Finset C → Prop) : Prop :=
  ∃ P : ℕ → Finset C, Monotone P ∧ ∀ k ≤ m, pay k (P k) ∧ ok k (P k)
def reaches (m : ℕ) (ok pay : ℕ → Finset C → Prop) (W : Finset C) : Prop :=
  ∃ U : ℕ → Finset C, Monotone U ∧ ∀ k ≤ m, U k ⊆ W ∧ pay k (U k) ∧ (ok k (U k) ∨ U k = W)
def gap (m : ℕ) (ok pay : ℕ → Finset C → Prop) (R : Finset (Finset C)) : Prop :=
  ∅ ∈ R ∧ (∀ W ∈ R, ¬ ok m W) ∧
    ∀ W ∈ R, ∀ c : C, insert c W ∉ R → ∃ k ≤ m, ¬ ok k W ∧ ¬ pay k (insert c W)
omit [Fintype C] in
lemma further (m : ℕ) (ok pay : ℕ → Finset C → Prop)
    (earlier : ∀ {k t W}, k ≤ t → ok t W → ok k W)
    (W : Finset C) (c : C) (h : reaches m ok pay W)
    (allowed : ∀ k ≤ m, ¬ ok k W → pay k (insert c W)) :
    reaches m ok pay (insert c W) := by
  classical
  obtain ⟨U,mono,u⟩ := h
  let P k := if ok (min k m) (U (min k m)) then U (min k m) else insert c W
  refine ⟨P,?_,?_⟩
  · intro k t le
    have h := mono (min_le_min_right m le)
    have ut := u (min t m) (min_le_right _ _)
    unfold P
    split_ifs with hk ht ht
    · exact h
    · exact h.trans (ut.1.trans (subset_insert _ _))
    · have eq := (u (min k m) (min_le_right _ _)).2.2.resolve_left hk
      have same := Subset.antisymm ut.1 ((show W ⊆ U (min k m) by rw [eq]).trans h)
      exfalso
      apply hk
      rw [eq,← same]
      exact earlier (min_le_min_right m le) ht
    · exact Subset.rfl
  intro k km
  unfold P
  rw [min_eq_left km]
  obtain ⟨s,p,o⟩ := u k km
  split_ifs with a
  · exact ⟨s.trans (subset_insert _ _),p,Or.inl a⟩
  · exact ⟨Subset.rfl,allowed k km (by rwa [← o.resolve_left a]),Or.inr rfl⟩
end EJRPaths

open EJRPaths Finset

theorem ejr_path_gap_iff {C : Type} [Fintype C] [DecidableEq C]
    (m : ℕ) (ok pay : ℕ → Finset C → Prop)
    (earlier : ∀ {k t W}, k ≤ t → ok t W → ok k W)
    (more : ∀ {k V W}, V ⊆ W → ok k V → ok k W)
    (less : ∀ {k V W}, V ⊆ W → pay k W → pay k V)
    (nil : ∀ k, pay k ∅) :
    ¬ pass m ok pay ↔ ∃ R, gap m ok pay R ∧
      ∀ W ∈ R, ∀ k ≤ m, ¬ ok k W → pay k W := by
  classical
  constructor
  · intro bad
    let R := univ.filter (reaches m ok pay)
    refine ⟨R,⟨mem_filter.mpr ⟨mem_univ _,fun _ => ∅,fun _ _ _ => Subset.rfl,
       fun k _ => ⟨Subset.rfl,nil k,Or.inr rfl⟩⟩,?_,?_⟩,?_⟩
    · intro W h okW
      obtain ⟨U,mu,u⟩ := (mem_filter.mp h).2
      apply bad
      refine ⟨U,mu,fun k km => ⟨(u k km).2.1,?_⟩⟩
      rcases (u k km).2.2 with cov|eq
      · exact cov
      rw [eq]
      exact earlier km okW
    · intro W h c out
      by_contra! no
      exact out (mem_filter.mpr ⟨mem_univ _,further m ok pay earlier W c (mem_filter.mp h).2 no⟩)
    intro W h k km f
    obtain ⟨U,_,u⟩ := (mem_filter.mp h).2
    obtain ⟨s,p,o⟩ := u k km
    rw [← o.resolve_left (fun a => f (more s a))]
    exact p
  rintro ⟨R,⟨root,missing,cross⟩,_⟩ ⟨P,mp,u⟩
  let S := R.filter fun W => ∀ k ≤ m, ¬ ok k W → W ⊆ P k
  have ne : S.Nonempty := ⟨∅,mem_filter.mpr ⟨root,fun _ _ _ => empty_subset _⟩⟩
  obtain ⟨W,mem,maximal⟩ := exists_max_image S Finset.card ne
  obtain ⟨r,ws⟩ := mem_filter.mp mem
  have miss : ∃ k, k ≤ m ∧ ¬ ok k W := ⟨m,le_rfl,missing W r⟩
  let k := Nat.find miss
  obtain ⟨km,no⟩ := Nat.find_spec miss
  have nsub : ¬ P k ⊆ W := fun s => no (more s (u k km).2)
  obtain ⟨c,cp,cw⟩ := not_subset.mp nsub
  have inc (j : ℕ) (jm : j ≤ m) (fail : ¬ ok j W) : insert c W ⊆ P j :=
    insert_subset (mp (Nat.find_min' miss ⟨jm,fail⟩) cp) (ws j jm fail)
  have out : insert c W ∉ R := by
    intro r'
    have mz := maximal _ (mem_filter.mpr ⟨r',fun j jm f =>
      inc j jm (fun o => f (more (subset_insert _ _) o))⟩)
    rw [card_insert_of_notMem cw] at mz
    omega
  obtain ⟨j,jm,f,p⟩ := cross W r c out
  exact p (less (inc j jm f) (u j jm).1)
