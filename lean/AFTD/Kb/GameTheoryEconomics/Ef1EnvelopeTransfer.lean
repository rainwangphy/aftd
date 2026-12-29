import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_envelope_transfer

Topic: fair_division   Node: 20b65c70dde0

Provenance: helper lemma. For ef1_four_vacancy_second_round. OP-4560, Open Question 1 in https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three arbitrary agents. For four agents see also https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/ for three agreeing rankings and a binary fourth.

Take n real set valuations bounded above pointwise by w. In any list of up to n disjoint bundles, for each agent at most d bundles admit a shortening where that agent scores strictly below w. Here a shortening can keep the whole bundle or erase one item. At every bundle at least d agents match w both on the bundle and on the maximum over shortenings. Then any n disjoint bundles can be assigned bijectively so that each agent inherits every EF1 comparison of w at the assigned bundle against any disjoint rival.
-/

open Finset EfVacant
namespace EfEnvelope
variable {m n : ℕ}
abbrev Rows (n m : ℕ) := Fin n → Bag m → ℝ

/-- The same agent keeps the raw score and can attain any deletion score. -/
def keeps (v w : Bag m → ℝ) (X : Bag m) : Prop :=
  w X ≤ v X ∧ ∀ Z, Short Z X → ∃ T, Short T X ∧ w Z ≤ v T

/-- The largest possible set of disjoint slots lost by any one row. -/
def budget (v : Rows n m) (w : Bag m → ℝ) (d : ℕ) : Prop :=
  ∀ (i : Fin n) (A : Fin n → Bag m) (S : Finset (Fin n)),
    (∀ j ∈ S, ∀ k ∈ S, j ≠ k → Disjoint (A j) (A k)) →
    (∀ j ∈ S, ∃ Z, Short Z (A j) ∧ v i Z < w Z) → S.card ≤ d

def support (v : Rows n m) (w : Bag m → ℝ) (d : ℕ) : Prop :=
  ∀ X, ∃ S : Finset (Fin n), d ≤ S.card ∧ ∀ i ∈ S, keeps (v i) w X

lemma not_keep {u w : Bag m → ℝ} {X : Bag m} (h : ¬ keeps u w X) :
    ∃ Z, Short Z X ∧ u Z < w Z := by
  by_contra! h'
  exact h ⟨h' X (.inl rfl),fun Z s => ⟨Z,s,h' Z s⟩⟩

lemma inheritTest {u w : Bag m → ℝ} (ceil : ∀ X, u X ≤ w X)
    {X Y : Bag m} (ok : keeps u w X) (dis : Disjoint X Y)
    (pass : Test w X Y) : Test u X Y := by
  rw [test_iff dis] at pass ⊢
  rcases pass with ⟨Z,s,h⟩|⟨Z,s,h⟩
  · exact .inl ⟨Z,s,(ceil Z).trans (h.trans ok.1)⟩
  obtain ⟨T,t,le⟩ := ok.2 Z s
  exact .inr ⟨T,t,(ceil Y).trans (h.trans le)⟩

lemma assign {v : Rows n m} {w : Bag m → ℝ} {d : ℕ}
    (small : budget v w d) (many : support v w d)
    (A : Fin n → Bag m) (sep : ∀ j k, j ≠ k → Disjoint (A j) (A k)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, keeps (v i) w (A (p i)) := by
  classical
  let U := fun j => univ.filter (fun i : Fin n => keeps (v i) w (A j))
  have mem (i j) : i ∈ U j ↔ keeps (v i) w (A j) := by simp [U]
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion U).card := by
    by_cases all : S.biUnion U = univ
    · rw [all]
      exact card_le_card (subset_univ _)
    obtain ⟨i,hi⟩ : ∃ i, i ∉ S.biUnion U := by
      by_contra! h
      exact all (eq_univ_of_forall h)
    have bound : S.card ≤ d := by
      apply small i A S (fun j _ k _ => sep j k)
      intro j hj
      exact not_keep fun e => hi (mem_biUnion.mpr ⟨j,hj,(mem i j).mpr e⟩)
    rcases S.eq_empty_or_nonempty with rfl | ⟨j,hj⟩
    · simp
    obtain ⟨T,ht,ok⟩ := many (A j)
    exact bound.trans (ht.trans (card_le_card fun r hr =>
      mem_biUnion.mpr ⟨j,hj,(mem r j).mpr (ok r hr)⟩))
  obtain ⟨f,inj,hf⟩ := (all_card_le_biUnion_card_iff_exists_injective U).mp hall
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  refine ⟨e.symm,fun i => ?_⟩
  have h : keeps (v (e (e.symm i))) w (A (e.symm i)) :=
    (mem _ _).mp (hf (e.symm i))
  rwa [e.apply_symm_apply] at h

lemma subshort {Z X : Bag m} (s : Short Z X) : Z ⊆ X := by
  rcases s with rfl|⟨g,_,rfl⟩
  · exact Subset.rfl
  exact erase_subset _ _

end EfEnvelope

open Finset EfVacant EfEnvelope in
/-- Matching agents to bundles under a common upper bound on valuations. -/
theorem ef1_envelope_transfer {n m d : ℕ} (v : Rows n m) (w : Bag m → ℝ)
    (ceil : ∀ i X, v i X ≤ w X) (small : budget v w d) (many : support v w d)
    (A : Fin n → Bag m) (sep : ∀ j k, j ≠ k → Disjoint (A j) (A k)) :
    ∃ p : Equiv.Perm (Fin n), ∀ (i : Fin n) (Y : Bag m),
      Disjoint (A (p i)) Y → Test w (A (p i)) Y → Test (v i) (A (p i)) Y := by
  obtain ⟨p,hp⟩ := assign small many A sep
  exact ⟨p,fun i _ => inheritTest (ceil i) (hp i)⟩
