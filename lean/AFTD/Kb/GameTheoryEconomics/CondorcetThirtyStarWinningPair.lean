import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_thirty_star_winning_pair

Topic: social_choice   Node: 40de38279cf6

Provenance: helper lemma. OP-4157, harvest IN-2926. IN-2832, experiments 80418 and 80498. Structural obstruction for the thirty-candidate truncation in state/campaigns/condorcet_four_tools/s2832/elect/README.md. The hypotheses describe symmetry and support and do not encode the clock process. Calibration and support checked in experiment 81938.

Index 30 candidates by ordered pairs of distinct labels from six labels. Suppose every relabeling preserves the number of votes in each pairwise comparison, and every strict order of any three distinct candidates occurs. Then the two orientations of the pair of labels 0 and 1 form a Condorcet winning set.
-/

open Finset
namespace CondorcetStarDeck

abbrev Star := {p : Fin 6 × Fin 6 // p.1 ≠ p.2}

def relabel (π : Equiv.Perm (Fin 6)) (x : Star) : Star :=
  ⟨(π x.1.1, π x.1.2), fun h => x.2 (π.injective h)⟩

def forward : Star := ⟨(0,1), by decide⟩
def backward : Star := ⟨(1,0), by decide⟩

lemma exchange (x y : Star) (h : x.1.1 ≠ y.1.2) (g : x.1.2 ≠ y.1.1) :
    ∃ π : Equiv.Perm (Fin 6), relabel π x = y ∧ relabel π y = x := by
  refine ⟨(Equiv.swap x.1.1 y.1.1).trans (Equiv.swap x.1.2 y.1.2), ?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (Equiv.swap x.1.2 y.1.2) (Equiv.swap_apply_left x.1.1 y.1.1)).trans
        (Equiv.swap_apply_of_ne_of_ne g.symm y.2)
    · exact (congrArg (Equiv.swap x.1.2 y.1.2)
        (Equiv.swap_apply_of_ne_of_ne x.2.symm g)).trans (Equiv.swap_apply_left _ _)
  · apply Subtype.ext
    apply Prod.ext
    · exact (congrArg (Equiv.swap x.1.2 y.1.2) (Equiv.swap_apply_right x.1.1 y.1.1)).trans
        (Equiv.swap_apply_of_ne_of_ne x.2 h)
    · exact (congrArg (Equiv.swap x.1.2 y.1.2)
        (Equiv.swap_apply_of_ne_of_ne h.symm y.2.symm)).trans (Equiv.swap_apply_right _ _)

lemma one_exchange (x : Star) :
    (∃ π, relabel π x = forward ∧ relabel π forward = x) ∨
    (∃ π, relabel π x = backward ∧ relabel π backward = x) := by
  by_cases h : x.1.1 = 1
  · exact Or.inr (exchange x backward (show x.1.1 ≠ 0 by simp [h])
      (fun e => x.2 (h.trans e.symm)))
  by_cases g : x.1.2 = 0
  · exact Or.inr (exchange x backward (fun e => x.2 (e.trans g.symm))
      (show x.1.2 ≠ 1 by simp [g]))
  exact Or.inl (exchange x forward h g)

def votes {n : ℕ} (P : Fin n → Equiv.Perm (Fin 30)) (a b : Fin 30) :=
  (univ.filter fun v => P v a < P v b).card

lemma strict_count {n : ℕ} (P : Fin n → Equiv.Perm (Fin 30)) (S : Finset (Fin 30))
    (a b c : Fin 30) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b)
    (tie : votes P a b = votes P b a)
    (support : ∃ v, P v c < P v a ∧ P v a < P v b) :
    2 * (univ.filter fun v => ∀ d ∈ S, P v a < P v d).card < n := by
  have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun v => P v a < P v b)
  have rev : (univ.filter fun v => ¬ P v a < P v b) =
      (univ.filter fun v => P v b < P v a) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h (fun e => hab ((P v).injective e.symm)), le_of_lt⟩
  rw [rev, card_univ, Fintype.card_fin] at split
  have smaller : (univ.filter fun v => ∀ d ∈ S, P v a < P v d).card < votes P a b := by
    apply card_lt_card
    constructor
    · intro v hv
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2 b hb⟩
    · intro sub
      obtain ⟨v, hca, hv⟩ := support
      have h := sub (mem_filter.mpr ⟨mem_univ v, hv⟩)
      exact (not_lt_of_ge hca.le) ((mem_filter.mp h).2 c hc)
  unfold votes at tie smaller
  omega

end CondorcetStarDeck

open CondorcetStarDeck

theorem condorcet_thirty_star_winning_pair {n : ℕ} (P : Fin n → Equiv.Perm (Fin 30))
    (e : CondorcetStarDeck.Star ≃ Fin 30)
    (symm : ∀ (π : Equiv.Perm (Fin 6)) (x y : CondorcetStarDeck.Star),
      votes P (e x) (e y) = votes P (e (relabel π x)) (e (relabel π y)))
    (support : ∀ a b c : Fin 30, a ≠ b → a ≠ c → b ≠ c →
      ∃ v, P v c < P v a ∧ P v a < P v b) :
    ({e forward, e backward} : Finset (Fin 30)).card = 2 ∧
      is_condorcet_winning_set P {e forward, e backward} := by
  have diff : e forward ≠ e backward := fun h =>
    (show forward ≠ backward by decide) (e.injective h)
  refine ⟨by simp [diff], ?_⟩
  intro a ha
  have hf : a ≠ e forward := fun h => ha (by simp [h])
  have hb : a ≠ e backward := fun h => ha (by simp [h])
  rcases one_exchange (e.symm a) with ⟨π, hx, hy⟩ | ⟨π, hx, hy⟩
  · refine CondorcetStarDeck.strict_count P _ a (e forward) (e backward) (by simp) (by simp) hf
      ?_ (support _ _ _ hf hb diff)
    simpa only [hx, hy, Equiv.apply_symm_apply] using symm π (e.symm a) forward
  · refine CondorcetStarDeck.strict_count P _ a (e backward) (e forward) (by simp) (by simp) hb
      ?_ (support _ _ _ hb hf diff.symm)
    simpa only [hx, hy, Equiv.apply_symm_apply] using symm π (e.symm a) backward
