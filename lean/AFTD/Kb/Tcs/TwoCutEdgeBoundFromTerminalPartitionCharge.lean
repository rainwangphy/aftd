import AFTD.Prelude
import AFTD.Kb.Tcs.DCutFullForcingCertificateImmuneAndDensity

/-!
# two_cut_edge_bound_from_terminal_partition_charge

Topic: graphs   Node: 60c4b4845a0c

Provenance: helper lemma. OP-2092, Question 1 in https://arxiv.org/html/2611.26556v1. Campaign IN-1384.

For a finite simple graph let the charge of a labeling be the number of ordered crossings plus six times the total number of distinct labels visible in each closed neighborhood. Suppose every labeling for which no merge of two occupied labels lowers this charge by 30 has charge at least 6|V|+30(k−1), where k is the number of occupied labels and subtraction is natural. Then the graph has 7|E| ≥ 15(|V|−1).
-/

open Finset
open scoped Classical
noncomputable section
open ImmuneMerge2092
end
open ImmuneMerge2092

open scoped Classical in
theorem two_cut_edge_bound_from_terminal_partition_charge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (terminal : ∀ f : V → V,
      (∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, a ≠ b →
        ImmuneMerge2092.weight G 2 f < ImmuneMerge2092.weight G 2 (ImmuneMerge2092.merge a b ∘ f) + 30) →
      6*Fintype.card V + 30*((Finset.univ.image f).card - 1) ≤ ImmuneMerge2092.weight G 2 f) :
    15*(Fintype.card V - 1) ≤ 7*G.edgeFinset.card := by
  classical
  have bound (n : ℕ) : ∀ f : V → V, (Finset.univ.image f).card = n →
      6*Fintype.card V + 30*(n-1) ≤ weight G 2 f := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro f eq
      by_cases stable : ∀ a ∈ Finset.univ.image f, ∀ b ∈ Finset.univ.image f, a ≠ b →
          weight G 2 f < weight G 2 (merge a b ∘ f)+30
      · simpa [eq] using terminal f stable
      push Not at stable
      obtain ⟨a,ha,b,hb,ab,paid⟩ := stable
      let g := merge a b ∘ f
      have e : Finset.univ.image g = (Finset.univ.image f).image (merge a b) := by
        simp [g,Finset.image_image,Function.comp_def]
      have few : (Finset.univ.image g).card < n := by
        have l := cardinal_drop (Finset.univ.image f) a b ab ha hb
        rw [e]; omega
      have keep := labels f a b
      change (Finset.univ.image f).card ≤ (Finset.univ.image g).card+1 at keep
      have low := ih _ few g rfl
      change weight G 2 g + 30 ≤ weight G 2 f at paid
      omega
  have endp := bound _ (id : V → V) (by simp : (Finset.univ.image (id : V → V)).card = Fintype.card V)
  rw [ImmuneMerge2092.initial G 2 (by decide)] at endp
  omega
