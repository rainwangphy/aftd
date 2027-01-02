import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_support_clique

Topic: combinatorics   Node: baa59005601e

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let n,t be natural and A a nonempty finite collection of subsets of Fin n. Each member has cardinality t+1. Every intersection of two members has size at least t. Then either there is a set R of t labels contained in every member of A or there is a set V of t+2 labels containing every member of A.
-/

open UBound Finset

theorem ulam_support_clique {n t : ℕ} (A : Finset (Pool n)) (ne : A.Nonempty)
    (size : ∀ S ∈ A, S.card = t+1)
    (meet : ∀ S ∈ A, ∀ T ∈ A, t ≤ (S ∩ T).card) :
    (∃ R : Pool n, R.card = t ∧ ∀ S ∈ A, R ⊆ S) ∨
    (∃ V : Pool n, V.card = t+2 ∧ ∀ S ∈ A, S ⊆ V) := by
  classical
  obtain ⟨S,hs⟩ := ne
  have sc := size S hs
  by_cases unique : ∀ T ∈ A, T = S
  · obtain ⟨R,rs,rc⟩ := exists_subset_card_eq (show t ≤ S.card by omega)
    exact Or.inl ⟨R,rc,fun T ht => rs.trans (unique T ht).symm.subset⟩
  obtain ⟨T,hT⟩ := not_forall.mp unique
  obtain ⟨ht,ts⟩ := Classical.not_imp.mp hT
  have tc := size T ht
  let R := S ∩ T
  let V := S ∪ T
  have rc : R.card = t := by
    have lower : t ≤ R.card := meet S hs T ht
    by_contra wrong
    have es : R = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    have et : R = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ts (et.symm.trans es)
  have vc : V.card = t+2 := by
    have eq : V.card + R.card = S.card + T.card := card_union_add_card_inter S T
    omega
  -- If W misses a common point, the two intersections already exhaust W.
  have inside (W : Pool n) (hw : W ∈ A) (miss : ¬ R ⊆ W) : W ⊆ V := by
    have sub : (W ∩ S) ∩ (W ∩ T) ⊆ R :=
      inter_subset_inter inter_subset_right inter_subset_right
    have small : ((W ∩ S) ∩ (W ∩ T)).card < t := by
      by_contra! big
      have eq := eq_of_subset_of_card_le sub (by omega)
      exact miss (eq.symm.subset.trans (inter_subset_left.trans inter_subset_left))
    have ws := meet W hw S hs
    have wt := meet W hw T ht
    have wc := size W hw
    have count := card_union_add_card_inter (W ∩ S) (W ∩ T)
    have cover : (W ∩ S) ∪ (W ∩ T) = W :=
      eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    exact cover.symm.subset.trans (union_subset_union inter_subset_right inter_subset_right)
  by_cases common : ∀ W ∈ A, R ⊆ W
  · exact Or.inl ⟨R,rc,common⟩
  obtain ⟨W,hW⟩ := not_forall.mp common
  obtain ⟨hw,miss⟩ := Classical.not_imp.mp hW
  have wv := inside W hw miss
  refine Or.inr ⟨V,vc,?_⟩
  intro Z hz
  -- A set with a point outside V would meet W only in the incomplete core.
  by_contra outside
  have rz : R ⊆ Z := by
    by_contra h
    exact outside (inside Z hz h)
  have rv : R ⊆ V := inter_subset_left.trans subset_union_left
  have zc := size Z hz
  have small : (Z ∩ V).card < Z.card := by
    by_contra! big
    have eq : Z ∩ V = Z := eq_of_subset_of_card_le inter_subset_left big
    exact outside (eq.symm.subset.trans inter_subset_right)
  have eq : R = Z ∩ V := eq_of_subset_of_card_le (subset_inter rz rv) (by omega)
  have sub : Z ∩ W ⊆ R := (inter_subset_inter (Subset.refl Z) wv).trans eq.symm.subset
  have large := meet Z hz W hw
  have allR : Z ∩ W = R := eq_of_subset_of_card_le sub (by omega)
  exact miss (allR.symm.subset.trans inter_subset_right)
