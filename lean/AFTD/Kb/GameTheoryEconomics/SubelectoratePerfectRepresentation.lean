import AFTD.Prelude

/-!
# subelectorate_perfect_representation

Topic: social_choice   Node: cd3dc0880057

Provenance: formalization of a published result. Source: arXiv:2612.37812, Definition 6

A committee W provides perfect representation for voter subset S in approval profile A : Fin 12 → Finset (Fin 4) at size k if W.card = k and there exists an assignment π : Fin 12 → Fin 4 such that for every voter v ∈ S, π v ∈ W and π v ∈ A v, and for each candidate c ∈ W, the number of voters v ∈ S with π v = c is equal to S.card / k.
-/

/-- A committee W provides perfect representation for subelectorate S under approval profile A at size k if |W| = k and voters in S can be partitioned equally among members of W such that each voter is assigned an approved candidate. -/
def subelectorate_perfect_representation
    (A : Fin 12 → Finset (Fin 4)) (S : Finset (Fin 12)) (k : ℕ) (W : Finset (Fin 4)) : Prop :=
  W.card = k ∧
  ∃ π : Fin 12 → Fin 4,
    (∀ v ∈ S, π v ∈ W ∧ π v ∈ A v) ∧
    ∀ c ∈ W, (S.filter fun v => π v = c).card = S.card / k
