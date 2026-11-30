import AFTD.Prelude

/-!
# is_weighted_uncovered

Topic: social_choice   Node: 1ad1a7d753c1

Provenance: formalization of a published result. Source: arXiv:2611.30683, Section 4, p. 23; Munagala and Wang (2019)

Given a finite type of voters V, a type of candidates C, a preference profile prof : V → LinearOrder C assigning each voter a linear order on C, a real parameter lam, a finite candidate set S : Finset C, and a candidate c : C, is_weighted_uncovered prof lam S c asserts that c is in S and for every candidate c' in S with c' ≠ c, either (1 - lam) * |V| ≤ |{v ∈ V | (prof v).lt c' c}|, or there exists c'' in S with c'' ≠ c and c'' ≠ c' such that (1 - lam) * |V| ≤ |{v ∈ V | (prof v).lt c'' c}| and lam * |V| ≤ |{v ∈ V | (prof v).lt c' c''}|.
-/

/-- A candidate c in S is in the lam-weighted uncovered set of S if for every c' in S different from c, c directly beats c' with at least (1-lam)|V| votes or there is an intermediate candidate c'' in S beating c' with lam|V| votes while c beats c'' with (1-lam)|V| votes. -/
def is_weighted_uncovered {V C : Type*} [Fintype V]
    (prof : V → LinearOrder C) (lam : ℝ) (S : Finset C) (c : C) : Prop :=
  c ∈ S ∧
  ∀ c' ∈ S, c' ≠ c →
    (1 - lam) * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter (fun v : V => (prof v).lt c' c)).card : ℝ) ∨
    ∃ c'' ∈ S, c'' ≠ c ∧ c'' ≠ c' ∧
      (1 - lam) * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter (fun v : V => (prof v).lt c'' c)).card : ℝ) ∧
      lam * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter (fun v : V => (prof v).lt c' c'')).card : ℝ)
