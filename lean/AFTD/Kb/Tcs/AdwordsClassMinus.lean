import AFTD.Prelude

/-!
# adwords_class_minus

Topic: online_algorithms   Node: e2dbebe008f5

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 3.3

Given natural numbers n and L, a class labeling c : Fin n -> Fin L, a binary relation prec on Fin n, and a class a : Fin L, adwords_class_minus c prec a is the finset of all advertisers i : Fin n such that c i = a and there exists some j : Fin n with c j = a and prec j i.
-/

/-- A priority class without its first member according to the total order prec. -/
noncomputable def adwords_class_minus {n L : ℕ} (c : Fin n → Fin L) (prec : Fin n → Fin n → Prop) (a : Fin L) : Finset (Fin n) :=
  open Classical in
  Finset.univ.filter (fun i => c i = a ∧ ∃ j, c j = a ∧ prec j i)
