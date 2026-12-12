import AFTD.Prelude

/-!
# Distinguishes

Topic: combinatorics   Node: c82667f75461

Provenance: formalization of a published result. Source: arXiv:2612.16887 (A Short Combinatorial Proof of the Eventown Theorem), Section 2

A finite set S distinguishes a family F of finite sets if for all A, B ∈ F, A ∩ S = B ∩ S implies A = B.
-/

/-- A set S distinguishes a family F if distinct members of F have distinct traces on S. -/
def Distinguishes {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (S : Finset α) : Prop := ∀ A ∈ F, ∀ B ∈ F, A ∩ S = B ∩ S → A = B
