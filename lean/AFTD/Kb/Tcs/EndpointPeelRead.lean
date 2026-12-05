import AFTD.Prelude

/-!
# endpoint_peel_read

Topic: graphs   Node: 67ae8f26398a

Provenance: helper lemma. Fixed-core reconstruction in arXiv:2612.02091v1, Corollary 4.6 and Appendix G.4. The endpoint moment argument is an auxiliary derivation for the reflected-spine case.

For S the set of prior times using the distinguished endpoint, return the signal observed at time r. If r belongs to S use x at the number of past times in S. Otherwise use y at the number of past times outside S.
-/

open Finset in
def endpoint_peel_read (x y : ℕ → ℝ) (S : Finset ℕ) (r : ℕ) : ℝ :=
  if r ∈ S then x ((range r ∩ S).card) else y ((range r \ S).card)
