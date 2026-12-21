import AFTD.Prelude
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeKMinusThreeCopBoundFromSix
import AFTD.Kb.Tcs.P5FreeTwoCopBound

/-!
# sivaraman_path_free_cop_number_conjecture

Topic: graphs   Node: a354ceb15018

Provenance: formalization of a published result. Source: Alexander Clow, Cops and Robbers on Graphs without Long or Short Holes, arXiv:2610.36290, Conjecture 1.1 (Sivaraman, 2019)

Sivaraman's conjecture: for every finite connected simple graph G and every integer k at least 5, if G has no induced path on k vertices, then k minus 3 cops have a winning strategy in the standard perfect-information cops and robber game on G.
-/

theorem sivaraman_path_free_cop_number_conjecture {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) (k : ℕ) (hk : 5 ≤ k) (hp : IsPkFree G k) : HasCopWinStrategy G (k - 3) := by
  by_cases eq : k=5
  · subst k;exact p5_free_two_cop_bound G hconn hp
  exact pk_free_k_minus_three_cop_bound_from_six G hconn k (by omega) hp
