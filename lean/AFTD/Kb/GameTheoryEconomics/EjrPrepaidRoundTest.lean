import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAtomCover
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidReduction
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.EjrAtomBudget

/-!
# ejr_prepaid_round_test

Topic: social_choice   Node: ab91d3903073

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Pass to a minimal failing subfamily. Every active demand there satisfies the test range for its size g and seed count s. Set q=n, L=2n+(t−1)a. A single voter in any fresh intersection contributes enough, and each active mark has more than a fresh quota.

For t≥4 take a units per voter and n per quota. At prices (t−1)/t on fresh voters and one on seeds, write d(G) for t times the positive part of the fee shortfall against a quota. Call G active if d(G)>0. Write x(G) for the fresh mass. For all natural g,s with (t+1)n≤gta<(t+1)n+sa the arithmetic test requires (2n+(t−1)a) times the positive part of tn−((t−1)g+s)a to be at most na. With n>0 and any seeds in S, if each demand is contained in S with mass at least (t+1)n/t, this arithmetic test suffices for a prepaid scheme.
-/

namespace EJRAtom
open Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000
variable {n a t L q : ℕ} {S D G : Finset (Fin n)} {F B : Finset (Finset (Fin n))}

def roundTest (n a t : ℕ) :=
  ∀ g s : ℕ, (t+1)*n ≤ g*(t*a) → g*(t*a) < (t+1)*n+s*a →
    (2*n+(t-1)*a)*(t*n-((t-1)*g*a+s*a)) ≤ n*a

end EJRAtom

open EJRAtom Finset EJRPrepaid EJRStrip EJRThree EJRBatch
set_option maxHeartbeats 1800000

theorem ejr_prepaid_round_test {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} (hn : 0<n) (ht : 4≤t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (test : roundTest n a t) : possible S D F a t := by
  by_contra fail
  obtain ⟨V,E,J,_,_,_,ev,u,hard,no⟩ := EJRStrip.minimum hn ht ds h fail
  let L := 2*n+(t-1)*a
  have bound (G) (g : G ∈ J) (ac : active E a t G) : L*unpaidMass E a t G ≤ n*a := by
    have bad := hard.2.2 G g (EJRBatch.large ht (u G g).2 ac).le
    exact test _ _ (u G g).2 (by linarith only [bad,Nat.zero_le ((freeSeeds E J G).card*a)])
  apply no
  refine ejr_prepaid_atom_cover (L:=L) (q:=n) hn ht (by unfold L;omega)
    (by unfold L;omega) ev u ?_ ?_
  · intro G g ac
    have b := Nat.mul_le_mul_left (t-1) (bound G g ac)
    have c := Nat.mul_le_mul_left ((t-1)*a) (EJRBatch.large ht (u G g).2 ac).le
    unfold L at *
    linarith only [b,c]
  intro G g ac H _ _ meet dis
  obtain ⟨i,x,y⟩ := not_disjoint_iff.mp meet
  have one : 1 ≤ (G ∩ (H \ E)).card := card_pos.mpr
    ⟨i,mem_inter.mpr ⟨x,mem_sdiff.mpr ⟨y,fun d => disjoint_left.mp dis x (mem_inter.mpr ⟨d,y⟩)⟩⟩⟩
  linarith only [bound G g ac,Nat.mul_le_mul_left (n*a) one]
