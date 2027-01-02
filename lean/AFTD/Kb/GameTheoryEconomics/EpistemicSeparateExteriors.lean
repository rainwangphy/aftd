import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicDirectedOfRemovableSupport
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle

/-!
# epistemic_separate_exteriors

Topic: fair_division   Node: e6d388a8435d

Provenance: helper lemma. IN-3936, OP-4721. Joint epistemic EFX for monotone goods, arXiv:2612.44756 Section 5. Compare arXiv:2604.18216 Section 5. See state/campaigns/monotone_goods_eefx_and_reefx/levels-3936.md

Take three arbitrary utility tables in order c,a,b and two partitions Q,P,Z and Q,H,K. Assume c and b accept their own slots in both partitions, a on P covers Q and has a three-agent forward certificate, and a on H covers K. Then TwoReservations.Holds v Q, meaning there exists a complete EEFX allocation giving Q to c in which c and b accept their own bundles and a covers Q, and there exists a possibly different complete REEFX allocation giving Q to c in which c and b accept their own bundles and a covers the bundle of b. Cover means weakly preferring the held slot to every one-good deletion of the other slot, and accept means covering both rivals.
-/

namespace TwoReservations
open EpistemicTriple Finset

variable {m : ℕ}
def Holds (v : Fin 3 → Row m) (Q : Bag m) :=
  (∃ σ : Fin m → Fin 3, bundle_of σ 0 = Q ∧ is_alpha_eefx_allocation v 1 σ ∧
    Seat (v 0) Q (bundle_of σ 1) (bundle_of σ 2) ∧
    Safe (v 1) (bundle_of σ 1) Q ∧ Seat (v 2) (bundle_of σ 2) Q (bundle_of σ 1)) ∧
  (∃ σ : Fin m → Fin 3, bundle_of σ 0 = Q ∧ is_reefx_allocation v σ ∧
    Seat (v 0) Q (bundle_of σ 1) (bundle_of σ 2) ∧
    Safe (v 1) (bundle_of σ 1) (bundle_of σ 2) ∧
    Seat (v 2) (bundle_of σ 2) Q (bundle_of σ 1))

def Views (a b : Row m) (Q : Bag m) :=
  ∃ H K, Split Q H K ∧ Seat a H Q K ∧ Seat a K Q H ∧ Seat b Q H K

lemma presented (σ : Fin m → Fin 3) :
    Split (bundle_of σ 0) (bundle_of σ 1) (bundle_of σ 2) := by
  intro g
  simp only [bundle_of, mem_filter, mem_univ, true_and]
  generalize σ g = i
  fin_cases i <;> decide

end TwoReservations
open EpistemicTriple TwoReservations

theorem epistemic_separate_exteriors {m : ℕ} (v : Fin 3 → Row m)
    {Q P Z H K : Bag m}
    (s : Split Q P Z) (c : Seat (v 0) Q P Z)
    (a : Safe (v 1) P Q) (b : Seat (v 2) Z Q P)
    (f : is_alpha_eefx_bundle (v 1) 3 1 P)
    (d : Split Q H K) (e : Seat (v 0) Q H K)
    (u : Safe (v 1) H K) (w : Seat (v 2) K Q H) :
    Holds v Q := by
  obtain ⟨σ,s0,s1,s2⟩ := realize s
  obtain ⟨τ,t0,t1,t2⟩ := realize d
  constructor
  · refine ⟨σ,s0,?_,by rw [s1,s2]; exact c,by rw [s1]; exact a,by rw [s1,s2]; exact b⟩
    intro i
    fin_cases i <;> dsimp
    · rw [s0]
      exact EpistemicSupport.cert s c
    · rw [s1]
      exact f
    · rw [s2]
      exact EpistemicSupport.cert s.last.swap b
  refine ⟨τ,t0,?_,by rw [t1,t2]; exact e,by rw [t1,t2]; exact u,by rw [t1,t2]; exact w⟩
  intro i
  fin_cases i <;> dsimp
  · refine ⟨σ,s0.trans t0.symm,?_⟩
    intro j hj
    rw [t0]
    fin_cases j <;> simp [s1,s2] at hj ⊢
    · exact a
    · exact b.1
  · refine ⟨τ,rfl,?_⟩
    intro j hj
    rw [t1]
    fin_cases j <;> simp [t0,t2] at hj ⊢
    · exact e.1
    · exact w.2
  · refine ⟨τ,rfl,?_⟩
    intro j hj
    rw [t2]
    fin_cases j <;> simp [t0,t1] at hj ⊢
    · exact e.2
    · exact u
