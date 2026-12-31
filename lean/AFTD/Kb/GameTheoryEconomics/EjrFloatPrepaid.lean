import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatWalk
import AFTD.Kb.GameTheoryEconomics.EjrFloatDyadic
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrFloatFinish
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrFloatShift
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion

/-!
# ejr_float_prepaid

Topic: social_choice   Node: dd73dcb549b2

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. At zero ordinary hits the energy vanishes. Start at the largest shift given by the dyadic bound.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. Write face for total baseline balances at scale t before clipping. A wallet of X means V times face covers Vt times required expenditure, 3aX and a times the number of slots. Take V≥4 with 32tV≤2^⌊t/4⌋. Assume the initial list contains its affordable promotions and has h≤t+1, h plus the ordinary indicator positive, and h zero on U. If there is a wallet of X equal to the number of slots and active demands still lacking witnesses have seed mass at least Vn/((V+1)t), there is a scheme for these promotions.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_prepaid {n a t V : ℕ} {S D : Finset (Fin n)}
    {M : Blocks n} {F P : Finset (Finset (Fin n))}
    (ht : 4≤t) (big : 4≤V) (room : 32*t*V ≤ 2^(t/4)) (pf : P ⊆ F) (af : afford S D a P) 
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ins : inside F M) (incP : ∀ G ∈ P, G ∈ M)
    (cap : reach S D (rest S D P) M t)
    (fresh : ∀ i ∈ S, jr (rest S D P) i=1 → initial D M i=0)
    (target : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) →
      EJRBatch.active D a t G → V*n ≤ (V+1)*t*(G ∩ D).card*a)
    (w : wallet S D (rest S D P) M a t V (slots S D t (initial D M))) :
    ∃ K L c r, scheme S D F P a t K L c r := by
  obtain ⟨b,Q,I,f,l,q,c,v,sl,ini,e⟩ := ejr_float_dyadic room
  refine ⟨_,ejr_float_walk ht q big pf af h l c v sl ini e le_rfl ins incP cap target w ?_⟩
  have z : bank S (rest S D P) f b (initial D M) = 0 := by
    refine sum_eq_zero fun i si => ?_
    by_cases u : jr (rest S D P) i=1
    · simp [fresh i si u,energy]
    rw [show jr (rest S D P) i=0 by have := scale (rest S D P) i;omega,zero_mul]
  simp [stable,z]
