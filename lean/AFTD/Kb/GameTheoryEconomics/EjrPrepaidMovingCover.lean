import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatSplit
import AFTD.Kb.GameTheoryEconomics.EjrFloatPrepaid
import AFTD.Kb.GameTheoryEconomics.EjrFloatFull
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesStart
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrFloatFinish
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchUnion
import AFTD.Kb.GameTheoryEconomics.EjrFloatMove
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal

/-!
# ejr_prepaid_moving_cover

Topic: social_choice   Node: 67fbb73acddd

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Apply the budget split. In the partial branch each marked seed is already a witness, so the weaker seed bound suffices at every repair.

For n voters charge n per purchase and count a per voter. Take integer t≥4, seed set D inside S and demands F in S with mass at least (t+1)n/t. The baseline price is one on seeds and (t−1)/t elsewhere. Active demands pay less than n at baseline. Let V≥4 with 32tV≤2^⌊t/4⌋. Mark a disjoint affordable list with total fresh mass at least n times its length. If every demand missing the marks pays the fee at baseline with seed price decreased by 4/(Vt), and every active demand avoiding the marked seeds has seed mass at least Vn/((V+1)t), the marks admit a prepaid scheme.
-/

set_option maxHeartbeats 1200000
open EJRFloat EJRDues EJRThree EJRPrepaid Finset

theorem ejr_prepaid_moving_cover {n a t V : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {B : Blocks n} (ht : 4≤t)
    (big : 4≤V) (room : 32*t*V ≤ 2^(t/4)) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ins : inside F B) (af : afford S D a B.toFinset)
    (single : ∀ i ∈ S, deg B i ≤ 1)
    (fresh : B.length*n ≤ (∑ i ∈ S, (1-jr D i)*deg B i)*a)
    (out : ∀ G ∈ F, (∀ i ∈ G, deg B i=0) →
      V*t*n ≤ (V*(t-1)*G.card+(V-4)*(G ∩ D).card)*a)
    (se : ∀ G ∈ F, (∀ i ∈ G, i ∈ D → deg B i=0) → EJRBatch.active D a t G →
      V*n ≤ (V+1)*t*(G ∩ D).card*a) :
    ∃ K L c r, scheme S D F B.toFinset a t K L c r := by
  have init (k : ℕ) (i : Fin n) :
      initial D (copies B k) i = 2*jr D i + k*deg B i := by
    unfold initial
    rw [often]
    by_cases d : i ∈ D <;> simp [bonus,jr,d]
  have point (i : Fin n) (si : i ∈ S) := ejr_seed_dues_start ht (single i si)
    (show jr D i ≤ 1 by unfold jr; split <;> omega)
    (show jr (rest S D B.toFinset) i = (1-jr D i)*(1-deg B i) by
      have hits : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := EJRReserve.pos_hits
      rcases (show deg B i=0 ∨ deg B i=1 by have := single i si; omega) with e|e <;>
        by_cases d : i ∈ D <;> simp [rest,jr,hits,si,d,e])
  have pf : B.toFinset ⊆ F := fun G g => ins G (List.mem_toFinset.mp g)
  have memB (k : ℕ) : inside F (copies B k) := fun G g => ins G ((EJRThree.mem B k G).mp g).2
  have memP (k : ℕ) (p : 0<k) (G) (g : G ∈ B.toFinset) :
      G ∈ copies B k := (EJRThree.mem B k G).mpr ⟨p,List.mem_toFinset.mp g⟩
  rcases ejr_float_split ht ds h ins single fresh V with all|start
  · exact ejr_float_full ht big ins af single all out
  refine ejr_float_prepaid ht big room pf af h (memB _) (memP _ (by omega)) ?_ ?_ ?_ start
  · intro i si
    rw [init]
    exact ⟨(point i si).1,(point i si).2.1⟩
  · intro i si u
    rw [init]
    have hits : i ∈ B.toFinset.biUnion id ↔ 0 < deg B i := EJRReserve.pos_hits
    have j : i ∈ rest S D B.toFinset := by
      by_contra e
      simp [jr,e] at u
    have e := mem_sdiff.mp j
    have z : deg B i = 0 := Nat.eq_zero_of_not_pos (mt hits.mpr e.2)
    simp [jr,(mem_sdiff.mp e.1).2,z]
  intro G g low
  apply se G g
  intro i gi d
  have v := low i gi
  rw [init,show jr D i = 1 by simp [jr,d]] at v
  have l := single i ((h G g).1 gi)
  by_contra z
  rw [show deg B i=1 by omega,mul_one] at v
  omega
