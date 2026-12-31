import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFloatBound
import AFTD.Kb.GameTheoryEconomics.EjrFloatShift
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrFloatDyadic
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists

/-!
# ejr_float_move

Topic: social_choice   Node: 49b76f3715ec

Provenance: helper lemma. OP-22, IN-3649. Price method for nested committees in arXiv:2007.01795 Section 7.1 Question 2. See the campaign notes on moving prices. Split the sums by membership in the purchased demand and apply the local increment identities. Also charge changes of the bank at the current price rises plus an initialization cost per voter.

Let h count purchases with two additional hits on seeds. Write U for ordinary fresh voters, outside the seeds and promoted demands. Slots count unused hits up to t+1 on seeds. Buy an unwitnessed G in S once. Slots decrease by the number of seeds in G and face, the sum of raw balances, increases by (t−1) times its size plus the same seed count.
-/

namespace EJRFloat
open EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000
variable {n a t d b Q I : ℕ} {S D G U : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {f : ℕ → ℕ}

def slots (S D : Finset (Fin n)) (t : ℕ) (h : Fin n → ℕ) :=
  ∑ i ∈ S, jr D i * (t+1-h i)
def face (S D U : Finset (Fin n)) (t : ℕ) (h : Fin n → ℕ) :=
  ∑ i ∈ S, raw t (jr D i) (jr U i) (h i)

lemma inc (D G : Finset (Fin n)) (M : Blocks n) (i : Fin n) :
    initial D (G::M) i = initial D M i + jr G i := by
  by_cases gi : i ∈ G <;> simp [initial,more,jr,gi]; omega

lemma scale (D : Finset (Fin n)) (i : Fin n) : jr D i ≤ 1 := by
  unfold jr
  split <;> omega

lemma small (S D : Finset (Fin n)) (P : Finset (Finset (Fin n))) (i : Fin n) :
    jr D i + jr (rest S D P) i ≤ 1 := by
  by_cases d : i ∈ D
  · have w : i ∉ rest S D P := fun u => (mem_sdiff.mp (mem_sdiff.mp u).1).2 d
    simp [jr,d,w]
  simpa [jr,d] using scale (rest S D P) i

lemma liftSum (S D G : Finset (Fin n)) (gs : G ⊆ S) :
    ∑ i ∈ S, jr D i * jr G i = (G ∩ D).card := by
  have e : ∀ i, jr D i * jr G i = jr (G ∩ D) i := by
    intro i
    by_cases x : i ∈ G <;> by_cases y : i ∈ D <;> simp [jr,x,y]
  simp_rw [e]
  exact sumJ (inter_subset_left.trans gs)

lemma boostSum (G S : Finset (Fin n)) (gs : G ⊆ S) (z : Fin n → ℕ) :
    ∑ i ∈ S, z i * jr G i = ∑ i ∈ G, z i := by
  simp only [jr,mul_ite,mul_one,mul_zero,←sum_filter]
  congr 1
  ext
  simp
  exact fun hg => gs hg

lemma bankStep (gs : G ⊆ S) (db : d≤b) (first : ∑ j ∈ range (b+1), f j ≤ I) :
    bank S U f d (initial D (G::M)) ≤ bank S U f d (initial D M) +
      (∑ i ∈ G, boost U f d (initial D M) i) + I*G.card := by
  have e : I*G.card = ∑ i ∈ S, I * jr G i := by rw [←mul_sum,sumJ gs]
  rw [e,←boostSum G S gs]
  unfold bank
  rw [←sum_add_distrib,←sum_add_distrib]
  refine sum_le_sum fun i si => ?_
  simp only [inc,boost]
  by_cases m : i ∈ G
  · by_cases u : i ∈ U
    · simpa [jr,m,u] using stepUp f db first (initial D M i)
    simp [jr,m,u]
  simp [jr,m]

end EJRFloat
open EJRFloat EJRThree EJRPrepaid Finset
set_option maxHeartbeats 1500000

theorem ejr_float_move {n t : ℕ} {S D U G : Finset (Fin n)} {M : Blocks n}
    (ht : 4≤t) (gs : G ⊆ S) (low : ∀ i ∈ G, initial D M i ≤ t) :
    slots S D t (initial D (G::M)) + (G ∩ D).card = slots S D t (initial D M) ∧
    face S D U t (initial D (G::M)) =
      face S D U t (initial D M) + (t-1)*G.card + (G ∩ D).card := by
  have e := liftSum S D G gs
  have q : (t-1)*G.card = ∑ i ∈ S, (t-1) * jr G i := by rw [←mul_sum,sumJ gs]
  rw [q,←e]
  unfold slots face
  simp only [←sum_add_distrib]
  constructor
  · refine sum_congr rfl fun i si => ?_
    rw [inc,←mul_add]
    by_cases m : i ∈ G
    · have y := low i m
      rw [show jr G i=1 by simp [jr,m]]
      congr 1
      omega
    simp [jr,m]
  refine sum_congr rfl fun i si => ?_
  rw [inc]
  by_cases m : i ∈ G
  · rw [show jr G i=1 by simp [jr,m],hit_eq ht _ _ _ (scale D i),min_eq_left (scale D i)]
    omega
  simp [jr,m]
