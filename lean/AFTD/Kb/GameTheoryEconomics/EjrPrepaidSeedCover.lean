import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesComplete
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesSplit
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidDenseReduction
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesStart

/-!
# ejr_prepaid_seed_cover

Topic: social_choice   Node: 1774ab30ff55

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

A prepaid price scheme exists when some disjoint affordable list of marks intersects every demand, every mark has a fresh quota, and each demand avoiding the marked seeds has seed mass at least (t−1)/t².
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_prepaid_seed_cover {n a t : ℕ} {S D : Finset (Fin n)}
    {F : Finset (Finset (Fin n))} {B : Blocks n} (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (ins : inside F B) (big : ∀ G ∈ B, n ≤ (G \ D).card*a)
    (af : afford S D a B.toFinset)
    (single : ∀ i ∈ S, deg B i ≤ 1)
    (hit : ∀ G ∈ F, ∃ i ∈ G, 0 < deg B i)
    (se : ∀ G ∈ F, (∀ i ∈ G, i ∈ D → deg B i=0) → (t-1)*n ≤ t^2*(G ∩ D).card*a) :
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
  rcases ejr_seed_dues_split ht ds h ins big single with all|start
  · refine ⟨1,copies B (t+1),fun _ => 0,fun i => full t (jr D i) (deg B i),one_pos,
      pf,af,memB _,memP _ (by omega),?_,?_,?_⟩
    · intro i si
      simp only [init,one_mul,zero_mul,add_zero]
      exact ⟨Nat.zero_le _,(point i si).2.2.1,(point i si).2.2.2.1⟩
    · rw [one_mul]
      exact all
    intro G g miss
    obtain ⟨i,gi,m⟩ := hit G g
    have v := miss i gi
    rw [init] at v
    have e : deg B i = 1 := by have := single i ((h G g).1 gi); omega
    rw [e,mul_one] at v
    omega
  refine ⟨t,ejr_seed_dues_complete ht ds h pf af _ (memB _) (memP _ (by omega)) ?_ ?_ start⟩
  · intro i si
    rw [init]
    exact ⟨(point i si).1,(point i si).2.1⟩
  intro G g low
  apply se G g
  intro i gi d
  have v := low i gi
  rw [init,show jr D i = 1 by simp [jr,d]] at v
  have l := single i ((h G g).1 gi)
  by_contra z
  rw [show deg B i=1 by omega,mul_one] at v
  omega
