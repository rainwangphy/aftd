import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesStep
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrAdaptiveLinkedRepairs
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrSeedDuesLocal
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_seed_dues_complete

Topic: social_choice   Node: 9c58494d5e3c

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. An approach to ejr_prepaid_schemes_exist that prices unsupported demands before making repairs. Uses the disjoint mark method and a separate reserve for remaining seed hits.

Any initial list with sufficient balance after reserving a charge for each remaining seed slot can be completed if each unwitnessed claim has at least (t−1)/t² seed mass. The initial hits must lie between the eligibility lower bound and the witness threshold.
-/

set_option maxHeartbeats 1200000
open EJRDues EJRThree EJRPrepaid Finset

theorem ejr_seed_dues_complete {n a t : ℕ} {S D : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} (ht : 4 ≤ t) (ds : D ⊆ S)
    (h : ∀ G ∈ F, G ⊆ S ∧ (t+1)*n ≤ G.card*(t*a))
    (pf : P ⊆ F) (af : afford S D a P)
    (M : Blocks n) (ins : inside F M) (included : ∀ G ∈ P, G ∈ M)
    (cap : ∀ i ∈ S, initial D M i ≤ t+1 ∧ 1 ≤ initial D M i + jr (rest S D P) i)
    (target : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → (t-1)*n ≤ t^2*(G ∩ D).card*a)
    (wealth : (t-1)*t*(M.length*n+(D.card+S.card)*a)+t*(t+1)*D.card*a ≤
      (∑ i ∈ S, cash t (jr D i) (jr (rest S D P) i) (initial D M i))*a) :
    ∃ L c r, scheme S D F P a t t L c r := by
  let U := rest S D P
  have mix (i : Fin n) (_ : i ∈ S) : jr D i + jr U i ≤ 1 := by
    by_cases d : i ∈ D
    · have w : i ∉ U := fun u => (mem_sdiff.mp (mem_sdiff.mp u).1).2 d
      simp [jr,d,w]
    simp [jr,d]
    split <;> omega
  let left (L : Blocks n) := ∑ i ∈ S, (t+1-initial D L i)
  suffices run : ∀ k, left M ≤ k → ∃ L c r, scheme S D F P a t t L c r from
    run (left M) le_rfl
  intro k
  induction k using Nat.strong_induction_on generalizing M with
  | h k ih =>
    intro bound
    let c := fun i => fee t (jr D i) (jr U i) (initial D M i)
    let r := fun i => value t (jr D i) (jr U i) (initial D M i)
    by_cases pays : ∀ G ∈ F, (∀ i ∈ G, initial D M i ≤ t) → t*n ≤ (∑ i ∈ G, c i)*a
    · refine ⟨M,c,r,by omega,pf,af,ins,included,fun i si =>
        ejr_seed_dues_local ht (cap i si).1 (mix i si) (cap i si).2,?_,pays⟩
      have upper : (∑ i ∈ S, cash t (jr D i) (jr U i) (initial D M i)) ≤
          (t-1)*(∑ i ∈ S, r i)+t*(t+1)*D.card := by
        rw [← sumJ ds, mul_sum,mul_sum,← sum_add_distrib]
        refine sum_le_sum fun i si => Nat.add_le_add le_rfl ?_
        have last := Nat.mul_le_mul_left (t*jr D i) (cap i si).1
        linarith only [last]
      apply Nat.le_of_mul_le_mul_left _ (show 0<t-1 by omega)
      change (t-1)*t*(M.length*n+(D.card+S.card)*a)+t*(t+1)*D.card*a ≤
        (∑ i ∈ S, cash t (jr D i) (jr U i) (initial D M i))*a at wealth
      linarith only [wealth,Nat.mul_le_mul_right a upper]
    push Not at pays
    obtain ⟨G,g,low,cheap⟩ := pays
    have sub := (h G g).1
    have eq (i : Fin n) : initial D (G::M) i = initial D M i + jr G i := by
      by_cases gi : i ∈ G <;> simp [initial,more,jr,gi] <;> omega
    have less : left (G::M) < left M := by
      apply sum_lt_sum
      · intro i _
        rw [eq]
        omega
      have plus : 0 < t*n := lt_of_le_of_lt (Nat.zero_le _) cheap
      have ne : G.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_right (b:=t*a)
        (lt_of_lt_of_le (by linarith only [plus,Nat.zero_le n]) (h G g).2))
      obtain ⟨i,gi⟩ := ne
      refine ⟨i,sub gi,?_⟩
      rw [eq,show jr G i=1 by simp [jr,gi]]
      have := low i gi
      omega
    refine ih _ (less.trans_le bound) (G::M) ?_ ?_ ?_ ?_ ?_ le_rfl
    · intro H hm
      exact (List.mem_cons.mp hm).elim (fun e => e.symm ▸ g) (ins H)
    · exact fun H hv => List.mem_cons_of_mem _ (included H hv)
    · intro i si
      rw [eq]
      have := cap i si
      by_cases gi : i ∈ G
      · have z := low i gi
        rw [show jr G i=1 by simp [jr,gi]]
        omega
      simp only [show jr G i=0 by simp [jr,gi],add_zero]
      exact this
    · intro H f l
      apply target H f
      intro i hi
      have v := l i hi
      rw [eq] at v
      omega
    have step := ejr_seed_dues_step (D:=D) (U:=rest S D P) ht sub (h G g).2 (target G g low)
      mix low cheap
    rw [List.length_cons]
    linarith only [step,wealth]
