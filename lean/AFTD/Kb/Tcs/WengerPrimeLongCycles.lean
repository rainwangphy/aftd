import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.MomentCurveTranslateTree
import AFTD.Kb.Tcs.WengerTranslateAssembly
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence

/-!
# wenger_prime_long_cycles

Topic: graphs   Node: 7e3b8b45f583

Provenance: original. Related work: OP-4398, arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Uniform long-cycle range over prime fields in every dimension from 2 through p−2.

For every arbitrary field type F in any universe, with its Field and Fintype structures, and every explicit natural number p, assume an instance CharP F p, an explicit hypothesis hp that p is prime and a separate hypothesis hf that Fintype.card F equals p. For any two explicit natural numbers n and k, assume four separate hypotheses that 2 ≤ n, that n+2 ≤ p, that p² < k, and that k ≤ p^(n+1), respectively. Then there exist a vertex x in the sum of two copies of the functions from Fin (n+1) to F and a walk w in wengerGraph n F from x to x such that w.IsCycle holds and w.length equals 2*k.
-/

open WGEmbed WGMap WGCyc

theorem wenger_prime_long_cycles (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p)
    (n k : ℕ) (hn2 : 2 ≤ n) (hnp : n+2 ≤ p)
    (hk : p^2 < k) (hkp : k ≤ p^(n+1)) :
    ∃ (x : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk x x),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  have hn : 1 ≤ n := by omega
  have hp3 : 3 ≤ p := by omega
  obtain ⟨B,bc,bcov⟩ := moment_curve_translate_tree (F:=F) n (by rw [ringChar.eq F p]; omega)
  rw [hf] at bc
  have conn : ∀ P : Row n F → Prop, (∀ b ∈ B, ∀ x ∈ pack b, ∀ y ∈ pack b, P x → P y) →
      ∀ x y, P x → P y := by
    intro P h
    exact bcov P fun b hb s t => h b hb _ (mem b s) _ (mem b t)
  obtain ⟨w,hw⟩ := wenger_translate_assembly p hp hf n k hn hp3 hk hkp B bc conn
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F:=F) p n hnp
  obtain ⟨j,hj,hj'⟩ := wenger_row_embedding P hP
  refine ⟨j (w 0),simple_graph_cycle_of_injective_sequence _ (j ∘ w) (2*k) ?_ ?_ ?_ ?_⟩
  · have := Nat.le_mul_of_pos_left p (show 0 < p by omega)
    rw [sq] at hk
    omega
  · intro i hi
    rcases (hw.2.2 i hi).2 with ha | ha
    · exact hj' _ _ ha
    · exact (hj' _ _ ha).symm
  · exact congrArg j hw.1
  · intro i hi z hz h
    exact hw.2.1 hi hz (hj h)
