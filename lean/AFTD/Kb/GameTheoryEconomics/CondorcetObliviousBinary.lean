import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousBinaryEnvelope
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousTangent
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousSubmass

/-!
# condorcet_oblivious_binary

Topic: social_choice   Node: d6037782fbbe

Provenance: original. Related work: IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let t be positive real with 4t³=1, n natural, and weight each of the two Boolean states by a strictly positive real number. Let F k x for k in Fin 4 and state x be nondecreasing real sequences on the natural numbers, zero at 0 and one at n. At each index i all four have the same weighted sum u i over states. For every i and every pair of states x,y, either all four F k x i≤F k y i or all four reverse inequalities hold. Then there exist nondecreasing real sequences H x, zero at 0 and one at n, with weighted sum u i at each i. For all i,x, H x i is at most the product over k of F k x i plus 3t/4, and lies between two of the four F k x i, inclusively. The direction between the two states may change with i.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_binary
    (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1) (n : ℕ)
    (p : Bool → ℝ) (hp : ∀ x, 0 < p x)
    (F : Fin 4 → Bool → ℕ → ℝ) (mf : ∀ k x, Monotone (F k x))
    (f0 : ∀ k x, F k x 0 = 0) (fn : ∀ k x, F k x n = 1)
    (u : ℕ → ℝ) (cal : ∀ i k, ∑ x, p x * F k x i = u i)
    (ord : ∀ i x y, (∀ k, F k x i ≤ F k y i) ∨ (∀ k, F k y i ≤ F k x i)) :
    ∃ H : Bool → ℕ → ℝ,
      (∀ x, Monotone (H x) ∧ H x 0 = 0 ∧ H x n = 1) ∧
      (∀ i, ∑ x, p x * H x i = u i) ∧
      (∀ i x, H x i ≤ (∏ k, F k x i) + 3*t/4) ∧
      (∀ i x, (∃ k, F k x i ≤ H x i) ∧ (∃ k, H x i ≤ F k x i)) := by
  classical
  let V (k : Fin 4) (x : Bool) (i : ℕ) := p x * F k x i
  let C (x : Bool) (i : ℕ) := p x * ((∏ k, F k x i) + 3*t/4)
  have pos (k x i) : 0 ≤ F k x i := by
    rw [← f0 k x]
    exact mf k x (Nat.zero_le i)
  have mv (k x) : Monotone (V k x) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (mf k x h) (hp x).le
  have mc (x) : Monotone (C x) := by
    intro i j hij
    exact mul_le_mul_of_nonneg_left
      (add_le_add (prod_le_prod (fun k _ => pos k x i) (fun k _ => mf k x hij)) le_rfl)
      (hp x).le
  have one (x i) : ∃ k, V k x i ≤ C x i := by
    obtain ⟨k,_,h⟩ := exists_min_image univ (fun k => F k x i) univ_nonempty
    have lb : F k x i ^ 4 ≤ ∏ j, F j x i := by
      calc
        _ = ∏ _j : Fin 4, F k x i := by simp
        _ ≤ _ := prod_le_prod (fun _ _ => pos k x i) h
    exact ⟨k,mul_le_mul_of_nonneg_left
      ((condorcet_oblivious_tangent t _ ht hc (pos k x i)).trans
        (add_le_add lb le_rfl)) (hp x).le⟩
  have h (i k) : V k true i + V k false i = u i := by
    simpa only [V,Fintype.sum_bool, add_comm] using cal i k
  have c (i) : u i ≤ C true i + C false i := by
    obtain ⟨k,hk⟩ := condorcet_oblivious_submass t ht hc p (fun x => (hp x).le)
      (fun k x => F k x i) (fun k x => pos k x i) (ord i)
    rw [cal i k] at hk
    simpa only [C,Fintype.sum_bool,add_comm] using hk
  obtain ⟨X,Y,mx,my,e,b,r⟩ := condorcet_oblivious_binary_envelope
    (fun k => V k true) (fun k => V k false) u (C true) (C false)
    (fun k => mv k true) (fun k => mv k false) (mc true) (mc false) h c
    (one true) (one false)
  let T (x : Bool) := if x then X else Y
  let H (x i) := T x i / p x
  have th (x i) : p x * H x i = T x i := mul_div_cancel₀ _ (hp x).ne'
  have bracket (i) (x : Bool) : (∃ k, F k x i ≤ H x i) ∧ (∃ k, H x i ≤ F k x i) := by
    obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := r i
    have aux : (∃ k, V k x i ≤ T x i) ∧ (∃ k, T x i ≤ V k x i) := by
      cases x
      · change (∃ k, V k false i ≤ Y i) ∧ (∃ k, Y i ≤ V k false i)
        exact ⟨⟨l,by linarith only [h i l, e i, hl]⟩,⟨k,by linarith only [h i k, e i, hk]⟩⟩
      · exact ⟨⟨k,hk⟩,⟨l,hl⟩⟩
    obtain ⟨⟨j,hj⟩,⟨m,hm⟩⟩ := aux
    rw [← th x i] at hj hm
    exact ⟨⟨j,(mul_le_mul_iff_right₀ (hp x)).mp hj⟩,⟨m,(mul_le_mul_iff_right₀ (hp x)).mp hm⟩⟩
  refine ⟨H,?_,?_,?_,bracket⟩
  · intro x
    have mt : Monotone (T x) := by cases x; exact my; exact mx
    refine ⟨fun i j ij => div_le_div_of_nonneg_right (mt ij) (hp x).le,?_,?_⟩
    · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := bracket 0 x
      rw [f0] at hj hk
      exact le_antisymm hk hj
    · obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := bracket n x
      rw [fn] at hj hk
      exact le_antisymm hk hj
  · intro i
    simp only [Fintype.sum_bool, th]
    simpa [T,add_comm] using e i
  · intro i x
    apply (mul_le_mul_iff_right₀ (hp x)).mp
    rw [th]
    cases x
    · exact (b i).2
    · exact (b i).1
