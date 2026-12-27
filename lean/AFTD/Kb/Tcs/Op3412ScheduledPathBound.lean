import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412DiffBound
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3412Diff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3412_scheduled_path_bound

Topic: combinatorics   Node: 77407d92e569

Provenance: helper lemma. Auxiliary result for OP-3412, arXiv:2612.14000, Question 9.2(b).

Start each vertex i with a path of length one and charge a(i). Its local time starts at a(i) and advances once per incident directed event. For any sequence of non-loop events whose endpoints always meet at equal local times, the number of length m paths after processing the events, multiplied by 2^(m+1) m!, is at most the sum over i of the first centered differences of z^m evaluated at 2t(i)−N and N−2a(i), where t is the final time and N any integer.
-/

private def op3412_pos {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) : ℤ :=
  (s.map (fun p => op3412_diff m p.1 (z + p.2.1))).sum

private def op3412_neg {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) : ℤ :=
  (s.map (fun p => op3412_diff m p.1 (z - p.2.1))).sum

private lemma op3412_at_tail {n : ℕ} (m : ℕ) (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (x y : Fin n) (z : ℤ) :
    op3412_pos m z (op3412_tick P (x,y) x) = op3412_pos m (z+1) (P x) ∧
    op3412_neg m z (op3412_tick P (x,y) x) = op3412_neg m (z-1) (P x) := by
  simp only [op3412_tick, if_true, op3412_pos, op3412_neg, List.map_map, Function.comp_def]
  constructor <;> congr 2 <;> funext p <;> congr 1 <;> ring

private lemma op3412_at_head {n : ℕ} (m : ℕ) (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (x y : Fin n) (h : x ≠ y) (z : ℤ) :
    op3412_pos m z (op3412_tick P (x,y) y) =
      op3412_pos m (z-1) (P y) + (op3412_pos m (z+1) (P x) - op3412_pos m (z-1) (P x)) ∧
    op3412_neg m z (op3412_tick P (x,y) y) =
      op3412_neg m (z+1) (P y) + (op3412_neg m (z+1) (P x) - op3412_neg m (z-1) (P x)) := by
  simp only [op3412_tick, if_true, if_neg h.symm, op3412_pos, op3412_neg, List.map_map,
    List.map_append, List.sum_append, Function.comp_def]
  constructor
  · congr 1
    · congr 2; funext p; congr 1; ring
    · generalize P x = s
      induction s with
      | nil => simp
      | cons p s ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, op3412_diff]
        rw [show z + p.2.1 + 1 = z+1 + p.2.1 by ring,
            show z + p.2.1 - 1 = z-1 + p.2.1 by ring]
        ring
  · congr 1
    · congr 2; funext p; congr 1; ring
    · generalize P x = s
      induction s with
      | nil => simp
      | cons p s ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, op3412_diff]
        rw [show z - p.2.1 + 1 = z+1 - p.2.1 by ring,
            show z - p.2.1 - 1 = z-1 - p.2.1 by ring]
        ring

private lemma op3412_sum_pair {n : ℕ} (f g : Fin n → ℤ) (x y : Fin n) (h : x ≠ y)
    (hxy : f x + f y = g x + g y) (ho : ∀ i, i ≠ x → i ≠ y → f i = g i) :
    ∑ i, f i = ∑ i, g i := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ x), ← Finset.add_sum_erase _ g (Finset.mem_univ x),
    ← Finset.add_sum_erase _ f hy, ← Finset.add_sum_erase _ g hy, ← add_assoc, ← add_assoc, hxy]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ho i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1

private lemma op3412_invariant {n : ℕ} (m : ℕ) (N : ℤ)
    (a : Fin n → ℕ) (l : List (Fin n × Fin n))
    (hl : ∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    (∀ i z, op3412_pos m z (P i) = op3412_diff m 1 (z + t i)) ∧
      ∑ i, op3412_neg m (N - t i) (P i) = ∑ i, op3412_diff m 1 (N - 2 * a i) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [op3412_pos, op3412_neg, two_mul, ← sub_sub]
  | append_singleton p e ih =>
    obtain ⟨x,y⟩ := e
    let P := p.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    let t := fun i => a i + (p.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    let u := fun i => a i + ((p ++ [(x,y)]).filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    have hp := ih (fun s q i j h => hl s (q ++ [(x,y)]) i j (by rw [h]; simp))
    obtain ⟨hxy, heq⟩ : x ≠ y ∧ t x = t y := hl p [] x y rfl
    have hx : u x = t x + 1 := by simp [u,t, Nat.add_assoc]
    have hy : u y = t y + 1 := by simp [u,t, Nat.add_assoc]
    have ho (i) (hi : i ≠ x) (hj : i ≠ y) : u i = t i ∧ op3412_tick P (x,y) i = P i := by
      simp [u,t,hi.symm,hj.symm,op3412_tick,hi,hj]
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (∀ i z, op3412_pos m z (op3412_tick P (x,y) i) = op3412_diff m 1 (z + u i)) ∧
      ∑ i, op3412_neg m (N - u i) (op3412_tick P (x,y) i) = _
    have hpos : ∀ i z, op3412_pos m z (P i) = op3412_diff m 1 (z + t i) := hp.1
    constructor
    · intro i z
      by_cases hi : i = x
      · subst i
        rw [(op3412_at_tail m P x y z).1, hpos, hx, Nat.cast_succ]
        congr 1
        ring
      by_cases hj : i = y
      · subst i
        rw [(op3412_at_head m P x y hxy z).1, hpos, hpos, hpos, heq, hy, Nat.cast_succ,
          show z+1+(t y : ℤ) = z+((t y : ℤ)+1) by ring]
        ring
      rw [(ho i hi hj).1, (ho i hi hj).2, hpos]
    · refine Eq.trans ?_ hp.2
      change (∑ i, op3412_neg m (N - u i) (op3412_tick P (x,y) i)) =
        ∑ i, op3412_neg m (N - t i) (P i)
      refine op3412_sum_pair _ _ x y hxy ?_ ?_
      · rw [(op3412_at_tail m P x y _).2, (op3412_at_head m P x y hxy _).2, hx, hy,
          heq, Nat.cast_succ, show N - ((t y : ℤ)+1) + 1 = N - (t y : ℤ) by ring]
        ring
      · intro i hi hj
        rw [(ho i hi hj).1, (ho i hi hj).2]

private lemma op3412_pair_bound {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) :
    2^(m+1) * (m.factorial : ℤ) * ((s.filter (fun p => decide (p.1 = m))).length : ℤ) ≤
      op3412_pos m z s + op3412_neg m (-z) s := by
  unfold op3412_pos op3412_neg
  induction s with
  | nil => simp
  | cons p s ih =>
    have hb := op3412_diff_bound m p.1 (z + p.2.1)
    rw [show -(z + p.2.1) = -z - p.2.1 by ring] at hb
    by_cases he : p.1 = m
    · simp only [if_pos he] at hb
      simp only [List.filter_cons, decide_eq_true he, if_true, List.length_cons, Nat.cast_succ,
        mul_add, mul_one, List.map_cons, List.sum_cons]
      linarith only [hb, ih]
    · simp only [if_neg he] at hb
      simp only [List.filter_cons, decide_eq_false he, Bool.false_eq_true, if_false,
        List.map_cons, List.sum_cons]
      linarith only [hb, ih]

theorem op3412_scheduled_path_bound {n : ℕ} (m : ℕ) (N : ℤ)
    (a : Fin n → ℕ) (l : List (Fin n × Fin n))
    (hl : ∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    2^(m+1) * (m.factorial : ℤ) * (↑(∑ i, ((P i).filter (fun p => decide (p.1 = m))).length) : ℤ) ≤
      ∑ i, (op3412_diff m 1 (2*(t i : ℤ) - N) + op3412_diff m 1 (N - 2*(a i : ℤ))) := by
  intro P t
  obtain ⟨hp, hn⟩ := op3412_invariant m N a l hl
  have hp' (i) : op3412_pos m ((t i : ℤ) - N) (P i) = op3412_diff m 1 (2*(t i : ℤ) - N) := by
    rw [show 2*(t i : ℤ) - N = ((t i : ℤ) - N) + t i by ring]
    exact hp i _
  have hn' : (∑ i, op3412_neg m (N - t i) (P i)) = ∑ i, op3412_diff m 1 (N - 2 * a i) := hn
  rw [Finset.sum_add_distrib, ← hn', ← Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hp', ← neg_sub (t i : ℤ) N]
  exact op3412_pair_bound m _ _
