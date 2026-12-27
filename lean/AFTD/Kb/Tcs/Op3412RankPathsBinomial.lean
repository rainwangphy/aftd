import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3412_rank_paths_binomial

Topic: combinatorics   Node: 1b6a17f02205

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

For any positive m, in a schedule starting at consecutive ranks in each of the two colours, with equal local clocks at each non-loop event and each vertex participating as many times as the size of the opposite class, the total number of paths of length m vertices is at most the sum of mth binomial coefficients at floor((n+m)/2) and floor((n+m−1)/2).
-/

private def op3412_binom_sum (p : ℕ) (z : ℤ) : ℤ :=
  (Nat.choose ((z + p) / 2).toNat p : ℤ) + (Nat.choose ((z + p - 1) / 2).toNat p : ℤ)

private def op3412_binom_diff (m k : ℕ) (z : ℤ) : ℤ :=
  if k > m then 0 else
  if k = m then 2 else
    op3412_binom_sum (m-k) z + (-1 : ℤ)^(m-k) * op3412_binom_sum (m-k) (-z)

private theorem op3412_binom_step (p : ℕ) (hp : 0 < p) (z : ℤ) :
    (Nat.choose ((z+2)/2).toNat (p+1) : ℤ) - Nat.choose (z/2).toNat (p+1) =
      Nat.choose (z/2).toNat p := by
  by_cases hz : 0 ≤ z
  · rw [show ((z+2)/2).toNat = (z/2).toNat+1 by omega, Nat.choose_succ_succ, Nat.cast_add]
    ring
  · rw [show ((z+2)/2).toNat = 0 by omega, show (z/2).toNat = 0 by omega]
    simp [Nat.choose_eq_zero_of_lt hp]

private theorem op3412_binom_pair (p : ℕ) (hp : 0 < p) (z : ℤ) :
    op3412_binom_sum (p+1) (z+1) - op3412_binom_sum (p+1) (z-1) =
      op3412_binom_sum p z := by
  unfold op3412_binom_sum
  rw [Nat.cast_succ, show z+1+(p+1 : ℤ) = z+p+2 by ring,
    show z+(p : ℤ)+2-1 = z+p-1+2 by ring,
    show z-1+(p+1 : ℤ) = z+p by ring]
  linarith only [op3412_binom_step p hp (z+p), op3412_binom_step p hp (z+p-1)]

private theorem op3412_binom_one (z : ℤ) :
    op3412_binom_sum 1 z - op3412_binom_sum 1 (-z) = z := by
  simp only [op3412_binom_sum, Nat.choose_one_right, Nat.cast_one]
  omega

private theorem op3412_binom_recur (m k : ℕ) (z : ℤ) :
    op3412_binom_diff m (k+1) z = op3412_binom_diff m k (z+1) - op3412_binom_diff m k (z-1) := by
  rcases lt_trichotomy m k with h|rfl|h
  · simp [op3412_binom_diff, show k+1 > m by omega, h]
  · simp [op3412_binom_diff]
  by_cases he : k+1 = m
  · simp only [op3412_binom_diff, if_neg (show ¬ k+1 > m by omega),
      if_pos he, if_neg (show ¬ k > m by omega), if_neg h.ne, show m-k = 1 by omega,
      pow_one, neg_one_mul, ← sub_eq_add_neg]
    rw [op3412_binom_one, op3412_binom_one]
    ring
  · let p := m-(k+1)
    have hp : 0 < p := by dsimp [p]; omega
    simp only [op3412_binom_diff, if_neg (show ¬ k+1 > m by omega),
      if_neg he, if_neg (show ¬ k > m by omega), if_neg h.ne, show m-k = p+1 by omega,
      pow_succ, show -(z+1) = -z-1 by ring, show -(z-1) = -z+1 by ring]
    rw [← op3412_binom_pair p hp z, ← op3412_binom_pair p hp (-z)]
    ring

private theorem op3412_binom_bound (m k : ℕ) (z : ℤ) :
    (if k = m then 4 else 0) ≤ op3412_binom_diff m k z + op3412_binom_diff m k (-z) := by
  rcases lt_trichotomy m k with h|rfl|h
  · simp [op3412_binom_diff, h, h.ne']
  · norm_num [op3412_binom_diff]
  simp only [op3412_binom_diff, if_neg h.ne, if_neg (not_lt_of_ge h.le), neg_neg]
  rcases Nat.even_or_odd (m-k) with he|ho
  · rw [he.neg_pow, one_pow]
    unfold op3412_binom_sum
    positivity
  · rw [ho.neg_pow, one_pow]
    linarith
private def op3412_fin_pos {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) : ℤ :=
  (s.map (fun p => op3412_binom_diff m p.1 (z + p.2.1))).sum

private def op3412_fin_neg {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) : ℤ :=
  (s.map (fun p => op3412_binom_diff m p.1 (z - p.2.1))).sum

private lemma op3412_fin_at_tail {n : ℕ} (m : ℕ) (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (x y : Fin n) (z : ℤ) :
    op3412_fin_pos m z (op3412_tick P (x,y) x) = op3412_fin_pos m (z+1) (P x) ∧
    op3412_fin_neg m z (op3412_tick P (x,y) x) = op3412_fin_neg m (z-1) (P x) := by
  simp only [op3412_tick, if_true, op3412_fin_pos, op3412_fin_neg, List.map_map, Function.comp_def]
  constructor <;> congr 2 <;> funext p <;> congr 1 <;> ring

private lemma op3412_fin_at_head {n : ℕ} (m : ℕ) (P : Fin n → List (ℕ × ℤ × Finset (Fin n)))
    (x y : Fin n) (h : x ≠ y) (z : ℤ) :
    op3412_fin_pos m z (op3412_tick P (x,y) y) =
      op3412_fin_pos m (z-1) (P y) + (op3412_fin_pos m (z+1) (P x) - op3412_fin_pos m (z-1) (P x)) ∧
    op3412_fin_neg m z (op3412_tick P (x,y) y) =
      op3412_fin_neg m (z+1) (P y) + (op3412_fin_neg m (z+1) (P x) - op3412_fin_neg m (z-1) (P x)) := by
  simp only [op3412_tick, if_true, if_neg h.symm, op3412_fin_pos, op3412_fin_neg, List.map_map,
    List.map_append, List.sum_append, Function.comp_def]
  constructor
  · congr 1
    · congr 2; funext p; congr 1; ring
    · generalize P x = s
      induction s with
      | nil => simp
      | cons p s ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [ih, op3412_binom_recur]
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
        rw [ih, op3412_binom_recur]
        rw [show z - p.2.1 + 1 = z+1 - p.2.1 by ring,
            show z - p.2.1 - 1 = z-1 - p.2.1 by ring]
        ring

private lemma op3412_fin_sum_pair {n : ℕ} (f g : Fin n → ℤ) (x y : Fin n) (h : x ≠ y)
    (hxy : f x + f y = g x + g y) (ho : ∀ i, i ≠ x → i ≠ y → f i = g i) :
    ∑ i, f i = ∑ i, g i := by
  have hy : y ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨h.symm, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ x), ← Finset.add_sum_erase _ g (Finset.mem_univ x),
    ← Finset.add_sum_erase _ f hy, ← Finset.add_sum_erase _ g hy, ← add_assoc, ← add_assoc, hxy]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  exact ho i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1

private lemma op3412_fin_invariant {n : ℕ} (m : ℕ) (N : ℤ)
    (a : Fin n → ℕ) (l : List (Fin n × Fin n))
    (hl : ∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    (∀ i z, op3412_fin_pos m z (P i) = op3412_binom_diff m 1 (z + t i)) ∧
      ∑ i, op3412_fin_neg m (N - t i) (P i) = ∑ i, op3412_binom_diff m 1 (N - 2 * a i) := by
  induction l using List.reverseRecOn with
  | nil =>
    simp [op3412_fin_pos, op3412_fin_neg, two_mul, ← sub_sub]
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
    change (∀ i z, op3412_fin_pos m z (op3412_tick P (x,y) i) = op3412_binom_diff m 1 (z + u i)) ∧
      ∑ i, op3412_fin_neg m (N - u i) (op3412_tick P (x,y) i) = _
    have hpos : ∀ i z, op3412_fin_pos m z (P i) = op3412_binom_diff m 1 (z + t i) := hp.1
    constructor
    · intro i z
      by_cases hi : i = x
      · subst i
        rw [(op3412_fin_at_tail m P x y z).1, hpos, hx, Nat.cast_succ]
        congr 1
        ring
      by_cases hj : i = y
      · subst i
        rw [(op3412_fin_at_head m P x y hxy z).1, hpos, hpos, hpos, heq, hy, Nat.cast_succ,
          show z+1+(t y : ℤ) = z+((t y : ℤ)+1) by ring]
        ring
      rw [(ho i hi hj).1, (ho i hi hj).2, hpos]
    · refine Eq.trans ?_ hp.2
      change (∑ i, op3412_fin_neg m (N - u i) (op3412_tick P (x,y) i)) =
        ∑ i, op3412_fin_neg m (N - t i) (P i)
      refine op3412_fin_sum_pair _ _ x y hxy ?_ ?_
      · rw [(op3412_fin_at_tail m P x y _).2, (op3412_fin_at_head m P x y hxy _).2, hx, hy,
          heq, Nat.cast_succ, show N - ((t y : ℤ)+1) + 1 = N - (t y : ℤ) by ring]
        ring
      · intro i hi hj
        rw [(ho i hi hj).1, (ho i hi hj).2]

private lemma op3412_fin_pair_bound {n : ℕ} (m : ℕ) (z : ℤ) (s : List (ℕ × ℤ × Finset (Fin n))) :
    (4 : ℤ) * ((s.filter (fun p => decide (p.1 = m))).length : ℤ) ≤
      op3412_fin_pos m z s + op3412_fin_neg m (-z) s := by
  unfold op3412_fin_pos op3412_fin_neg
  induction s with
  | nil => simp
  | cons p s ih =>
    have hb := op3412_binom_bound m p.1 (z + p.2.1)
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

private theorem op3412_fin_scheduled_path_bound {n : ℕ} (m : ℕ) (N : ℤ)
    (a : Fin n → ℕ) (l : List (Fin n × Fin n))
    (hl : ∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
    (4 : ℤ) * (↑(∑ i, ((P i).filter (fun p => decide (p.1 = m))).length) : ℤ) ≤
      ∑ i, (op3412_binom_diff m 1 (2*(t i : ℤ) - N) + op3412_binom_diff m 1 (N - 2*(a i : ℤ))) := by
  intro P t
  obtain ⟨hp, hn⟩ := op3412_fin_invariant m N a l hl
  have hp' (i) : op3412_fin_pos m ((t i : ℤ) - N) (P i) = op3412_binom_diff m 1 (2*(t i : ℤ) - N) := by
    rw [show 2*(t i : ℤ) - N = ((t i : ℤ) - N) + t i by ring]
    exact hp i _
  have hn' : (∑ i, op3412_fin_neg m (N - t i) (P i)) = ∑ i, op3412_binom_diff m 1 (N - 2 * a i) := hn
  rw [Finset.sum_add_distrib, ← hn', ← Finset.sum_add_distrib, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← hp', ← neg_sub (t i : ℤ) N]
  exact op3412_fin_pair_bound m _ _

private theorem op3412_binom_zero (m n : ℕ) (hm : 1 ≤ m) :
    op3412_binom_diff m 0 n = (((n + m) / 2).choose m : ℤ) + ((n + m - 1) / 2).choose m := by
  have h₁ : ((-(n : ℤ) + m) / 2).toNat < m := by omega
  have h₂ : ((-(n : ℤ) + m - 1) / 2).toNat < m := by omega
  simp only [op3412_binom_diff, Nat.not_lt_zero, if_false, if_neg (show 0 ≠ m by omega),
    Nat.sub_zero, op3412_binom_sum, Nat.choose_eq_zero_of_lt h₁,
    Nat.choose_eq_zero_of_lt h₂, Nat.cast_zero, add_zero, mul_zero]
  rw [show ((n + (m : ℤ)) / 2).toNat = (n+m)/2 by omega,
    show ((n + (m : ℤ) - 1) / 2).toNat = (n+m-1)/2 by omega]

private theorem op3412_fin_terminal {n : ℕ} (m : ℕ) (c : Fin n → Bool) (a h : Fin n → ℕ)
    (hh : ∀ x, h x = a x + (Finset.univ.filter (fun y => c y ≠ c x)).card)
    (hb : ∀ b : Bool, Set.BijOn a (↑(Finset.univ.filter (fun x => c x = b)) : Set (Fin n))
      (↑(Finset.range (Finset.univ.filter (fun x => c x = b)).card) : Set ℕ)) :
    (∑ i, (op3412_binom_diff m 1 (2*(h i : ℤ) - ((n : ℤ)-1)) +
      op3412_binom_diff m 1 (((n : ℤ)-1) - 2*(a i : ℤ)))) ≤ 4*(op3412_binom_diff m 0 n) := by
  let B (b : Bool) := Finset.univ.filter (fun x => c x = b)
  let w (i : Fin n) := op3412_binom_diff m 1 (2*(h i : ℤ) - ((n : ℤ)-1)) +
      op3412_binom_diff m 1 (((n : ℤ)-1) - 2*(a i : ℤ))
  have hc (b : Bool) : Finset.univ.filter (fun x => c x ≠ b) = B (!b) := by
    ext x
    cases b <;> cases hx : c x <;> simp [hx, B]
  have ht (b : Bool) : ((B b).card : ℤ) + (B (!b)).card = n := by
    have ht' := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun x => c x = b)
    change (B b).card + (Finset.univ.filter (fun x => c x ≠ b)).card = _ at ht'
    rw [hc b, Finset.card_univ, Fintype.card_fin] at ht'
    exact_mod_cast ht'
  have side (b : Bool) : ∑ x ∈ B b, w x =
      2*(op3412_binom_diff m 0 n) - 2*op3412_binom_diff m 0 ((n : ℤ) - 2*(B b).card) := by
    let F : ℕ → ℤ := fun i =>
      op3412_binom_diff m 0 (2*(i : ℤ) + (n : ℤ) - 2*(B b).card) - op3412_binom_diff m 0 ((n : ℤ) - 2*i)
    calc
      ∑ x ∈ B b, w x = ∑ i ∈ Finset.range (B b).card, (F (i + 1) - F i) := by
        refine Finset.sum_nbij a (fun _ hx => (hb b).1 hx) (hb b).2.1 (hb b).2.2 ?_
        intro i hi
        have hi' := (Finset.mem_filter.mp hi).2
        have ha : (h i : ℤ) = a i + (n : ℤ) - (B b).card := by
          rw [hh i, hi', hc, Nat.cast_add]
          linarith only [ht b]
        simp only [w, F, op3412_binom_recur m 0, ha, Nat.cast_add, Nat.cast_one]
        ring
      _ = F (B b).card - F 0 := Finset.sum_range_sub F _
      _ = _ := by simp only [F, Nat.cast_zero]; ring
  have total : ∑ i, w i = (∑ i ∈ B false, w i) + ∑ i ∈ B true, w i := by
    have hsum := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun x => c x = false) w
    change (∑ i ∈ B false, w i) +
      (∑ i ∈ Finset.univ.filter (fun x => c x ≠ false), w i) = _ at hsum
    rw [hc false] at hsum
    exact hsum.symm
  change (∑ i, w i) ≤ 4*(op3412_binom_diff m 0 n)
  rw [total, side, side]
  have flip : (n : ℤ) - 2*(B true).card = -((n : ℤ) - 2*(B false).card) := by
    have hflip : ((B false).card : ℤ) + (B true).card = n := ht false
    linarith only [hflip]
  rw [flip]
  have hsign : 0 ≤ op3412_binom_diff m 0 ((n : ℤ) - 2*(B false).card) +
      op3412_binom_diff m 0 (-((n : ℤ) - 2*(B false).card)) := by
    refine le_trans ?_ (op3412_binom_bound m 0 _)
    split <;> norm_num
  linarith only [hsign]

theorem op3412_rank_paths_binomial {n : ℕ} (m : ℕ) (hm : 1 ≤ m) (c : Fin n → Bool)
    (a : Fin n → ℕ) (l : List (Fin n × Fin n))
    (hl : ∀ (p q : List (Fin n × Fin n)) (x y : Fin n), l = p ++ (x,y)::q →
      x ≠ y ∧ a x + (p.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
        a y + (p.filter (fun e => decide (e.1 = y ∨ e.2 = y))).length)
    (hdeg : ∀ x, (l.filter (fun e => decide (e.1 = x ∨ e.2 = x))).length =
      (Finset.univ.filter (fun y => c y ≠ c x)).card)
    (hb : ∀ b : Bool, Set.BijOn a (↑(Finset.univ.filter (fun x => c x = b)) : Set (Fin n))
      (↑(Finset.range (Finset.univ.filter (fun x => c x = b)).card) : Set ℕ)) :
    let P := l.foldl op3412_tick (fun i => [(1, (a i : ℤ), {i})])
    (∑ i, ((P i).filter (fun p => decide (p.1 = m))).length) ≤
      ((n+m)/2).choose m + ((n+m-1)/2).choose m := by
  intro P
  let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
  have hu := (op3412_fin_scheduled_path_bound m ((n : ℤ)-1) a l hl).trans
    (op3412_fin_terminal m c a t (fun i => congrArg (a i + ·) (hdeg i)) hb)
  rw [op3412_binom_zero m n hm] at hu
  exact_mod_cast (le_of_mul_le_mul_left hu (by norm_num : (0 : ℤ) < 4))
