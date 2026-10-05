import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
set_option maxSynthPendingDepth 3

open Finset

-- KB declarations start

/-- Poisson-binomial upper tail: `team_tail [q₁, …, qₙ] t` is the probability that at least `t`
of `n` independent events with success probabilities `q₁, …, qₙ` occur (first-step recursion;
`team_tail_eq_sum` below identifies it with the explicit sum over outcome vectors). -/
noncomputable def team_tail : List ℝ → ℕ → ℝ := fun
  | [], t => if t = 0 then 1 else 0
  | p :: ps, t => p * team_tail ps (t - 1) + (1 - p) * team_tail ps t

/-- A line-up of team 1 against the fixed line-up of team 2 is a perfect matching, i.e. a
permutation `π` of the `n` positions (player `i` of team 1 meets player `π i` of team 2). Its
weight is the expected number of wins `Σ_i p(i, π i)` (arXiv:2605.21234, Section 6). -/
noncomputable def team_weight {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  ∑ i, P i (π i)

/-- Winning probability of a line-up in the Team Order problem of arXiv:2605.21234: team 1 wins
if it wins at least `⌊n/2⌋ + 1` of the `n` independent matches. -/
noncomputable def team_winProb {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : ℝ :=
  team_tail (List.ofFn (fun i => P i (π i))) (n / 2 + 1)

/-- `π` is a maximum-weight perfect matching. -/
def team_isMaxWeight {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), team_weight P σ ≤ team_weight P π

/-- `π` is an optimal line-up (maximises the winning probability). -/
def team_isOptimal {n : ℕ} (P : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), team_winProb P σ ≤ team_winProb P π

/-- Theorem 4 (2) of arXiv:2605.21234, with the `o(1)` term made explicit as a function `ε`:
for all large `n`, every instance, every maximum-weight matching `M*` with
`w(M*) ∈ [n/2 - √n log n, n/2 + √n log n]` and every optimal line-up `O`,
`Pr[O wins] ≤ Pr[M* wins] + (4 + ε n)/(n+1) · Σ_{e ∈ M*} (p_e - 1/2)²`. -/
def team_thm4_part2 (ε : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) →
    ∀ Mstar O : Equiv.Perm (Fin n), team_isMaxWeight P Mstar → team_isOptimal P O →
      (n : ℝ) / 2 - Real.sqrt n * Real.log n ≤ team_weight P Mstar →
      team_weight P Mstar ≤ (n : ℝ) / 2 + Real.sqrt n * Real.log n →
      team_winProb P O ≤ team_winProb P Mstar
        + (4 + ε n) / ((n : ℝ) + 1) * ∑ i, (P i (Mstar i) - 1 / 2) ^ 2

/-! ### The tail recursion is the Poisson-binomial tail -/

/-- Number of successes in an outcome vector. -/
def team_wins {n : ℕ} (ω : Fin n → Bool) : ℕ := ∑ i, if ω i = true then 1 else 0

lemma team_wins_cons {n : ℕ} (b : Bool) (ω : Fin n → Bool) :
    team_wins (Fin.cons b ω : Fin (n + 1) → Bool) = (if b = true then 1 else 0) + team_wins ω := by
  unfold team_wins
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Splitting a sum over outcome vectors of length `n+1` by the first outcome. -/
lemma team_sum_split {n : ℕ} (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ ω, F ω = ∑ ω : Fin n → Bool, (F (Fin.cons true ω) + F (Fin.cons false ω)) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  rfl

/-- `team_tail` equals the explicit sum over outcome vectors
`Σ_ω [t ≤ #wins(ω)] Π_i (q_i if ω_i else 1 - q_i)`. -/
theorem team_tail_eq_sum (n : ℕ) (q : Fin n → ℝ) (t : ℕ) :
    team_tail (List.ofFn q) t = ∑ ω : Fin n → Bool,
      (if t ≤ team_wins ω then (1 : ℝ) else 0) * ∏ i, (if ω i = true then q i else 1 - q i) := by
  induction n generalizing t with
  | zero =>
    simp [team_tail, team_wins]
  | succ n ih =>
    rw [List.ofFn_succ]
    simp only [team_tail]
    rw [ih, ih, team_sum_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro ω _
    simp only [team_wins_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true,
      Bool.false_eq_true, if_false, zero_add]
    have : (t - 1 ≤ team_wins ω) ↔ (t ≤ 1 + team_wins ω) := by omega
    by_cases h : t ≤ 1 + team_wins ω
    · rw [if_pos (this.2 h), if_pos h]; ring
    · rw [if_neg (fun h' => h (this.1 h')), if_neg h]; ring

/-! ### Basic facts about the tail -/

lemma team_tail_zero (L : List ℝ) : team_tail L 0 = 1 := by
  induction L with
  | nil => simp [team_tail]
  | cons p ps ih => simp [team_tail, ih]

lemma team_tail_gt (L : List ℝ) (t : ℕ) (ht : L.length < t) : team_tail L t = 0 := by
  induction L generalizing t with
  | nil => simp [team_tail]; omega
  | cons p ps ih =>
    simp only [List.length_cons] at ht
    simp only [team_tail]
    rw [ih (t - 1) (by omega), ih t (by omega)]
    ring

/-- Symmetry of the fair binomial: `S_k(t) + S_k(k+1-t) = 1`. -/
lemma team_half_symm (k : ℕ) : ∀ t, t ≤ k + 1 →
    team_tail (List.replicate k (1 / 2 : ℝ)) t
      + team_tail (List.replicate k (1 / 2 : ℝ)) (k + 1 - t) = 1 := by
  induction k with
  | zero =>
    intro t ht
    interval_cases t <;> simp [team_tail]
  | succ k ih =>
    intro t ht
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      rw [team_tail_zero, team_tail_gt _ _ (by simp)]
      ring
    · rcases Nat.lt_or_ge t (k + 2) with hlt | hge
      · -- 1 ≤ t ≤ k + 1
        rw [List.replicate_succ]
        simp only [team_tail]
        have e1 := ih (t - 1) (by omega)
        have e2 := ih t (by omega)
        have h3 : k + 1 + 1 - t - 1 = k + 1 - t := by omega
        have h4 : k + 1 - (t - 1) = k + 1 + 1 - t := by omega
        rw [h3]
        rw [h4] at e1
        linarith
      · have : t = k + 2 := by omega
        subst this
        rw [team_tail_gt _ _ (by simp), show k + 1 + 1 - (k + 2) = 0 by omega, team_tail_zero]
        ring

/-- An odd number `2m+3` of fair coins: at least `m+2` heads with probability `1/2`. -/
lemma team_half_odd (m : ℕ) :
    team_tail (List.replicate (2 * m + 3) (1 / 2 : ℝ)) (m + 2) = 1 / 2 := by
  have h := team_half_symm (2 * m + 3) (m + 2) (by omega)
  rw [show 2 * m + 3 + 1 - (m + 2) = m + 2 by omega] at h
  linarith

/-- The list `0, 1, 0, 1, …, 1, 0` (`m` ones, `m+1` zeros). -/
def team_T : ℕ → List ℝ := fun
  | 0 => [0]
  | m + 1 => 0 :: 1 :: team_T m

lemma team_T_length (m : ℕ) : (team_T m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [team_T, ih]; ring

lemma team_T_get (m : ℕ) (k : ℕ) (hk : k < (team_T m).length) :
    (team_T m)[k] = if k % 2 = 0 then 0 else 1 := by
  induction m generalizing k with
  | zero =>
    simp [team_T] at hk
    subst hk; simp [team_T]
  | succ m ih =>
    match k, hk with
    | 0, _ => simp [team_T]
    | 1, _ => simp [team_T]
    | k + 2, hk =>
      simp only [team_T, List.getElem_cons_succ]
      rw [ih k (by simp [team_T] at hk; omega)]
      simp

lemma team_T_tail (m t : ℕ) : team_tail (team_T m) (t + m) = if t = 0 then 1 else 0 := by
  induction m generalizing t with
  | zero => simp [team_T, team_tail]
  | succ m ih =>
    simp only [team_T, team_tail]
    rw [show t + (m + 1) - 1 = t + m by omega, ih]
    ring

/-- With `m` sure wins, `m+1` sure losses and two matches won with probability `3/4`,
winning at least `m+2` matches has probability `9/16`. -/
lemma team_O_tail (m : ℕ) :
    team_tail ((3 / 4 : ℝ) :: (3 / 4 : ℝ) :: team_T m) (m + 2) = 9 / 16 := by
  simp only [team_tail]
  rw [show m + 2 - 1 - 1 = 0 + m by omega, show m + 2 - 1 = 1 + m by omega,
    show m + 2 = 2 + m by omega]
  rw [team_T_tail, team_T_tail, team_T_tail]
  norm_num

/-! ### The counterexample family (`n = 2m + 3`) -/

/-- Edge probabilities on the cycle `i → i+1 (mod n)`: `3/4, 3/4, 0, 1, 0, 1, …, 1, 0`. -/
noncomputable def team_w {m : ℕ} (i : Fin (2 * m + 3)) : ℝ :=
  if i.val ≤ 1 then 3 / 4 else if i.val % 2 = 0 then 0 else 1

/-- The cycle successor relation on positions. -/
def team_next {m : ℕ} (i j : Fin (2 * m + 3)) : Prop :=
  j.val = i.val + 1 ∨ (i.val = 2 * m + 2 ∧ j.val = 0)

instance team_next_decidable {m : ℕ} (i j : Fin (2 * m + 3)) : Decidable (team_next i j) := by
  unfold team_next; infer_instance

/-- The instance: `p(i,i) = 1/2`, `p(i, i+1 mod n) = team_w i`, all other entries `0`. -/
noncomputable def team_P (m : ℕ) (i j : Fin (2 * m + 3)) : ℝ :=
  if j = i then 1 / 2 else if team_next i j then team_w i else 0

/-- Column potentials of a dual certificate for the maximum-weight matching. -/
noncomputable def team_v {m : ℕ} (j : Fin (2 * m + 3)) : ℝ :=
  if j.val = 0 then 0 else if j.val = 1 then 1 / 4 else if j.val % 2 = 0 then 1 / 2 else 0

lemma team_P_bounds (m : ℕ) (i j : Fin (2 * m + 3)) : 0 ≤ team_P m i j ∧ team_P m i j ≤ 1 := by
  unfold team_P team_w
  split_ifs <;> norm_num

lemma team_v_bounds {m : ℕ} (j : Fin (2 * m + 3)) : 0 ≤ team_v j ∧ team_v j ≤ 1 / 2 := by
  unfold team_v
  split_ifs <;> norm_num

/-- Dual feasibility: `p(i,j) ≤ (1/2 - v_i) + v_j`. -/
lemma team_dual (m : ℕ) (i j : Fin (2 * m + 3)) :
    team_P m i j ≤ (1 / 2 - team_v i) + team_v j := by
  have hi := i.isLt
  have hj := j.isLt
  unfold team_P
  by_cases hji : j = i
  · subst hji; simp
  · rw [if_neg hji]
    by_cases hn : team_next i j
    · rw [if_pos hn]
      unfold team_next at hn
      unfold team_w team_v
      rcases hn with h | ⟨h1, h2⟩
      · split_ifs <;> (try norm_num) <;> omega
      · split_ifs <;> (try norm_num) <;> omega
    · rw [if_neg hn]
      have := team_v_bounds i
      have := team_v_bounds j
      linarith

/-- Every perfect matching has weight at most `n/2`. -/
lemma team_weight_le (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 3))) :
    team_weight (team_P m) σ ≤ ((2 * m + 3 : ℕ) : ℝ) / 2 := by
  unfold team_weight
  calc ∑ i, team_P m i (σ i) ≤ ∑ i, ((1 / 2 - team_v i) + team_v (σ i)) :=
        Finset.sum_le_sum (fun i _ => team_dual m i (σ i))
    _ = ∑ i : Fin (2 * m + 3), (1 / 2 : ℝ) - ∑ i, team_v i + ∑ i, team_v (σ i) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ((2 * m + 3 : ℕ) : ℝ) / 2 := by
        rw [Equiv.sum_comp σ team_v]
        simp
        ring

/-- The identity line-up has weight `n/2`. -/
lemma team_weight_id (m : ℕ) :
    team_weight (team_P m) (1 : Equiv.Perm (Fin (2 * m + 3))) = ((2 * m + 3 : ℕ) : ℝ) / 2 := by
  unfold team_weight team_P
  simp
  ring

/-- The identity line-up (all edges `1/2`) is a maximum-weight matching. -/
lemma team_id_maxWeight (m : ℕ) : team_isMaxWeight (team_P m) 1 := by
  intro σ
  rw [team_weight_id]
  exact team_weight_le m σ

/-- The identity line-up wins with probability exactly `1/2`. -/
lemma team_id_winProb (m : ℕ) : team_winProb (team_P m) 1 = 1 / 2 := by
  unfold team_winProb
  have hP : (fun i : Fin (2 * m + 3) => team_P m i ((1 : Equiv.Perm (Fin (2 * m + 3))) i))
      = fun _ => (1 / 2 : ℝ) := by
    funext i; simp [team_P]
  rw [hP, List.ofFn_const, show (2 * m + 3) / 2 + 1 = m + 2 by omega]
  exact team_half_odd m

/-- The rotation `i ↦ i + 1 (mod n)` in coordinates. -/
lemma team_rot_val (m : ℕ) (i : Fin (2 * m + 3)) :
    (finRotate (2 * m + 3) i).val = if i.val = 2 * m + 2 then 0 else i.val + 1 := by
  have hc := coe_finRotate (n := 2 * m + 2) i
  by_cases hl : i = Fin.last (2 * m + 2)
  · rw [if_pos hl] at hc
    rw [hc]
    subst hl
    simp
  · rw [if_neg hl] at hc
    rw [hc]
    have : i.val ≠ 2 * m + 2 := fun h => hl (Fin.ext (by simp [h]))
    simp [this]

/-- The rotation `i ↦ i + 1 (mod n)` follows the cycle edges. -/
lemma team_rot_next (m : ℕ) (i : Fin (2 * m + 3)) :
    team_next i (finRotate (2 * m + 3) i) ∧ finRotate (2 * m + 3) i ≠ i := by
  have hc := team_rot_val m i
  have hi := i.isLt
  constructor
  · unfold team_next
    split_ifs at hc with h
    · right; exact ⟨h, hc⟩
    · left; exact hc
  · intro h
    have h' := congrArg Fin.val h
    split_ifs at hc <;> omega

/-- The rotation line-up has edge probabilities `team_w`. -/
lemma team_rot_list (m : ℕ) :
    List.ofFn (fun i : Fin (2 * m + 3) => team_P m i (finRotate (2 * m + 3) i))
      = (3 / 4 : ℝ) :: (3 / 4 : ℝ) :: team_T m := by
  have hP : (fun i : Fin (2 * m + 3) => team_P m i (finRotate (2 * m + 3) i))
      = fun i => team_w i := by
    funext i
    obtain ⟨hn, hne⟩ := team_rot_next m i
    simp only [team_P, if_neg hne, if_pos hn]
  rw [hP]
  apply List.ext_getElem
  · simp [team_T_length]
  · intro k h1 h2
    rw [List.getElem_ofFn]
    unfold team_w
    match k, h1, h2 with
    | 0, _, _ => simp
    | 1, _, _ => simp
    | k + 2, h1, h2 =>
      simp only [List.getElem_cons_succ]
      rw [team_T_get m k (by simp [team_T_length] at h2 ⊢; omega)]
      simp only [show ¬ (k + 2 ≤ 1) by omega, if_false]
      simp

/-- The rotation line-up wins with probability `9/16`. -/
lemma team_rot_winProb (m : ℕ) :
    team_winProb (team_P m) (finRotate (2 * m + 3)) = 9 / 16 := by
  unfold team_winProb
  rw [team_rot_list, show (2 * m + 3) / 2 + 1 = m + 2 by omega]
  exact team_O_tail m

/-- Theorem 4 (2) of arXiv:2605.21234 is false, whatever function is used for its `o(1)` term:
for every `m`, on the `(2m+3)`-player instance the identity line-up is a maximum-weight matching
with all edge probabilities `1/2` (so `w(M*) = n/2` and the error term vanishes) and wins with
probability `1/2`, while the optimal line-up wins with probability at least `9/16`. -/
theorem team_thm4_part2_false (ε : ℕ → ℝ) (N : ℕ) : ¬ team_thm4_part2 ε N := by
  intro h
  obtain ⟨O, -, hO⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin (2 * N + 3))))
    (team_winProb (team_P N)) ⟨1, Finset.mem_univ _⟩
  have hOpt : team_isOptimal (team_P N) O := fun σ => hO σ (Finset.mem_univ _)
  have hn : (((2 * N + 3 : ℕ) : ℝ)) / 2 = team_weight (team_P N) 1 := (team_weight_id N).symm
  have hsl : 0 ≤ Real.sqrt ((2 * N + 3 : ℕ) : ℝ) * Real.log ((2 * N + 3 : ℕ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_cast; omega))
  have key := h (2 * N + 3) (by omega) (team_P N) (team_P_bounds N) 1 O
    (team_id_maxWeight N) hOpt (by linarith) (by linarith)
  have hsq : ∑ i : Fin (2 * N + 3), (team_P N i ((1 : Equiv.Perm (Fin (2 * N + 3))) i) - 1 / 2) ^ 2
      = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [team_P]
  rw [hsq, mul_zero, add_zero, team_id_winProb] at key
  have hrot := hOpt (finRotate (2 * N + 3))
  rw [team_rot_winProb] at hrot
  linarith

/-- Quantitative form: on the instance of size `2m+3`, the optimal line-up beats the
all-`1/2` maximum-weight matching by at least `1/16`, while the error term of Theorem 4 (2) of
arXiv:2605.21234 is `0`. -/
theorem team_gap (m : ℕ) (O : Equiv.Perm (Fin (2 * m + 3))) (hO : team_isOptimal (team_P m) O) :
    team_isMaxWeight (team_P m) 1 ∧
      team_weight (team_P m) 1 = ((2 * m + 3 : ℕ) : ℝ) / 2 ∧
      ∑ i : Fin (2 * m + 3), (team_P m i ((1 : Equiv.Perm (Fin (2 * m + 3))) i) - 1 / 2) ^ 2 = 0 ∧
      team_winProb (team_P m) 1 + 1 / 16 ≤ team_winProb (team_P m) O := by
  refine ⟨team_id_maxWeight m, team_weight_id m, ?_, ?_⟩
  · apply Finset.sum_eq_zero
    intro i _
    simp [team_P]
  · have := hO (finRotate (2 * m + 3))
    rw [team_rot_winProb] at this
    rw [team_id_winProb]
    linarith

/-! ### A strengthened counterexample: the all-`1/2` identity is the *unique* maximum-weight
matching (strict dual slack on every off-diagonal entry) -/

/-- Slack parameter `τ_m = 1/(100(m+1))`. -/
noncomputable def team_tau (m : ℕ) : ℝ := 1 / (100 * ((m : ℝ) + 1))

lemma team_tau_pos (m : ℕ) : 0 < team_tau m := by
  unfold team_tau; positivity

lemma team_tau_le (m : ℕ) : team_tau m ≤ 1 / 100 := by
  unfold team_tau
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

lemma team_tau_mul_le (m : ℕ) : 2 * team_tau m * m ≤ 1 / 50 := by
  unfold team_tau
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  rw [show 2 * (1 / (100 * ((m : ℝ) + 1))) * m = m / (50 * ((m : ℝ) + 1)) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- Scaled column potentials `v'_j = (1 - 2τ) v_j` (range `1/2 - τ`). -/
noncomputable def team_v2 {m : ℕ} (j : Fin (2 * m + 3)) : ℝ := (1 - 2 * team_tau m) * team_v j

lemma team_v2_bounds {m : ℕ} (j : Fin (2 * m + 3)) :
    0 ≤ team_v2 j ∧ team_v2 j ≤ (1 - 2 * team_tau m) / 2 := by
  have h1 := team_v_bounds j
  have ht := team_tau_le m
  unfold team_v2
  constructor <;> nlinarith

/-- The strengthened instance: `p(i,i) = 1/2`, `p(i, i+1 mod n) = 1/2 - v'_i + v'_{i+1} - τ`,
all other entries `0`. -/
noncomputable def team_P2 (m : ℕ) (i j : Fin (2 * m + 3)) : ℝ :=
  if j = i then 1 / 2
  else if team_next i j then 1 / 2 - team_v2 i + team_v2 j - team_tau m else 0

lemma team_P2_bounds (m : ℕ) (i j : Fin (2 * m + 3)) :
    0 ≤ team_P2 m i j ∧ team_P2 m i j ≤ 1 := by
  have hi := team_v2_bounds i
  have hj := team_v2_bounds j
  have ht := team_tau_pos m
  unfold team_P2
  split_ifs <;> constructor <;> linarith

/-- Strict dual slack on every off-diagonal entry. -/
lemma team_dual2 (m : ℕ) (i j : Fin (2 * m + 3)) (hji : j ≠ i) :
    team_P2 m i j ≤ (1 / 2 - team_v2 i) + team_v2 j - team_tau m := by
  have hi := team_v2_bounds i
  have hj := team_v2_bounds j
  unfold team_P2
  rw [if_neg hji]
  split_ifs
  · linarith
  · linarith

lemma team_dual2_diag (m : ℕ) (i : Fin (2 * m + 3)) :
    team_P2 m i i = (1 / 2 - team_v2 i) + team_v2 i := by
  simp [team_P2]

lemma team_weight2_id (m : ℕ) :
    team_weight (team_P2 m) (1 : Equiv.Perm (Fin (2 * m + 3))) = ((2 * m + 3 : ℕ) : ℝ) / 2 := by
  unfold team_weight team_P2
  simp
  ring

/-- Every line-up other than the identity has weight strictly below `n/2`. -/
lemma team_weight2_lt (m : ℕ) (σ : Equiv.Perm (Fin (2 * m + 3))) (hσ : σ ≠ 1) :
    team_weight (team_P2 m) σ < ((2 * m + 3 : ℕ) : ℝ) / 2 := by
  obtain ⟨i0, hi0⟩ : ∃ i, σ i ≠ i := by
    by_contra h
    exact hσ (Equiv.ext (fun i => by
      by_contra hi
      exact h ⟨i, hi⟩))
  unfold team_weight
  have hle : ∀ i ∈ (univ : Finset (Fin (2 * m + 3))),
      team_P2 m i (σ i) ≤ (1 / 2 - team_v2 i) + team_v2 (σ i) := by
    intro i _
    by_cases h : σ i = i
    · rw [h, team_dual2_diag]
    · have := team_dual2 m i (σ i) h
      have := team_tau_pos m
      linarith
  have hlt : ∃ i ∈ (univ : Finset (Fin (2 * m + 3))),
      team_P2 m i (σ i) < (1 / 2 - team_v2 i) + team_v2 (σ i) := by
    refine ⟨i0, mem_univ _, ?_⟩
    have := team_dual2 m i0 (σ i0) hi0
    have := team_tau_pos m
    linarith
  calc ∑ i, team_P2 m i (σ i) < ∑ i, ((1 / 2 - team_v2 i) + team_v2 (σ i)) :=
        Finset.sum_lt_sum hle hlt
    _ = ∑ i : Fin (2 * m + 3), (1 / 2 : ℝ) - ∑ i, team_v2 i + ∑ i, team_v2 (σ i) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ((2 * m + 3 : ℕ) : ℝ) / 2 := by
        rw [Equiv.sum_comp σ team_v2]
        simp
        ring

/-- The identity is the unique maximum-weight matching of the strengthened instance. -/
theorem team2_unique_maxWeight (m : ℕ) (M : Equiv.Perm (Fin (2 * m + 3))) :
    team_isMaxWeight (team_P2 m) M ↔ M = 1 := by
  constructor
  · intro hM
    by_contra hne
    have h1 := hM 1
    rw [team_weight2_id] at h1
    have h2 := team_weight2_lt m M hne
    linarith
  · rintro rfl σ
    rw [team_weight2_id]
    by_cases hσ : σ = 1
    · rw [hσ, team_weight2_id]
    · exact (team_weight2_lt m σ hσ).le

lemma team_id_winProb2 (m : ℕ) : team_winProb (team_P2 m) 1 = 1 / 2 := by
  unfold team_winProb
  have hP : (fun i : Fin (2 * m + 3) => team_P2 m i ((1 : Equiv.Perm (Fin (2 * m + 3))) i))
      = fun _ => (1 / 2 : ℝ) := by
    funext i; simp [team_P2]
  rw [hP, List.ofFn_const, show (2 * m + 3) / 2 + 1 = m + 2 by omega]
  exact team_half_odd m

/-- The list `0, b, 0, b, …, b, 0` (`m` copies of `b`). -/
def team_T2 (b : ℝ) : ℕ → List ℝ := fun
  | 0 => [0]
  | m + 1 => 0 :: b :: team_T2 b m

lemma team_T2_length (b : ℝ) (m : ℕ) : (team_T2 b m).length = 2 * m + 1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [team_T2, ih]; ring

lemma team_T2_get (b : ℝ) (m : ℕ) (k : ℕ) (hk : k < (team_T2 b m).length) :
    (team_T2 b m)[k] = if k % 2 = 0 then 0 else b := by
  induction m generalizing k with
  | zero =>
    simp [team_T2] at hk
    subst hk; simp [team_T2]
  | succ m ih =>
    match k, hk with
    | 0, _ => simp [team_T2]
    | 1, _ => simp [team_T2]
    | k + 2, hk =>
      simp only [team_T2, List.getElem_cons_succ]
      rw [ih k (by simp [team_T2] at hk; omega)]
      simp

lemma team_tail_nonneg (L : List ℝ) (hL : ∀ x ∈ L, 0 ≤ x ∧ x ≤ 1) (t : ℕ) :
    0 ≤ team_tail L t := by
  induction L generalizing t with
  | nil => simp [team_tail]; split_ifs <;> norm_num
  | cons p ps ih =>
    have hp := hL p (by simp)
    have ih' : ∀ s, 0 ≤ team_tail ps s := fun s => ih (fun x hx => hL x (by simp [hx])) s
    simp only [team_tail]
    have := ih' (t - 1)
    have := ih' t
    nlinarith

lemma team_T2_mem (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) (m : ℕ) : ∀ x ∈ team_T2 b m, 0 ≤ x ∧ x ≤ 1 := by
  induction m with
  | zero => intro x hx; simp [team_T2] at hx; subst hx; norm_num
  | succ m ih =>
    intro x hx
    simp only [team_T2, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · norm_num
    · exact hb
    · exact ih x hx

lemma team_T2_tail (b : ℝ) (hb : 0 ≤ b ∧ b ≤ 1) (m : ℕ) : b ^ m ≤ team_tail (team_T2 b m) m := by
  induction m with
  | zero => simp [team_T2, team_tail]
  | succ m ih =>
    simp only [team_T2, team_tail]
    rw [show m + 1 - 1 = m by omega]
    have h1 := team_tail_nonneg (team_T2 b m) (team_T2_mem b hb m) (m + 1)
    have h2 := team_tail_nonneg (team_T2 b m) (team_T2_mem b hb m) m
    have hbm : 0 ≤ b ^ m := pow_nonneg hb.1 m
    rw [pow_succ]
    nlinarith

/-- Edge probabilities of the rotation in the strengthened instance. -/
noncomputable def team_w2 {m : ℕ} (i : Fin (2 * m + 3)) : ℝ :=
  if i.val ≤ 1 then 3 / 4 - 3 / 2 * team_tau m
  else if i.val % 2 = 0 then 0 else 1 - 2 * team_tau m

lemma team_P2_rot (m : ℕ) (i : Fin (2 * m + 3)) :
    team_P2 m i (finRotate (2 * m + 3) i) = team_w2 i := by
  obtain ⟨hn, hne⟩ := team_rot_next m i
  have hc := team_rot_val m i
  have hi := i.isLt
  simp only [team_P2, if_neg hne, if_pos hn]
  unfold team_v2 team_v team_w2
  generalize finRotate (2 * m + 3) i = j at hc
  split_ifs at hc ⊢ <;> first | ring1 | (exfalso; omega)

lemma team_rot_list2 (m : ℕ) :
    List.ofFn (fun i : Fin (2 * m + 3) => team_P2 m i (finRotate (2 * m + 3) i))
      = (3 / 4 - 3 / 2 * team_tau m) :: (3 / 4 - 3 / 2 * team_tau m)
          :: team_T2 (1 - 2 * team_tau m) m := by
  have hP : (fun i : Fin (2 * m + 3) => team_P2 m i (finRotate (2 * m + 3) i))
      = fun i => team_w2 i := by
    funext i
    exact team_P2_rot m i
  rw [hP]
  apply List.ext_getElem
  · simp [team_T2_length]
  · intro k h1 h2
    rw [List.getElem_ofFn]
    unfold team_w2
    match k, h1, h2 with
    | 0, _, _ => simp
    | 1, _, _ => simp
    | k + 2, h1, h2 =>
      simp only [List.getElem_cons_succ]
      rw [team_T2_get _ m k (by simp [team_T2_length] at h2 ⊢; omega)]
      simp only [show ¬ (k + 2 ≤ 1) by omega, if_false]
      simp

/-- The rotation line-up of the strengthened instance wins with probability at least
`1/2 + 1/40`. -/
lemma team_rot_winProb2 (m : ℕ) :
    1 / 2 + 1 / 40 ≤ team_winProb (team_P2 m) (finRotate (2 * m + 3)) := by
  unfold team_winProb
  rw [team_rot_list2, show (2 * m + 3) / 2 + 1 = m + 2 by omega]
  set τ := team_tau m with hτ
  have ht0 := team_tau_pos m
  have ht1 := team_tau_le m
  have ht2 := team_tau_mul_le m
  set a : ℝ := 3 / 4 - 3 / 2 * τ with ha
  set b : ℝ := 1 - 2 * τ with hb
  have hb01 : 0 ≤ b ∧ b ≤ 1 := by constructor <;> linarith
  have hmem := team_T2_mem b hb01 m
  have hT := team_T2_tail b hb01 m
  have n1 := team_tail_nonneg _ hmem (m + 1)
  have n0 := team_tail_nonneg _ hmem m
  have n2 := team_tail_nonneg _ hmem (m + 2)
  -- Bernoulli: b^m ≥ 1 - 2τm ≥ 49/50
  have hbern : 1 + (m : ℝ) * (-2 * τ) ≤ (1 + (-2 * τ)) ^ m :=
    one_add_mul_le_pow (by linarith) m
  have hbm : (49 / 50 : ℝ) ≤ b ^ m := by
    rw [hb, show 1 - 2 * τ = 1 + (-2 * τ) by ring]
    nlinarith
  have ha0 : (147 / 200 : ℝ) ≤ a := by rw [ha]; linarith
  have ha1 : a ≤ 1 := by rw [ha]; linarith
  simp only [team_tail]
  rw [show m + 2 - 1 - 1 = m by omega, show m + 2 - 1 = m + 1 by omega]
  have hT' : (49 / 50 : ℝ) ≤ team_tail (team_T2 b m) m := le_trans hbm hT
  have hsq : (147 / 200 : ℝ) * (147 / 200) ≤ a * a := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 ha1) n1, mul_nonneg (sub_nonneg.2 ha1) n2,
    mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg (sub_nonneg.2 ha1) n2),
    mul_nonneg (by linarith : (0 : ℝ) ≤ a) (mul_nonneg (sub_nonneg.2 ha1) n1),
    mul_nonneg (sub_nonneg.2 ha1) (mul_nonneg (by linarith : (0 : ℝ) ≤ a) n1)]

/-- Theorem 4 (2) of arXiv:2605.21234 under its most generous (existential) reading: some
maximum-weight matching `M*` satisfies the bound. -/
def team_thm4_part2_exists (ε : ℕ → ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ P : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ P i j ∧ P i j ≤ 1) →
    ∀ O : Equiv.Perm (Fin n), team_isOptimal P O →
      ∃ Mstar : Equiv.Perm (Fin n), team_isMaxWeight P Mstar ∧
        ((n : ℝ) / 2 - Real.sqrt n * Real.log n ≤ team_weight P Mstar →
          team_weight P Mstar ≤ (n : ℝ) / 2 + Real.sqrt n * Real.log n →
          team_winProb P O ≤ team_winProb P Mstar
            + (4 + ε n) / ((n : ℝ) + 1) * ∑ i, (P i (Mstar i) - 1 / 2) ^ 2)

/-- Even the existential reading of Theorem 4 (2) of arXiv:2605.21234 is false, for every
function `ε` in place of `o(1)`: on the `(2m+3)`-player strengthened instance the all-`1/2`
identity is the unique maximum-weight matching (so the error term is `0`), it wins with
probability `1/2`, and the optimal line-up wins with probability at least `1/2 + 1/40`. -/
theorem team_thm4_part2_exists_false (ε : ℕ → ℝ) (N : ℕ) : ¬ team_thm4_part2_exists ε N := by
  intro h
  obtain ⟨O, -, hO⟩ := Finset.exists_max_image (univ : Finset (Equiv.Perm (Fin (2 * N + 3))))
    (team_winProb (team_P2 N)) ⟨1, Finset.mem_univ _⟩
  have hOpt : team_isOptimal (team_P2 N) O := fun σ => hO σ (Finset.mem_univ _)
  obtain ⟨M, hM, hbound⟩ := h (2 * N + 3) (by omega) (team_P2 N) (team_P2_bounds N) O hOpt
  have hM1 : M = 1 := (team2_unique_maxWeight N M).1 hM
  subst hM1
  have hn : (((2 * N + 3 : ℕ) : ℝ)) / 2 = team_weight (team_P2 N) 1 := (team_weight2_id N).symm
  have hsl : 0 ≤ Real.sqrt ((2 * N + 3 : ℕ) : ℝ) * Real.log ((2 * N + 3 : ℕ) : ℝ) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by norm_cast; omega))
  have key := hbound (by linarith) (by linarith)
  have hsq : ∑ i : Fin (2 * N + 3), (team_P2 N i ((1 : Equiv.Perm (Fin (2 * N + 3))) i) - 1 / 2) ^ 2
      = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [team_P2]
  rw [hsq, mul_zero, add_zero, team_id_winProb2] at key
  have hrot := hOpt (finRotate (2 * N + 3))
  have := team_rot_winProb2 N
  linarith

/-- Quantitative form of the strengthened counterexample: for every `m`, the identity is the
unique maximum-weight matching, its edges are all `1/2`, and every optimal line-up beats it by at
least `1/40`. -/
theorem team_gap_unique (m : ℕ) (O : Equiv.Perm (Fin (2 * m + 3)))
    (hO : team_isOptimal (team_P2 m) O) :
    (∀ M, team_isMaxWeight (team_P2 m) M ↔ M = 1) ∧
      (∀ i, team_P2 m i ((1 : Equiv.Perm (Fin (2 * m + 3))) i) = 1 / 2) ∧
      team_winProb (team_P2 m) 1 + 1 / 40 ≤ team_winProb (team_P2 m) O := by
  refine ⟨team2_unique_maxWeight m, fun i => by simp [team_P2], ?_⟩
  have := hO (finRotate (2 * m + 3))
  have := team_rot_winProb2 m
  rw [team_id_winProb2]
  linarith


#print axioms team_thm4_part2_false
#print axioms team_gap
#print axioms team_tail_eq_sum
#print axioms team_thm4_part2_exists_false
#print axioms team_gap_unique
#print axioms team2_unique_maxWeight
