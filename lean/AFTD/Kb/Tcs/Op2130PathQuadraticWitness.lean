import AFTD.Prelude
import AFTD.Kb.Tcs.Op2130PathChargeStage
import AFTD.Kb.Tcs.ForestCarpoolMaximumFibonacciTail
import AFTD.Kb.Tcs.Op2130TerminalDiscrepancyLePrefixMax
import AFTD.Kb.Tcs.CarpoolGreedyTailProbability
import AFTD.Kb.Tcs.CarpoolGreedyTailCount
import AFTD.Kb.Tcs.Op2130PathStorageReset
import AFTD.Kb.Tcs.CarpoolStep
import AFTD.Kb.Tcs.CarpoolGreedyOrientations
import AFTD.Kb.Tcs.ForestCarpoolComponentCoinLocality
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.MaxVertexDiscrepancy
import AFTD.Kb.Tcs.CarpoolMaxDiscrepancy
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op2130_path_quadratic_witness

Topic: online_algorithms   Node: c9e0405cab9e

Provenance: original. Related work: OP-2130, nested path schedules with repeated requests. Related work arXiv:2609.21348, Theorem 1.1 (deterministic greedy bound) and arXiv:2611.00388, Theorem 1.2 (a different randomized algorithm).

For every natural number D ≥ 1 there exist a natural n and a fixed list es of edges of the path graph on Fin n, allowing repetitions, of length at most 2^(100(D+1)²), for which 1 ≤ 2^(100(D+1)²) times the probability under independent fair tie coins that greedy carpooling reaches absolute vertex discrepancy at least D at some prefix of es.
-/

namespace Op2130

variable {n : ℕ}
open scoped Classical
open ForestCarpoolLocal

theorem bridge_tape_split (t : ℕ) (f : (Fin (t+1) → Bool) → ℝ) :
    (∑ r, f r) =
      ∑ s : Fin t → Bool, (f (Fin.cons true s) + f (Fin.cons false s)) := by
  calc
    (∑ r, f r) = ∑ p : Bool × (Fin t → Bool), f ((Fin.consEquiv fun _ => Bool) p) :=
      ((Fin.consEquiv fun _ => Bool).sum_comp f).symm
    _ = _ := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool,
        Finset.sum_add_distrib]
      ac_rfl

theorem bridge_tape_sum (es : Word n) (f : St n → ℝ) (d : St n) :
    (∑ r : Fin es.length → Bool, f (G n es (List.ofFn r) d)) =
      (2 : ℝ) ^ es.length * E es f d := by
  induction es generalizing d with
  | nil => simp [E, G]
  | cons e es ih =>
    simp only [List.length_cons]
    rw [bridge_tape_split]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, G, Finset.sum_add_distrib]
    rw [ih, ih, pow_succ, E]
    unfold upd
    ring

theorem bridge_aux_length (es : Word n) (cs : List Bool) (d : St n)
    (hc : cs.length = es.length) :
    es.length = (carpool_greedy_orientations.aux n es cs d).length := by
  induction es generalizing cs d with
  | nil => simp [carpool_greedy_orientations.aux]
  | cons e es ih =>
    cases cs with
    | nil => simp at hc
    | cons c cs =>
      simp only [carpool_greedy_orientations.aux, List.length_cons]
      exact congrArg Nat.succ (ih cs _ (by simpa using hc))

theorem mass_le (n : ℕ) (es : Word n) (m H : ℕ) (hm : 1 ≤ m) (hn : m ≤ n) :
    mass n es m H ≤ carpool_greedy_tail_probability n es H := by
  unfold mass carpool_greedy_tail_probability carpool_greedy_tail_count
  rw [le_div_iff₀ (by positivity), mul_comm, ← bridge_tape_sum, Finset.sum_boole]
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro r hr
  have hf := (Finset.mem_filter.mp hr).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
  let i : Fin n := ⟨0, by omega⟩
  have hi : G n es (List.ofFn r) (fun _ => 0) i = (H : ℤ) :=
    hf i (show 0 < m from hm)
  have hlen : es.length = (carpool_greedy_orientations n es (List.ofFn r)).length :=
    bridge_aux_length es (List.ofFn r) (fun _ => 0) (by simp)
  refine le_trans ?_ (op_2130_terminal_discrepancy_le_prefix_max n es _ hlen)
  unfold carpool_greedy_orientations
  rw [ForestCarpoolMax.foldl_aux]
  unfold max_vertex_discrepancy
  refine le_trans ?_ (Finset.le_sup (f := fun v => (G n es (List.ofFn r) (fun _ => 0) v).natAbs)
    (Finset.mem_univ i))
  simp [hi]

end Op2130

namespace Op2130

variable (mass : ∀ (n : ℕ), List (Fin n × Fin n) → ℕ → ℕ → ℝ)

theorem op2130_iterate_charge
    (hzero : ∀ n m, 1 ≤ mass n [] m 0)
    (htop : ∀ (n : ℕ) (es : List (Fin n × Fin n)) (m H : ℕ),
      1 ≤ m → m ≤ n → mass n es m H ≤ carpool_greedy_tail_probability n es H)
    (hstage : ∀ (n : ℕ) (es : List (Fin n × Fin n)) (L H : ℕ),
      2 ≤ L → L % 2 = 0 → 2 * (L + 2) ≤ n →
      ∃ w : List (Fin n × Fin n),
        (∀ e ∈ w, (SimpleGraph.pathGraph n).Adj e.1 e.2) ∧
        w.length ≤ 2^20 * L^7 ∧
        mass n es (2 * (L + 2)) H ≤ 25 * (L : ℝ)^2 * mass n (es ++ w) L (H+1)) :
    ∀ D : ℕ, 1 ≤ D →
      ∃ (n : ℕ) (es : List (Fin n × Fin n)),
        (∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2) ∧
        es.length ≤ 2 ^ (100 * (D + 1)^2) ∧
        1 ≤ (2 : ℝ) ^ (100 * (D + 1)^2) * carpool_greedy_tail_probability n es D := by
  intro D _hD
  let M : ℕ → ℕ := fun k => 6 * 2^k - 4
  let n := M D
  have hM0 : M 0 = 2 := by norm_num [M]
  have hM (k : ℕ) : 2 ≤ M k := by
    have : 1 ≤ (2 : ℕ)^k := Nat.one_le_two_pow
    dsimp only [M]
    omega
  have heven (k : ℕ) : M k % 2 = 0 := by
    dsimp only [M]
    omega
  have hrec (k : ℕ) : M (k+1) = 2 * (M k + 2) := by
    have : 1 ≤ (2 : ℕ)^k := Nat.one_le_two_pow
    dsimp only [M]
    rw [pow_succ]
    omega
  have hsub (k : ℕ) (hk : k ≤ D) : M k ≤ n := by
    dsimp only [n, M]
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hk)) _
  have hn : n ≤ 2 ^ (D + 3) := by
    dsimp only [n, M]
    rw [pow_add, show (2 : ℕ)^3 = 8 by decide]
    omega
  let A : ℕ := 2 ^ (20 + (D + 3) * 7)
  have hcost (k : ℕ) (hk : k ≤ D) : 2^20 * (M k)^7 ≤ A := by
    calc
      _ ≤ 2^20 * ((2 : ℕ)^(D + 3))^7 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ((hsub k hk).trans hn) _)
      _ = A := by
        dsimp only [A]
        rw [← pow_mul, ← pow_add]
  have hfac (k : ℕ) (hk : k ≤ D) : 25 * (M k : ℝ)^2 ≤ (A : ℝ) := by
    have h25 : 25 * (M k)^2 ≤ 2^20 * (M k)^7 :=
      Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right (by have := hM k; omega) (by decide))
    exact_mod_cast h25.trans (hcost k hk)
  have hprob (es : List (Fin n × Fin n)) (H : ℕ) :
      0 ≤ carpool_greedy_tail_probability n es H := by
    unfold carpool_greedy_tail_probability
    positivity
  have hiter : ∀ k : ℕ, k ≤ D → ∀ (es : List (Fin n × Fin n)) (H : ℕ),
      ∃ w : List (Fin n × Fin n),
        (∀ e ∈ w, (SimpleGraph.pathGraph n).Adj e.1 e.2) ∧
        w.length ≤ k * A ∧
        mass n es (M k) H ≤ (A : ℝ)^k * carpool_greedy_tail_probability n (es ++ w) (H + k) := by
    intro k
    induction k with
    | zero =>
      intro hk es H
      refine ⟨[], by simp, by simp, ?_⟩
      simpa only [List.append_nil, Nat.add_zero, pow_zero, one_mul] using
        htop n es (M 0) H (by rw [hM0]; decide) (hsub 0 hk)
    | succ k ih =>
      intro hk es H
      have hk' : k ≤ D := by omega
      have hfit : 2 * (M k + 2) ≤ n := (hrec k).symm.le.trans (hsub (k+1) hk)
      obtain ⟨v, hv, hvlen, hvstep⟩ := hstage n es (M k) H (hM k) (heven k) hfit
      obtain ⟨w, hw, hwlen, hwstep⟩ := ih hk' (es ++ v) (H + 1)
      refine ⟨v ++ w, ?_, ?_, ?_⟩
      · intro e he
        exact (List.mem_append.mp he).elim (hv e) (hw e)
      · rw [List.length_append, Nat.succ_mul]
        have := hvlen.trans (hcost k hk')
        omega
      · rw [List.append_assoc, show H + 1 + k = H + (k + 1) by omega] at hwstep
        rw [hrec k]
        refine hvstep.trans ?_
        refine (mul_le_mul_of_nonneg_left hwstep (by positivity : (0 : ℝ) ≤ 25 * (M k : ℝ)^2)).trans ?_
        rw [pow_succ' (A : ℝ) k, mul_assoc (A : ℝ)]
        exact mul_le_mul_of_nonneg_right (hfac k hk')
          (mul_nonneg (by positivity) (hprob _ _))
  obtain ⟨es, hes, hlen, hmass⟩ := hiter D le_rfl [] 0
  simp only [List.nil_append, Nat.zero_add] at hmass
  refine ⟨n, es, hes, hlen.trans ?_, (hzero n (M D)).trans (hmass.trans ?_)⟩
  · calc
      D * A ≤ 2^D * A := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := D)).le
      _ = 2 ^ (D + (20 + (D + 3) * 7)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (100 * (D + 1)^2) := Nat.pow_le_pow_right (by decide)
          (by nlinarith only [Nat.zero_le D, Nat.zero_le (D^2)])
  · refine mul_le_mul_of_nonneg_right ?_ (hprob es D)
    have hA : A^D ≤ 2 ^ (100 * (D + 1)^2) := by
      dsimp only [A]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith only [Nat.zero_le D, Nat.zero_le (D^2)])
    exact_mod_cast hA

end Op2130

/-- Nested fixed path requests force a quadratic-exponent lower bound for randomized greedy carpooling. -/
theorem op2130_path_quadratic_witness (D : ℕ) (hD : 1 ≤ D) :
    ∃ (n : ℕ) (es : List (Fin n × Fin n)),
      (∀ e ∈ es, (SimpleGraph.pathGraph n).Adj e.1 e.2) ∧
      es.length ≤ 2 ^ (100 * (D + 1)^2) ∧
      1 ≤ (2 : ℝ) ^ (100 * (D + 1)^2) * carpool_greedy_tail_probability n es D := by
  have hzero : ∀ n m, 1 ≤ Op2130.mass n [] m 0 := by
    intro n m
    simp [Op2130.mass,Op2130.E,Op2130.Flat]
  exact Op2130.op2130_iterate_charge Op2130.mass hzero Op2130.mass_le op2130_path_charge_stage D hD
