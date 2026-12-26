import AFTD.Prelude
import AFTD.Kb.Tcs.Op75Width3ShortZero
import AFTD.Kb.Tcs.ReluNetwork3Encode
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ReLUHiddenLayer
import AFTD.Kb.Tcs.ReLUNetwork
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.ReluEncodeNat
import AFTD.Kb.Tcs.EvalNetwork
import AFTD.Kb.Tcs.ReluEncodeHiddenLayer3
import AFTD.Kb.Tcs.EvalHiddenLayer
import AFTD.Kb.Tcs.ReluEncodeVec3
import AFTD.Kb.Tcs.ReluEncodeInt
import AFTD.Kb.Tcs.ReluEncodeRat

/-!
# op75_width3_integer_evaluation

Topic: np_completeness   Node: 72f522e2773b

Provenance: helper lemma. OP-75, arXiv:2610.06092, Corollary 5.12 and Remark 5.15. Explicit binary certificate verification for the width-three NP membership direction.

For a width-three network and naturals a and b with b positive, the scaled integer output vanishes exactly when the real output at a/b vanishes. The encoding of the integer output and of each state numerator and common denominator at every depth has length at most the combined network and fraction encoding lengths.
-/

namespace Op75Int

open Op75Short

-- Multiply denominators separately for each group of coefficients.
def den (qs : List ℚ) : ℤ := (qs.map fun q => (q.den : ℤ)).prod
-- Delete one occurrence of the denominator, even when denominators repeat.
def coeff (qs : List ℚ) (q : ℚ) : ℤ :=
  ((qs.map fun r => (r.den : ℤ)).erase (q.den:ℤ)).prod * q.num

abbrev Registers := ℤ × (Fin 3 → ℤ)

def start (N : ReLUNetwork 3) (a b : ℕ) : Registers :=
  ((b : ℤ) * den (input N), fun i =>
    (a : ℤ) * coeff (input N) (N.in_weight i) + (b : ℤ) * coeff (input N) (N.in_bias i))

def affine (s : Registers) (qs : List ℚ) (w : Fin 3 → ℚ) (c : ℚ) : ℤ :=
  (∑ i, s.2 i * coeff qs (w i)) + s.1 * coeff qs c

def step (s : Registers) (l : ReLUHiddenLayer 3) : Registers :=
  (s.1 * den (layer l), fun i => max (affine s (layer l) (l.weight i) (l.bias i)) 0)

def atDepth (N : ReLUNetwork 3) (a b j : ℕ) : Registers :=
  (N.layers.take j).foldl step (start N a b)

def eval (N : ReLUNetwork 3) (a b : ℕ) : ℤ :=
  affine (atDepth N a b N.layers.length) (output N) N.out_weight N.out_bias

lemma denominator (qs : List ℚ) : 0 < den qs ∧ |den qs| ≤ 2 ^ cost qs ∧
    ∀ q ∈ qs, Scaled (cost qs) (den qs) q := by
  induction qs with
  | nil => simp [den, cost]
  | cons q qs ih =>
    obtain ⟨hd,hbound,hqs⟩ := ih
    obtain ⟨hq,hscale⟩ := Op75Short.singleton q
    have hden : (0:ℤ) < q.den := by exact_mod_cast q.den_pos
    rw [show cost (q :: qs) = bits q + cost qs by simp [cost],
        show den (q :: qs) = (q.den:ℤ) * den qs by simp [den]]
    refine ⟨mul_pos hden hd, ?_, ?_⟩
    · rw [abs_mul, pow_add]
      exact mul_le_mul hq hbound (abs_nonneg _) (by positivity)
    · intro r hr
      rcases List.mem_cons.mp hr with h|h
      · subst r
        exact hscale.extend hbound
      · rw [Nat.add_comm, mul_comm]
        exact (hqs r h).extend hq

lemma coeff_eq {qs : List ℚ} {q : ℚ} (h : q ∈ qs) :
    (coeff qs q : ℝ) = (den qs : ℝ) * (q : ℝ) := by
  have hm : (q.den:ℤ) ∈ qs.map (fun r => (r.den:ℤ)) := List.mem_map.mpr ⟨q,h,rfl⟩
  have hd : ((qs.map fun r => (r.den : ℤ)).erase (q.den:ℤ)).prod * (q.den:ℤ) = den qs :=
    (mul_comm _ _).trans (List.prod_erase hm)
  have he := congrArg (fun z : ℤ => (z:ℝ)) hd
  simp only [Int.cast_mul, Int.cast_natCast] at he
  have hp : (0:ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [coeff, Int.cast_mul, Rat.cast_def, ← mul_div_assoc, eq_div_iff hp.ne', mul_right_comm, he]

lemma coeff_bound {qs : List ℚ} {q : ℚ} (h : q ∈ qs) :
    |coeff qs q| ≤ 2 ^ cost qs := by
  obtain ⟨a,ha,he⟩ := (denominator qs).2.2 q h
  have he' : (coeff qs q : ℝ) = a := (coeff_eq h).trans he
  have : coeff qs q = a := by exact_mod_cast he'
  rwa [this]

def Represents (s : Registers) (x : Fin 3 → ℝ) : Prop :=
  0 < s.1 ∧ ∀ i, (s.2 i : ℝ) = (s.1:ℝ) * x i

lemma start_rep (N : ReLUNetwork 3) (a b : ℕ) (hb : 0 < b) :
    Represents (start N a b) (fun i => (N.in_weight i:ℝ) * ((a:ℝ) / b) + (N.in_bias i:ℝ)) := by
  have hb' : (0:ℤ) < b := by exact_mod_cast hb
  refine ⟨mul_pos hb' (denominator (input N)).1, ?_⟩
  intro i
  have hw : N.in_weight i ∈ input N := List.mem_append_left _ (mem_vec _ i)
  have hc : N.in_bias i ∈ input N := List.mem_append_right _ (mem_vec _ i)
  simp only [start, Int.cast_add, Int.cast_mul, Int.cast_natCast, coeff_eq hw, coeff_eq hc]
  have hp : (b:ℝ) ≠ 0 := by positivity
  field_simp

lemma affine_rep {s : Registers} {x : Fin 3 → ℝ} (hs : Represents s x)
    {qs : List ℚ} {w : Fin 3 → ℚ} {c : ℚ} (hw : ∀ i, w i ∈ qs) (hc : c ∈ qs) :
    (affine s qs w c : ℝ) = ((s.1 * den qs : ℤ):ℝ) *
      ((∑ i, (w i : ℝ) * x i) + (c:ℝ)) := by
  have hw' (i : Fin 3) := coeff_eq (hw i)
  simp only [affine, Int.cast_add, Int.cast_mul, Int.cast_sum, coeff_eq hc, hw', hs.2]
  rw [mul_add (↑s.1 * (den qs : ℝ)), Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

lemma step_rep {s : Registers} {x : Fin 3 → ℝ} (hs : Represents s x) (l : ReLUHiddenLayer 3) :
    Represents (step s l) (evalHiddenLayer l x) := by
  have hp := mul_pos hs.1 (denominator (layer l)).1
  have hd : (0:ℝ) ≤ ((s.1 * den (layer l) : ℤ):ℝ) := by exact_mod_cast hp.le
  refine ⟨hp, ?_⟩
  intro i
  have hc : l.bias i ∈ layer l := List.mem_append_right _ (mem_vec _ i)
  simp only [step, Int.cast_max, Int.cast_zero, evalHiddenLayer, relu,
    affine_rep hs (mem_weight l i) hc, mul_max_of_nonneg _ _ hd, mul_zero]

lemma fold_rep (ls : List (ReLUHiddenLayer 3)) {s : Registers} {x : Fin 3 → ℝ}
    (hs : Represents s x) :
    Represents (ls.foldl step s) (ls.foldl (fun v l => evalHiddenLayer l v) x) := by
  induction ls generalizing s x with
  | nil => exact hs
  | cons l ls ih => exact ih (step_rep hs l)

theorem eval_zero (N : ReLUNetwork 3) (a b : ℕ) (hb : 0 < b) :
    eval N a b = 0 ↔ evalNetwork N ((a:ℝ) / (b:ℝ)) = 0 := by
  have hs := fold_rep N.layers (start_rep N a b hb)
  have hw (i : Fin 3) : N.out_weight i ∈ output N := List.mem_append_left _ (mem_vec _ i)
  have hc : N.out_bias ∈ output N := by simp [output]
  have hin := affine_rep hs hw hc
  have hp := mul_pos hs.1 (denominator (output N)).1
  have hp' : (((N.layers.foldl step (start N a b)).1 * den (output N) : ℤ):ℝ) ≠ 0 :=
    by exact_mod_cast hp.ne'
  have he : (eval N a b : ℝ) =
      (((N.layers.foldl step (start N a b)).1 * den (output N) : ℤ):ℝ) *
        evalNetwork N ((a:ℝ) / (b:ℝ)) := by
    simpa only [eval, atDepth, List.take_length, evalNetwork] using hin
  have hc' : eval N a b = 0 ↔ (eval N a b : ℝ) = 0 := by simp
  rw [hc', he, mul_eq_zero, or_iff_right hp']

-- Each addition level costs one extra bit. Each product adds the bit budgets.
def Small (k : ℕ) (s : Registers) : Prop := |s.1| ≤ 2^k ∧ ∀ i, |s.2 i| ≤ 2^k

lemma times {u v : ℤ} {k m : ℕ} (hu : |u| ≤ 2^k) (hv : |v| ≤ 2^m) :
    |u*v| ≤ 2^(k+m) := by
  rw [abs_mul, pow_add]
  exact mul_le_mul hu hv (abs_nonneg _) (by positivity)

lemma plus {u v : ℤ} {k : ℕ} (hu : |u| ≤ 2^k) (hv : |v| ≤ 2^k) :
    |u+v| ≤ 2^(k+1) := by
  rw [pow_succ, mul_two]
  exact (abs_add_le _ _).trans (add_le_add hu hv)

lemma boost {u : ℤ} {k m : ℕ} (hu : |u| ≤ 2^k) (h : k ≤ m) : |u| ≤ 2^m :=
  hu.trans (pow_le_pow_right₀ (by norm_num) h)

def digits (a b : ℕ) : ℕ := (Nat.digits 2 a).length + (Nat.digits 2 b).length

lemma start_small (N : ReLUNetwork 3) (a b : ℕ) :
    Small (digits a b + cost (input N) + 1) (start N a b) := by
  have bound (u : ℕ) (hu : (Nat.digits 2 u).length ≤ digits a b) :
      |(u:ℤ)| ≤ 2 ^ digits a b := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast ((Nat.digits_length_le_iff (by decide : 1 < 2) u).mp hu).le
  have ha := bound a (by unfold digits; omega)
  have hb := bound b (by unfold digits; omega)
  refine ⟨boost (times hb (denominator (input N)).2.1) (by omega), ?_⟩
  intro i
  have hw : N.in_weight i ∈ input N := List.mem_append_left _ (mem_vec _ i)
  have hc : N.in_bias i ∈ input N := List.mem_append_right _ (mem_vec _ i)
  exact plus (times ha (coeff_bound hw)) (times hb (coeff_bound hc))

lemma affine_small {k : ℕ} {s : Registers} (hs : Small k s)
    {qs : List ℚ} {w : Fin 3 → ℚ} {c : ℚ} (hw : ∀ i, w i ∈ qs) (hc : c ∈ qs) :
    |affine s qs w c| ≤ 2 ^ (k + cost qs + 2) := by
  have term (i : Fin 3) := times (hs.2 i) (coeff_bound (hw i))
  have h := plus (plus (term 0) (term 1)) (plus (term 2) (times hs.1 (coeff_bound hc)))
  simpa only [affine, Fin.sum_univ_three, add_assoc] using h

lemma step_small {k : ℕ} {s : Registers} (hs : Small k s) (l : ReLUHiddenLayer 3) :
    Small (k + cost (layer l) + 2) (step s l) := by
  refine ⟨boost (times hs.1 (denominator (layer l)).2.1) (by omega), ?_⟩
  intro i
  have hc : l.bias i ∈ layer l := List.mem_append_right _ (mem_vec _ i)
  have h := affine_small hs (mem_weight l i) hc
  simp only [step]
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le ((le_abs_self _).trans h) (by positivity)

lemma fold_small (ls : List (ReLUHiddenLayer 3)) {k : ℕ} {s : Registers} (hs : Small k s) :
    Small (k + steps ls) (ls.foldl step s) := by
  induction ls generalizing k s with
  | nil => simpa [steps] using hs
  | cons l ls ih =>
    rw [show k + steps (l :: ls) = k + cost (layer l) + 2 + steps ls by
          simp only [steps, List.map_cons, List.sum_cons]; omega]
    exact ih (step_small hs l)

def limit (N : ReLUNetwork 3) (a b : ℕ) : ℕ := digits a b + budget N + 1
def size (N : ReLUNetwork 3) (a b : ℕ) : ℕ :=
  (relu_network3_encode N).length + (relu_encode_nat a ++ relu_encode_nat b).length

lemma depth_small (N : ReLUNetwork 3) (a b j : ℕ) :
    Small (limit N a b) (atDepth N a b j) := by
  have h := fold_small (N.layers.take j) (start_small N a b)
  have ht : steps (N.layers.take j) + steps (N.layers.drop j) = steps N.layers := by
    simp only [steps, ← List.sum_append, ← List.map_append, List.take_append_drop]
  have he : digits a b + cost (input N) + 1 + steps (N.layers.take j) ≤ limit N a b :=
    by unfold limit budget; omega
  exact ⟨boost h.1 he,fun i => boost (h.2 i) he⟩

lemma eval_small (N : ReLUNetwork 3) (a b : ℕ) : |eval N a b| ≤ 2 ^ limit N a b := by
  have h := fold_small N.layers (start_small N a b)
  have hw (i : Fin 3) : N.out_weight i ∈ output N := List.mem_append_left _ (mem_vec _ i)
  have hc : N.out_bias ∈ output N := by simp [output]
  simp only [eval, atDepth, List.take_length]
  exact boost (affine_small h hw hc) (by unfold limit budget; omega)

lemma bits_fit (N : ReLUNetwork 3) (a b : ℕ) {u : ℤ} (hu : |u| ≤ 2 ^ limit N a b) :
    (relu_encode_int u).length ≤ size N a b := by
  have hv : u.natAbs ≤ 2 ^ limit N a b := by
    rw [← Int.natCast_natAbs] at hu
    exact_mod_cast hu
  have hu' := small_len hv
  have hb : 2 * budget N + 6 ≤ (relu_network3_encode N).length := by
    have h := layers_len N.layers
    have hc (q : ℚ) : cost [q] = bits q := by simp [cost]
    simp only [budget, input, output, cost_append, hc, relu_network3_encode,
      List.length_append, List.length_cons, List.length_nil, vec_len, rat_len]
    omega
  simp only [relu_encode_int, List.length_cons, size, List.length_append, nat_len]
  rw [nat_len] at hu'
  unfold limit digits at hu'
  omega

end Op75Int

theorem op75_width3_integer_evaluation (N : ReLUNetwork 3) (a b : ℕ) (hb : 0 < b) :
    (Op75Int.eval N a b = 0 ↔ evalNetwork N ((a:ℝ) / (b:ℝ)) = 0) ∧
    (relu_encode_int (Op75Int.eval N a b)).length ≤
      (relu_network3_encode N).length + (relu_encode_nat a ++ relu_encode_nat b).length ∧
    ∀ j : ℕ, (relu_encode_int (Op75Int.atDepth N a b j).1).length ≤
        (relu_network3_encode N).length + (relu_encode_nat a ++ relu_encode_nat b).length ∧
      ∀ i : Fin 3, (relu_encode_int ((Op75Int.atDepth N a b j).2 i)).length ≤
        (relu_network3_encode N).length + (relu_encode_nat a ++ relu_encode_nat b).length := by
  refine ⟨Op75Int.eval_zero N a b hb, Op75Int.bits_fit N a b (Op75Int.eval_small N a b), ?_⟩
  intro j
  have h := Op75Int.depth_small N a b j
  exact ⟨Op75Int.bits_fit N a b h.1, fun i => Op75Int.bits_fit N a b (h.2 i)⟩
