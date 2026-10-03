# AFTD knowledge base

64 machine-verified declarations -- 14 definitions and 50 theorems -- across 2 domain(s).

Every declaration below was elaborated by Lean 4 against Mathlib and passed `#print axioms` with only `propext`, `Classical.choice` and `Quot.sound`. Within a topic they appear in the order they were proved, so a declaration's dependencies always precede it.

| Domain | Topics | Definitions | Theorems |
| --- | ---: | ---: | ---: |
| [Theoretical Computer Science](#theoretical-computer-science) | 7 | 9 | 45 |
| [Game Theory & Mathematical Economics](#game-theory--mathematical-economics) | 4 | 5 | 5 |

## Theoretical Computer Science

The mathematics of computation: what can be computed, at what cost, and with what guarantees. Machine models, complexity classes, algorithm analysis, and the lower-bound techniques that go with them.

### Algorithm Design & Analysis

`algorithms`

#### `binary_tree_num_leaves_le_pow_height`

The number of leaves of any binary tree is at most 2 raised to its height.

```lean
/-- Every binary tree of height h has at most 2^h leaves. -/
theorem binary_tree_num_leaves_le_pow_height {α : Type*} (t : BinaryTree α) :
    t.numLeaves ≤ 2 ^ t.height := by
  induction t with
  | nil => simp
  | node _ a b ha hb =>
    simp only [BinaryTree.numLeaves, BinaryTree.height]
    have h1 : 2 ^ a.height ≤ 2 ^ max a.height b.height :=
      Nat.pow_le_pow_right (by omega) (le_max_left a.height b.height)
    have h2 : 2 ^ b.height ≤ 2 ^ max a.height b.height :=
      Nat.pow_le_pow_right (by omega) (le_max_right a.height b.height)
    omega
```

#### `comparison_sort_decision_tree_height_ge`

If a binary decision tree has at least n! leaves, then 2^(height) >= n!, establishing the comparison sorting lower bound.

```lean
/-- Any decision tree capable of distinguishing n! permutations has height at least log_2(n!). -/
theorem comparison_sort_decision_tree_height_ge {α : Type*} (t : BinaryTree α) (n : ℕ)
    (h : n.factorial ≤ t.numLeaves) :
    n.factorial ≤ 2 ^ t.height := h.trans (binary_tree_num_leaves_le_pow_height t)
```

Depends on: `binary_tree_num_leaves_le_pow_height`

#### `divide_and_conquer_equal_roots_recurrence`

For any real branching factor a, base value d and step cost c, the recurrence T(k+1) = a*T(k) + c*a^(k+1) has exact solution T(k) = d*a^k + c*k*a^k.

```lean
/-- Closed-form solution to the divide-and-conquer recurrence with equal roots T(k+1) = a * T(k) + c * a^(k+1). -/
theorem divide_and_conquer_equal_roots_recurrence
    (T : ℕ → ℝ) (a c d : ℝ)
    (h0 : T 0 = d)
    (hrec : ∀ k : ℕ, T (k + 1) = a * T k + c * a ^ (k + 1)) :
    ∀ k : ℕ, T k = d * a ^ k + c * (k : ℝ) * a ^ k := by
  intro k
  induction' k with k ih
  · simp [h0]
  · rw [hrec k, ih]
    push_cast
    ring
```

#### `divide_and_conquer_mergesort_recurrence`

The mergesort recurrence T(k+1) = 2*T(k) + c*2^(k+1) with base cost T(0) = d has exact solution T(k) = d*2^k + c*k*2^k.

```lean
/-- Exact closed-form solution to the classic mergesort recurrence on power-of-two input sizes. -/
theorem divide_and_conquer_mergesort_recurrence
    (T : ℕ → ℝ) (c d : ℝ)
    (h0 : T 0 = d)
    (hrec : ∀ k : ℕ, T (k + 1) = 2 * T k + c * 2 ^ (k + 1)) :
    ∀ k : ℕ, T k = d * 2 ^ k + c * (k : ℝ) * 2 ^ k := divide_and_conquer_equal_roots_recurrence T 2 c d h0 hrec
```

Depends on: `divide_and_conquer_equal_roots_recurrence`

#### `divide_and_conquer_recursion_tree`

For any branching factor a and cost function g, the divide-and-conquer recurrence T(k+1) = a*T(k) + g(k+1) has exact solution T(k) = a^k * T(0) + sum_{j=1}^k a^(k-j) * g(j).

```lean
/-- The general recursion tree summation formula for divide-and-conquer recurrences T(k+1) = a*T(k) + g(k+1). -/
theorem divide_and_conquer_recursion_tree
    (T : ℕ → ℝ) (g : ℕ → ℝ) (a : ℝ)
    (hrec : ∀ k : ℕ, T (k + 1) = a * T k + g (k + 1)) :
    ∀ k : ℕ, T k = a ^ k * T 0 + Finset.sum (Finset.Icc 1 k) (fun j => a ^ (k - j) * g j) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hrec k, ih]
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hsum : a * (∑ j ∈ Finset.Icc 1 k, a ^ (k - j) * g j) =
        ∑ j ∈ Finset.Icc 1 k, a ^ (k + 1 - j) * g j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ k := (Finset.mem_Icc.mp hj).2
      have : a * (a ^ (k - j) * g j) = (a * a ^ (k - j)) * g j := by ring
      rw [this, ← pow_succ']
      congr 2
      omega
    simp only [Nat.sub_self, pow_zero, one_mul]
    have : a * (a ^ k * T 0) = a ^ (k + 1) * T 0 := by
      rw [← mul_assoc, ← pow_succ']
    linarith
```

#### `divide_and_conquer_unequal_roots_recurrence`

For real branching factor a and cost ratio r with a != r, base value d and cost scale c, the recurrence T(k+1) = a*T(k) + c*r^(k+1) with T(0) = d has exact solution T(k) = d*a^k + c*r*(a^k - r^k)/(a - r).

```lean
/-- The exact solution of the divide-and-conquer recurrence with unequal roots (a ≠ r), corresponding to Master theorem cases 1 and 3. -/
theorem divide_and_conquer_unequal_roots_recurrence
    (T : ℕ → ℝ) (a r c d : ℝ) (har : a ≠ r)
    (h0 : T 0 = d)
    (hrec : ∀ k : ℕ, T (k + 1) = a * T k + c * r ^ (k + 1)) :
    ∀ k : ℕ, T k = d * a ^ k + c * r * ((a ^ k - r ^ k) / (a - r)) := by
  intro k
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hrec, ih]
    have h_sub : a - r ≠ 0 := sub_ne_zero.mpr har
    rw [pow_succ a k, pow_succ r k]
    field_simp
    ring
```

### Automata & Formal Languages

`automata`

#### `is_regular_zero`

The empty language is regular.

```lean
/-- The empty language is regular. -/
theorem is_regular_zero {α : Type*} : (0 : Language α).IsRegular := ⟨Unit, inferInstance, ⟨fun _ _ => (), (), ∅⟩, by
  ext x
  simp [DFA.mem_accepts]⟩
```

#### `is_regular_diff`

The difference L1 \\ L2 of two regular languages is regular.

```lean
/-- Regular languages are closed under set difference. -/
theorem is_regular_diff {α : Type*} {L1 L2 : Language α} (h1 : L1.IsRegular) (h2 : L2.IsRegular) : (L1 \ L2).IsRegular := by
  rw [sdiff_eq]
  exact h1.inf h2.compl
```

#### `is_regular_left_quotient`

For any word w and regular language L, the left quotient L / w = { u | w ++ u ∈ L } is regular.

```lean
/-- The left quotient of a regular language by any word is regular. -/
theorem is_regular_left_quotient {α : Type*} {L : Language α} (h : L.IsRegular) (w : List α) : (L.leftQuotient w).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient] at *
  refine h.subset ?_
  rintro - ⟨x, rfl⟩
  rw [← Language.leftQuotient_append]
  exact Set.mem_range_self (w ++ x)
```

#### `is_regular_iff_nfa`

A language is regular if and only if it is accepted by a nondeterministic finite automaton with finitely many states.

```lean
/-- A language is regular if and only if it is accepted by a nondeterministic finite automaton with finitely many states. -/
theorem is_regular_iff_nfa {α : Type*} {L : Language α} : L.IsRegular ↔ ∃ (σ : Type) (_ : Fintype σ) (M : NFA α σ), M.accepts = L := by
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    exact ⟨σ, inferInstance, M.toNFA, M.toNFA_correct⟩
  · rintro ⟨σ, _, M, rfl⟩
    exact ⟨Set σ, inferInstance, M.toDFA, NFA.toDFA_correct⟩
```

#### `is_regular_iff_enfa`

A language is regular if and only if it is accepted by an epsilon-nondeterministic finite automaton with finitely many states.

```lean
/-- A language is regular if and only if it is accepted by an epsilon-nondeterministic finite automaton with finitely many states. -/
theorem is_regular_iff_enfa {α : Type*} {L : Language α} : L.IsRegular ↔ ∃ (σ : Type) (_ : Fintype σ) (M : εNFA α σ), M.accepts = L := by
  rw [is_regular_iff_nfa]
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    exact ⟨σ, inferInstance, M.toεNFA, M.toεNFA_correct⟩
  · rintro ⟨σ, _, M, rfl⟩
    exact ⟨σ, inferInstance, M.toNFA, M.toNFA_correct⟩
```

Depends on: `is_regular_iff_nfa`

#### `is_regular_symm_diff`

The symmetric difference of two regular languages is regular.

```lean
/-- The symmetric difference of two regular languages is regular. -/
theorem is_regular_symm_diff {α : Type*} {L1 L2 : Language α} (h1 : L1.IsRegular) (h2 : L2.IsRegular) : (symmDiff L1 L2).IsRegular := by
  rw [symmDiff_def]
  exact (is_regular_diff h1 h2).add (is_regular_diff h2 h1)
```

Depends on: `is_regular_diff`

#### `nfa_accepts_is_regular`

The language accepted by any finite-state nondeterministic finite automaton is regular.

```lean
/-- The language accepted by any finite-state nondeterministic finite automaton is regular. -/
theorem nfa_accepts_is_regular {α : Type*} {σ : Type*} [Fintype σ] (M : NFA α σ) : M.accepts.IsRegular := Language.isRegular_iff.2 ⟨Set σ, inferInstance, M.toDFA, NFA.toDFA_correct⟩
```

#### `is_regular_kstar`

The Kleene star of any regular language is regular.

```lean
open Set Computability
open scoped Classical

def is_regular_kstar_enfa {α : Type*} {σ : Type*} (M : εNFA α σ) : εNFA α (Option σ) where
  step
    | none, none => { some s | s ∈ M.start }
    | none, some _ => ∅
    | some s, none => { some t | t ∈ M.step s none } ∪ if s ∈ M.accept then {none} else ∅
    | some s, some a => { some t | t ∈ M.step s (some a) }
  start := {none}
  accept := {none}

lemma is_regular_kstar_isPath_lift {α σ : Type*} (M : εNFA α σ) {s t : σ} {w : List (Option α)}
    (h : M.IsPath s t w) : (is_regular_kstar_enfa M).IsPath (some s) (some t) w := by
  induction h with
  | nil u => exact εNFA.IsPath.nil (some u)
  | cons u v w a rest hstep hpath ih =>
    refine εNFA.IsPath.cons (some u) (some v) (some w) a rest ?_ ih
    cases a with
    | none =>
      left; exact ⟨u, hstep, rfl⟩
    | some a =>
      exact ⟨u, hstep, rfl⟩

lemma is_regular_kstar_start_step {α σ : Type*} (M : εNFA α σ) {s : σ} (hs : s ∈ M.start) :
    (is_regular_kstar_enfa M).IsPath none (some s) [none] := by
  have : some s ∈ (is_regular_kstar_enfa M).step none none := ⟨s, hs, rfl⟩
  exact εNFA.IsPath.cons (some s) none (some s) none [] this (εNFA.IsPath.nil (some s))

lemma is_regular_kstar_accept_step {α σ : Type*} (M : εNFA α σ) {s : σ} (hs : s ∈ M.accept) :
    (is_regular_kstar_enfa M).IsPath (some s) none [none] := by
  have : (none : Option σ) ∈ (is_regular_kstar_enfa M).step (some s) none := by
    right; rw [if_pos hs]; exact Set.mem_singleton none
  exact εNFA.IsPath.cons none (some s) none none [] this (εNFA.IsPath.nil none)

lemma is_regular_kstar_path_of_mem {α σ : Type*} (M : εNFA α σ) {w : List α} (hw : w ∈ M.accepts) :
    ∃ p : List (Option α), p.reduceOption = w ∧ (is_regular_kstar_enfa M).IsPath none none p := by
  rw [εNFA.mem_accepts_iff_exists_path] at hw
  obtain ⟨s₁, s₂, x', hs₁, hs₂, rfl, hpath⟩ := hw
  refine ⟨[none] ++ (x' ++ [none]), ?_, ?_⟩
  · simp [List.reduceOption_append, List.reduceOption_cons_of_none]
  · rw [εNFA.isPath_append]
    refine ⟨some s₁, is_regular_kstar_start_step M hs₁, ?_⟩
    rw [εNFA.isPath_append]
    exact ⟨some s₂, is_regular_kstar_isPath_lift M hpath, is_regular_kstar_accept_step M hs₂⟩

lemma is_regular_kstar_path_of_kstar {α σ : Type*} (M : εNFA α σ) {w : List α} (hw : w ∈ (M.accepts)∗) :
    ∃ p : List (Option α), p.reduceOption = w ∧ (is_regular_kstar_enfa M).IsPath none none p := by
  rw [Language.mem_kstar] at hw
  obtain ⟨L, rfl, hL⟩ := hw
  induction L with
  | nil =>
    refine ⟨[], rfl, εNFA.IsPath.nil none⟩
  | cons y ys ih =>
    have hy : y ∈ M.accepts := hL y (by simp)
    obtain ⟨p₁, hp₁, hpath₁⟩ := is_regular_kstar_path_of_mem M hy
    obtain ⟨p₂, hp₂, hpath₂⟩ := ih (fun z hz => hL z (by simp [hz]))
    refine ⟨p₁ ++ p₂, ?_, ?_⟩
    · rw [List.reduceOption_append, hp₁, hp₂, List.flatten_cons]
    · rw [εNFA.isPath_append]
      exact ⟨none, hpath₁, hpath₂⟩

lemma is_regular_kstar_path_some_to_none {α σ : Type*} (M : εNFA α σ) (q : List (Option α)) :
    ∀ (s : σ), (is_regular_kstar_enfa M).IsPath (some s) none q →
      ∃ (q₁ : List (Option α)) (s₂ : σ) (q₂ : List (Option α)),
        q = q₁ ++ none :: q₂ ∧
        M.IsPath s s₂ q₁ ∧
        s₂ ∈ M.accept ∧
        (is_regular_kstar_enfa M).IsPath none none q₂ := by
  induction q with
  | nil =>
    intro s h
    have := h.eq_of_nil
    contradiction
  | cons b q ih =>
    intro s h
    cases h with
    | cons t _ _ _ _ hstep hpath =>
      cases b with
      | none =>
        change t ∈ ({ some u | u ∈ M.step s none } ∪ if s ∈ M.accept then {none} else ∅) at hstep
        rcases hstep with (⟨u, hu, rfl⟩ | ht)
        · obtain ⟨q₁, s₂, q₂, rfl, hM, hs₂, hrest⟩ := ih u hpath
          exact ⟨none :: q₁, s₂, q₂, rfl, εNFA.IsPath.cons u s s₂ none q₁ hu hM, hs₂, hrest⟩
        · split_ifs at ht with hs
          · have : t = none := ht
            subst this
            exact ⟨[], s, q, rfl, εNFA.IsPath.nil s, hs, hpath⟩
          · contradiction
      | some a =>
        change t ∈ { some u | u ∈ M.step s (some a) } at hstep
        obtain ⟨u, hu, rfl⟩ := hstep
        obtain ⟨q₁, s₂, q₂, rfl, hM, hs₂, hrest⟩ := ih u hpath
        exact ⟨some a :: q₁, s₂, q₂, rfl, εNFA.IsPath.cons u s s₂ (some a) q₁ hu hM, hs₂, hrest⟩

lemma is_regular_kstar_path_none_to_none {α σ : Type*} (M : εNFA α σ) (p : List (Option α)) :
    (is_regular_kstar_enfa M).IsPath none none p → p.reduceOption ∈ (M.accepts)∗ := by
  intro h
  induction' hn : p.length using Nat.strong_induction_on with n ih generalizing p
  cases p with
  | nil =>
    simp [Language.nil_mem_kstar]
  | cons a q =>
    cases h with
    | cons t _ _ _ _ hstep hpath =>
      cases a with
      | some a =>
        change t ∈ (∅ : Set (Option σ)) at hstep
        contradiction
      | none =>
        change t ∈ { some s | s ∈ M.start } at hstep
        obtain ⟨s₁, hs₁, rfl⟩ := hstep
        obtain ⟨q₁, s₂, q₂, rfl, hpath₁, hs₂, hpath₂⟩ := is_regular_kstar_path_some_to_none M q s₁ hpath
        have hlen : q₂.length < n := by
          subst hn
          simp; omega
        have ih_q₂ := ih q₂.length hlen q₂ hpath₂ rfl
        have h_q₁ : q₁.reduceOption ∈ M.accepts := by
          rw [εNFA.mem_accepts_iff_exists_path]
          exact ⟨s₁, s₂, q₁, hs₁, hs₂, rfl, hpath₁⟩
        have h_mul : q₁.reduceOption ++ q₂.reduceOption ∈ M.accepts * (M.accepts)∗ :=
          Language.append_mem_mul h_q₁ ih_q₂
        have h_sub : M.accepts * (M.accepts)∗ ≤ (M.accepts)∗ := mul_kstar_le_kstar
        simp [List.reduceOption_cons_of_none, List.reduceOption_append]
        exact h_sub h_mul

lemma is_regular_kstar_accepts {α σ : Type*} (M : εNFA α σ) :
    (is_regular_kstar_enfa M).accepts = (M.accepts)∗ := by
  ext w
  rw [εNFA.mem_accepts_iff_exists_path]
  constructor
  · rintro ⟨s₁, s₂, x', hs₁, hs₂, rfl, hpath⟩
    change s₁ = none at hs₁
    change s₂ = none at hs₂
    subst hs₁ hs₂
    exact is_regular_kstar_path_none_to_none M x' hpath
  · intro hw
    obtain ⟨p, rfl, hpath⟩ := is_regular_kstar_path_of_kstar M hw
    exact ⟨none, none, p, rfl, rfl, rfl, hpath⟩

/-- Regular languages are closed under Kleene star. -/
theorem is_regular_kstar {α : Type*} {L : Language α} (h : L.IsRegular) : (KStar.kstar L).IsRegular := by
  rw [is_regular_iff_enfa] at h ⊢
  obtain ⟨σ, _, M, rfl⟩ := h
  exact ⟨Option σ, inferInstance, is_regular_kstar_enfa M, is_regular_kstar_accepts M⟩
```

Depends on: `is_regular_iff_enfa`

#### `is_regular_mul`

The concatenation of two regular languages is regular.

```lean
open Language Set

def is_regular_mul_f {α : Type*} (L2 : Language α) (p : Language α × Set (Language α)) : Language α :=
  ((p.1 * L2 : Set (List α)) ∪ (⋃₀ p.2 : Set (List α)) : Set (List α))

def is_regular_mul_S {α : Type*} (L1 L2 : Language α) (w : List α) : Set (Language α) :=
  { K | ∃ bs, (∃ u ∈ L1, u ++ bs = w) ∧ K = L2.leftQuotient bs }

lemma is_regular_mul_S_subset {α : Type*} (L1 L2 : Language α) (w : List α) :
    is_regular_mul_S L1 L2 w ⊆ range L2.leftQuotient := by
  rintro K ⟨bs, _, rfl⟩
  exact ⟨bs, rfl⟩

lemma is_regular_mul_leftQuotient_eq {α : Type*} (L1 L2 : Language α) (w : List α) :
    (L1 * L2).leftQuotient w = is_regular_mul_f L2 (L1.leftQuotient w, is_regular_mul_S L1 L2 w) := by
  ext y
  simp only [mem_leftQuotient, is_regular_mul_f, Language.mem_mul, is_regular_mul_S]
  constructor
  · intro hy
    rcases hy with ⟨u, hu, v, hv, huv⟩
    rw [List.append_eq_append_iff] at huv
    rcases huv with (⟨as, hu', hy'⟩ | ⟨bs, hw', hv'⟩)
    · right
      refine ⟨L2.leftQuotient as, ⟨as, ⟨u, hu, hu'.symm⟩, rfl⟩, ?_⟩
      show as ++ y ∈ L2
      rw [← hy']
      exact hv
    · left
      refine ⟨bs, ?_, v, hv, hv'.symm⟩
      show w ++ bs ∈ L1
      rw [← hw']
      exact hu
  · rintro (⟨as, has, v, hv, rfl⟩ | ⟨K, ⟨bs, ⟨u, hu, rfl⟩, rfl⟩, hy⟩)
    · refine ⟨w ++ as, has, v, hv, by simp [List.append_assoc]⟩
    · refine ⟨u, hu, bs ++ y, hy, by simp [List.append_assoc]⟩

/-- Regular languages are closed under concatenation. -/
theorem is_regular_mul {α : Type*} {L1 L2 : Language α} (h1 : L1.IsRegular) (h2 : L2.IsRegular) : (L1 * L2).IsRegular := by
  rw [Language.isRegular_iff_finite_range_leftQuotient] at h1 h2 ⊢
  have H : (is_regular_mul_f L2 '' (Set.range L1.leftQuotient ×ˢ Set.powerset (Set.range L2.leftQuotient))).Finite :=
    (h1.prod h2.powerset).image (is_regular_mul_f L2)
  refine H.subset ?_
  rintro _ ⟨w, rfl⟩
  rw [is_regular_mul_leftQuotient_eq]
  exact Set.mem_image_of_mem _ ⟨Set.mem_range_self w, is_regular_mul_S_subset L1 L2 w⟩
```

Depends on: `is_regular_iff_enfa`

### Circuit Complexity & Lower Bounds

`circuits`

#### `GateType`

The standard Boolean gate types in circuit complexity: conjunction (AND), disjunction (OR), and negation (NOT).

```lean
/-- The standard Boolean gate types: AND, OR, and NOT. -/
inductive GateType where
  | and
  | or
  | not
deriving DecidableEq, Repr
```

#### `BooleanCircuit`

A Boolean circuit with n inputs over the standard De Morgan basis, with constructors for input variables indexed by Fin n, Boolean constants, negation (NOT), conjunction (AND), and disjunction (OR).

```lean
/-- A Boolean circuit on n inputs over the standard De Morgan basis (AND, OR, NOT). -/
inductive BooleanCircuit (n : Nat) where
  | var (i : Fin n) : BooleanCircuit n
  | const (b : Bool) : BooleanCircuit n
  | not (c : BooleanCircuit n) : BooleanCircuit n
  | and (c₁ c₂ : BooleanCircuit n) : BooleanCircuit n
  | or (c₁ c₂ : BooleanCircuit n) : BooleanCircuit n
```

#### `CircuitGate`

A gate in a straight-line program representation of a Boolean circuit on n inputs, which can be an input variable indexed by Fin n, a Boolean constant, a NOT gate referencing a previous gate index, or an AND or OR gate referencing two previous gate indices.

```lean
/-- A gate in a straight-line program with n inputs. -/
inductive CircuitGate (n : Nat) where
  | var (i : Fin n)
  | const (b : Bool)
  | not (src : Nat)
  | and (src1 src2 : Nat)
  | or (src1 src2 : Nat)
deriving DecidableEq, Repr
```

#### `boolean_circuit_eval`

Evaluates a Boolean circuit c with n inputs on a variable truth assignment x : Fin n → Bool, by structural recursion: variables look up their value in x, constants return their Boolean value, and NOT, AND, OR gates apply the corresponding Boolean operations to the evaluations of their subcircuits.

```lean
/-- Evaluates a Boolean circuit on a truth assignment to its input variables. -/
def boolean_circuit_eval {n : Nat} (c : BooleanCircuit n) (x : Fin n → Bool) : Bool :=
  match c with
  | BooleanCircuit.var i => x i
  | BooleanCircuit.const b => b
  | BooleanCircuit.not c' => !boolean_circuit_eval c' x
  | BooleanCircuit.and c₁ c₂ => boolean_circuit_eval c₁ x && boolean_circuit_eval c₂ x
  | BooleanCircuit.or c₁ c₂ => boolean_circuit_eval c₁ x || boolean_circuit_eval c₂ x
```

Depends on: `BooleanCircuit`

#### `boolean_circuit_eval_not_not`

For any Boolean circuit c on n variables and any input assignment x : Fin n → Bool, evaluating the double negation BooleanCircuit.not (BooleanCircuit.not c) on x equals evaluating c on x.

```lean
/-- Evaluating the double negation of a circuit yields the same value as the circuit itself. -/
theorem boolean_circuit_eval_not_not {n : Nat} (c : BooleanCircuit n) (x : Fin n → Bool) : boolean_circuit_eval (BooleanCircuit.not (BooleanCircuit.not c)) x = boolean_circuit_eval c x := by
  simp [boolean_circuit_eval]
```

Depends on: `BooleanCircuit`, `boolean_circuit_eval`

### Complexity Classes & Machine Models

`complexity_basics`

#### `CoClass`

The complement class co(C) of a complexity class C on languages over alphabet α consists of all languages L whose complement is in C.

```lean
/-- The complement class coC of a complexity class C consists of languages whose complement is in C. -/
def CoClass {α : Type*} (C : Language α → Prop) : Language α → Prop := fun L => C Lᶜ
```

#### `co_class_involutive`

The complement operation on complexity classes is an involution: a language L is in co(co(C)) if and only if L is in C.

```lean
/-- The co-class operation is involutive: co(co(C)) = C. -/
theorem co_class_involutive {α : Type*} (C : Language α → Prop) (L : Language α) :
    CoClass (CoClass C) L ↔ C L := by
  dsimp [CoClass]
  rw [compl_compl]
```

Depends on: `CoClass`

#### `class_closed_under_compl_iff_eq_co`

A complexity class C is closed under complement if and only if C equals its complement class co(C).

```lean
/-- A complexity class is closed under complement if and only if it equals its co-class. -/
theorem class_closed_under_compl_iff_eq_co {α : Type*} (C : Language α → Prop) :
    (∀ L, C L → C Lᶜ) ↔ (∀ L, C L ↔ CoClass C L) := by
  constructor
  · intro h L
    refine ⟨h L, fun hCo => ?_⟩
    have h1 := h Lᶜ hCo
    rwa [compl_compl] at h1
  · intro h L hCL
    exact (h L).mp hCL
```

Depends on: `CoClass`

#### `co_class_monotone`

If a complexity class C₁ is contained in a complexity class C₂, then co(C₁) is contained in co(C₂).

```lean
/-- The co-class operation preserves class inclusion. -/
theorem co_class_monotone {α : Type*} (C₁ C₂ : Language α → Prop)
    (h : ∀ L, C₁ L → C₂ L) (L : Language α) (hL : CoClass C₁ L) : CoClass C₂ L := h Lᶜ hL
```

Depends on: `CoClass`

#### `decider_class_eq_co`

Any complexity class defined by a family of deciders that is closed under negation equals its complement class.

```lean
/-- A deterministic complexity class defined by deciders closed under negation equals its complement class. -/
theorem decider_class_eq_co {α : Type*} (D : (List α → Bool) → Prop)
    (hD : ∀ f, D f → D (fun w => !f w)) :
    ∀ L : Language α, (∃ f, D f ∧ ∀ w, w ∈ L ↔ f w = true) ↔
      CoClass (fun L' : Language α => ∃ f, D f ∧ ∀ w, w ∈ L' ↔ f w = true) L := by
  let C : Language α → Prop := fun L' => ∃ f, D f ∧ ∀ w, w ∈ L' ↔ f w = true
  have h_compl : ∀ L, C L → C Lᶜ := by
    intro L ⟨f, hfD, hfL⟩
    refine ⟨fun w => !f w, hD f hfD, ?_⟩
    intro w
    change (w ∉ L) ↔ (!f w) = true
    rw [hfL w]
    cases f w <;> simp
  exact (class_closed_under_compl_iff_eq_co C).mp h_compl
```

Depends on: `CoClass`, `class_closed_under_compl_iff_eq_co`

#### `class_eq_co_iff_subset_co`

A complexity class equals its complement class if and only if it is contained in its complement class.

```lean
/-- A class equals its complement class iff it is contained in its complement class. -/
theorem class_eq_co_iff_subset_co {α : Type*} (C : Language α → Prop) :
    (∀ L, C L ↔ CoClass C L) ↔ (∀ L, C L → CoClass C L) := by
  constructor
  · intro h L
    exact (h L).1
  · intro h L
    constructor
    · exact h L
    · intro hL
      have h1 := h Lᶜ hL
      dsimp [CoClass] at h1
      rwa [compl_compl] at h1
```

Depends on: `CoClass`

#### `class_subset_inter_co_of_eq_co`

If a complexity class equals its complement class and is contained in a second class, then it is contained in the intersection of that second class with the second class's complement class.

```lean
/-- A class closed under complement and contained in a second class is contained in that class intersected with its complement class. -/
theorem class_subset_inter_co_of_eq_co {α : Type*} (C₁ C₂ : Language α → Prop)
    (h₁ : ∀ L, C₁ L ↔ CoClass C₁ L)
    (h₂ : ∀ L, C₁ L → C₂ L) :
    ∀ L, C₁ L → C₂ L ∧ CoClass C₂ L := fun L hL => ⟨h₂ L hL, co_class_monotone C₁ C₂ h₂ L ((h₁ L).mp hL)⟩
```

Depends on: `CoClass`, `co_class_monotone`

#### `class_eq_co_of_class_eq`

If two complexity classes are equal and the first equals its complement class, then the second equals its complement class too.

```lean
/-- Equalling one's complement class transfers along equality of classes. -/
theorem class_eq_co_of_class_eq {α : Type*} (C₁ C₂ : Language α → Prop)
    (h₁ : ∀ L, C₁ L ↔ CoClass C₁ L)
    (h₂ : ∀ L, C₁ L ↔ C₂ L) :
    ∀ L, C₂ L ↔ CoClass C₂ L := by
  intro L
  unfold CoClass at *
  rw [← h₂, h₁, h₂]
```

Depends on: `CoClass`

### Computability & Recursion Theory

`computability`

#### `REComplete`

A predicate `p` is RE-complete if it is recursively enumerable and every recursively enumerable predicate many-one reduces to `p`.

```lean
/-- A predicate on a primcodable type is RE-complete if it is RE and every RE predicate is many-one reducible to it. -/
def REComplete {α : Type*} [Primcodable α] (p : α → Prop) : Prop := REPred p ∧ ∀ {β : Type*} [Primcodable β] (q : β → Prop), REPred q → q ≤₀ p
```

#### `not_re_compl_of_re_and_not_computable`

If a predicate is recursively enumerable but undecidable, then its complement is not recursively enumerable (Post's theorem).

```lean
/-- The complement of an undecidable recursively enumerable predicate is not recursively enumerable. -/
theorem not_re_compl_of_re_and_not_computable {α : Type*} [Primcodable α] {p : α → Prop} (hre : REPred p) (hnc : ¬ComputablePred p) : ¬REPred (fun a => ¬p a) := fun hrec => hnc (ComputablePred.computable_iff_re_compl_re'.2 ⟨hre, hrec⟩)
```

#### `self_halting_problem_re`

The diagonal halting problem, consisting of codes c such that c halts on its own code, is recursively enumerable.

```lean
/-- The diagonal halting problem (self-halting problem) is recursively enumerable. -/
theorem self_halting_problem_re : REPred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom) := (Nat.Partrec.Code.eval_part.comp Computable.id Computable.encode).dom_re
```

#### `self_halting_problem_undecidable`

The diagonal halting problem is not computable.

```lean
/-- The diagonal halting problem is undecidable (not computable). -/
theorem self_halting_problem_undecidable : ¬ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom) := by
  intro h
  obtain ⟨_, hc⟩ := h
  let f : Nat.Partrec.Code → ℕ →. ℕ := fun c _ =>
    cond (decide (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom) Part.none (Part.some 0)
  have hf : Partrec₂ f :=
    Partrec.cond (hc.comp Computable.fst) Partrec.none (Computable.const 0).partrec
  obtain ⟨c, e⟩ := Nat.Partrec.Code.fixed_point₂ hf
  have e_app := congr_fun e (Encodable.encode c)
  dsimp [f] at e_app
  by_cases H : (Nat.Partrec.Code.eval c (Encodable.encode c)).Dom
  · have h_none := e_app ▸ H
    simp [H] at h_none
  · apply H
    rw [e_app]
    simp [H]
```

#### `re_pred_or`

If p and q are recursively enumerable predicates, then their disjunction fun a => p a ∨ q a is recursively enumerable.

```lean
/-- The disjunction of two recursively enumerable predicates is recursively enumerable. -/
theorem re_pred_or {α : Type*} [Primcodable α] {p q : α → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∨ q a) := by
  obtain ⟨k, hk, hdom⟩ := Partrec.merge' hp hq
  have h_re : REPred (fun a => (k a).Dom) := hk.dom_re
  refine h_re.of_eq fun a => ?_
  rw [(hdom a).2]
  simp [Part.assert]
```

#### `self_halting_compl_not_re`

The complement of the diagonal halting problem is not recursively enumerable.

```lean
/-- The complement of the diagonal halting problem is not recursively enumerable. -/
theorem self_halting_compl_not_re : ¬REPred (fun c : Nat.Partrec.Code => ¬(Nat.Partrec.Code.eval c (Encodable.encode c)).Dom) := not_re_compl_of_re_and_not_computable self_halting_problem_re self_halting_problem_undecidable
```

Depends on: `not_re_compl_of_re_and_not_computable`, `self_halting_problem_re`, `self_halting_problem_undecidable`

#### `re_complete_of_le`

If p is RE-complete, q is recursively enumerable, and p many-one reduces to q, then q is RE-complete.

```lean
universe u in
/-- If p is RE-complete, q is RE, and p ≤₀ q, then q is RE-complete (for predicates in the same universe). -/
theorem re_complete_of_le {α β : Type*} [Primcodable α] [Primcodable β]
    {p : α → Prop} {q : β → Prop} (hp : REComplete.{_, u} p) (hq : REPred q) (h : p ≤₀ q) :
    REComplete.{_, u} q := ⟨hq, fun _ hr => (hp.2 _ hr).trans h⟩
```

Depends on: `REComplete`

#### `not_computable_of_manyOneReducible`

If `p` is many-one reducible to `q` and `p` is undecidable (not computable), then `q` is undecidable.

```lean
/-- Undecidability transfers forward under many-one reductions. -/
theorem not_computable_of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop} (h₁ : p ≤₀ q) (h₂ : ¬ComputablePred p) : ¬ComputablePred q :=
  mt (ComputablePred.computable_of_manyOneReducible h₁) h₂
```

#### `re_of_manyOneReducible`

If `p` is many-one reducible to `q` and `q` is recursively enumerable, then `p` is recursively enumerable.

```lean
/-- Recursive enumerability is preserved backwards under many-one reductions. -/
theorem re_of_manyOneReducible {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop} (h₁ : p ≤₀ q) (h₂ : REPred q) : REPred p := by
  obtain ⟨f, hf, hpq⟩ := h₁
  have hqf : REPred (q ∘ f) := Partrec.comp h₂ hf
  exact REPred.of_eq hqf fun a => (hpq a).symm
```

#### `re_pred_and`

If p and q are recursively enumerable predicates, then their conjunction fun a => p a ∧ q a is recursively enumerable.

```lean
/-- Conjunction of two recursively enumerable predicates is recursively enumerable. -/
theorem re_pred_and {α : Type*} [Primcodable α] {p q : α → Prop} (hp : REPred p) (hq : REPred q) : REPred (fun a => p a ∧ q a) := by
  have hg : Partrec₂ (fun (a : α) (_ : Unit) => Part.assert (q a) fun _ => Part.some ()) :=
    hq.comp Computable.fst
  have h := hp.bind hg
  refine h.of_eq fun a => ?_
  apply Part.ext
  intro u
  simp [Part.mem_assert_iff, Part.mem_bind_iff]
```

#### `manyOneReducible_compl`

If a predicate p many-one reduces to q, then the complement of p many-one reduces to the complement of q.

```lean
/-- Many-one reducibility is preserved under taking complements. -/
theorem manyOneReducible_compl {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop} (h : p ≤₀ q) : (fun a => ¬p a) ≤₀ (fun b => ¬q b) := by
  rcases h with ⟨f, hf, hred⟩
  exact ⟨f, hf, fun a => not_congr (hred a)⟩
```

#### `not_re_of_manyOneReducible_and_not_re`

If p is many-one reducible to q and p is not recursively enumerable, then q is not recursively enumerable.

```lean
/-- If p reduces to q and p is not RE, then q is not RE. -/
theorem not_re_of_manyOneReducible_and_not_re {α β : Type*} [Primcodable α] [Primcodable β] {p : α → Prop} {q : β → Prop} (h : p ≤₀ q) (hp : ¬REPred p) : ¬REPred q := by
  intro hq
  exact hp (re_of_manyOneReducible h hq)
```

Depends on: `re_of_manyOneReducible`

### Graph Theory & Graph Algorithms

`graphs`

#### `graph_matching_num`

The matching number of a graph G is the supremum of the cardinalities of the edge sets of all matchings in G.

```lean
/-- The matching number of a graph, defined as the supremum of cardinalities of edge sets of matchings in G. -/
noncomputable def graph_matching_num {V : Type*} (G : SimpleGraph V) : ℕ∞ := ⨆ (M : SimpleGraph.Subgraph G) (_ : M.IsMatching), M.edgeSet.encard
```

#### `graph_matching_encard_le_vertex_cover_encard`

For any matching M and any vertex cover c of a simple graph G, the number of edges in M is at most the number of vertices in c.

```lean
lemma graph_matching_encard_le_vertex_cover_encard_exists {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.Subgraph G} {c : Set V} (hc : G.IsVertexCover c) (e : M.edgeSet) :
    ∃ v ∈ c, v ∈ e.val := by
  obtain ⟨e, he⟩ := e
  induction' e using Sym2.ind with u v
  rw [SimpleGraph.Subgraph.mem_edgeSet] at he
  have hadj : G.Adj u v := M.adj_sub he
  rcases hc hadj with hu | hv
  · exact ⟨u, hu, Sym2.mem_mk_left u v⟩
  · exact ⟨v, hv, Sym2.mem_mk_right u v⟩

lemma graph_matching_encard_le_vertex_cover_encard_eq_of_mem {V : Type*} {G : SimpleGraph V}
    {M : SimpleGraph.Subgraph G} (hM : M.IsMatching) {e₁ e₂ : Sym2 V}
    (h₁ : e₁ ∈ M.edgeSet) (h₂ : e₂ ∈ M.edgeSet) {v : V}
    (hv₁ : v ∈ e₁) (hv₂ : v ∈ e₂) : e₁ = e₂ := by
  induction' e₁ using Sym2.ind with u₁ w₁
  induction' e₂ using Sym2.ind with u₂ w₂
  rw [SimpleGraph.Subgraph.mem_edgeSet] at h₁ h₂
  rcases Sym2.mem_iff.mp hv₁ with rfl | rfl <;>
  rcases Sym2.mem_iff.mp hv₂ with rfl | rfl
  · have h_eq := hM.eq_of_adj_left h₁ h₂
    rw [h_eq]
  · have h_eq := hM.eq_of_adj_left h₁ h₂.symm
    rw [h_eq, Sym2.eq_swap]
  · have h_eq := hM.eq_of_adj_left h₁.symm h₂
    rw [h_eq, Sym2.eq_swap]
  · have h_eq := hM.eq_of_adj_left h₁.symm h₂.symm
    rw [h_eq]

/-- The cardinality of edges in any matching is at most the cardinality of any vertex cover. -/
theorem graph_matching_encard_le_vertex_cover_encard {V : Type*} (G : SimpleGraph V) (M : SimpleGraph.Subgraph G) (c : Set V) (hM : M.IsMatching) (hc : G.IsVertexCover c) : M.edgeSet.encard ≤ c.encard := by
  let f : M.edgeSet → c := fun e ↦
    ⟨Classical.choose (graph_matching_encard_le_vertex_cover_encard_exists hc e),
     (Classical.choose_spec (graph_matching_encard_le_vertex_cover_encard_exists hc e)).1⟩
  have hf : Function.Injective f := by
    intro e₁ e₂ h
    have h_val : Classical.choose (graph_matching_encard_le_vertex_cover_encard_exists hc e₁) =
                 Classical.choose (graph_matching_encard_le_vertex_cover_encard_exists hc e₂) :=
      congr_arg Subtype.val h
    have hv₁ := (Classical.choose_spec (graph_matching_encard_le_vertex_cover_encard_exists hc e₁)).2
    have hv₂ := (Classical.choose_spec (graph_matching_encard_le_vertex_cover_encard_exists hc e₂)).2
    rw [h_val] at hv₁
    exact Subtype.ext (graph_matching_encard_le_vertex_cover_encard_eq_of_mem hM e₁.2 e₂.2 hv₁ hv₂)
  exact ENat.card_le_card_of_injective hf
```

Depends on: `graph_matching_num`

#### `graph_matching_num_le_vertex_cover_num`

In any simple graph G, the matching number is at most the vertex cover number.

```lean
/-- Weak duality: matching number is bounded above by vertex cover number. -/
theorem graph_matching_num_le_vertex_cover_num {V : Type*} (G : SimpleGraph V) : graph_matching_num G ≤ G.vertexCoverNum := by
  obtain ⟨s, hs1, hs2⟩ := G.vertexCoverNum_exists
  exact iSup_le fun M => iSup_le fun hM => hs1 ▸ graph_matching_encard_le_vertex_cover_encard G M s hM hs2
```

Depends on: `graph_matching_num`, `graph_matching_encard_le_vertex_cover_encard`

#### `graph_matching_num_bot`

The matching number of the empty graph (bot) is 0.

```lean
/-- The empty graph has matching number 0. -/
theorem graph_matching_num_bot {V : Type*} : graph_matching_num (⊥ : SimpleGraph V) = 0 := by
  unfold graph_matching_num
  apply le_antisymm
  · refine iSup_le fun M => iSup_le fun _ => ?_
    have h : M.edgeSet = ∅ :=
      Set.subset_empty_iff.mp (SimpleGraph.edgeSet_bot ▸ M.edgeSet_subset)
    rw [h, Set.encard_empty]
  · exact zero_le
```

Depends on: `graph_matching_num`

#### `graph_matching_num_mono`

If G and G' are simple graphs on the same vertex set with G ≤ G', then the matching number of G is at most the matching number of G'.

```lean
/-- The matching number of a subgraph is at most that of the supergraph. -/
theorem graph_matching_num_mono {V : Type*} {G G' : SimpleGraph V} (h : G ≤ G') :
    graph_matching_num G ≤ graph_matching_num G' := by
  unfold graph_matching_num
  refine iSup_le fun M => iSup_le fun hM => ?_
  have hM' : (M.map (SimpleGraph.Hom.ofLE h)).IsMatching := hM.map_ofLE h
  have hedge : (M.map (SimpleGraph.Hom.ofLE h)).edgeSet = M.edgeSet := by
    rw [SimpleGraph.Subgraph.edgeSet_map]
    have : (Sym2.map (SimpleGraph.Hom.ofLE h : V → V) : Sym2 V → Sym2 V) = id := by ext ⟨a, b⟩; rfl
    rw [this, Set.image_id]
  rw [← hedge]
  exact le_iSup_of_le (M.map (SimpleGraph.Hom.ofLE h)) (le_iSup_of_le hM' le_rfl)
```

Depends on: `graph_matching_num`

#### `vertex_cover_num_add_indep_num`

In any finite simple graph G, the sum of the vertex cover number and the independence number is equal to the number of vertices.

```lean
/-- Gallai's identity: the sum of the vertex cover number and the independence number equals the vertex count. -/
theorem vertex_cover_num_add_indep_num {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.vertexCoverNum + G.indepNum = Fintype.card V := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    have h_vc : G.IsVertexCover (s : Set V)ᶜ := by
      rw [SimpleGraph.isVertexCover_compl]
      exact hs.isIndepSet
    have h1 : G.vertexCoverNum ≤ (s : Set V)ᶜ.encard := h_vc.vertexCoverNum_le
    have h2 : (s : Set V).encard = (G.indepNum : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, hs.card_eq]
    have h3 : (s : Set V)ᶜ.encard + (s : Set V).encard = (Fintype.card V : ℕ∞) := by
      rw [add_comm, Set.encard_add_encard_compl, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    rw [← h2, ← h3]
    gcongr
  · obtain ⟨c, hc_card, hc_vc⟩ := G.vertexCoverNum_exists
    have h_indep : G.IsIndepSet (cᶜ.toFinset : Set V) := by
      rwa [Set.coe_toFinset, SimpleGraph.isIndepSet_compl_iff_isVertexCover]
    have hs_card : (cᶜ.toFinset.card : ℕ∞) ≤ G.indepNum := by
      exact_mod_cast (h_indep.card_le_indepNum)
    have h_encard : cᶜ.encard = (cᶜ.toFinset.card : ℕ∞) := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    have h_univ : (Fintype.card V : ℕ∞) = c.encard + cᶜ.encard := by
      rw [Set.encard_add_encard_compl, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    rw [h_univ, hc_card, h_encard]
    gcongr
```

#### `graph_matching_num_le_encard_edgeSet`

In any simple graph G, the matching number is at most the cardinality of the edge set.

```lean
/-- The matching number of a simple graph is at most the cardinality of its edge set. -/
theorem graph_matching_num_le_encard_edgeSet {V : Type*} (G : SimpleGraph V) :
    graph_matching_num G ≤ G.edgeSet.encard := by
  unfold graph_matching_num
  exact iSup_le fun M => iSup_le fun _ => Set.encard_le_encard M.edgeSet_subset
```

Depends on: `graph_matching_num`

### NP-Completeness & Reductions

`np_completeness`

#### `CnfLit`

A CNF literal over a variable type V is either a positive variable or a negated variable.

```lean
/-- A literal over variable type `V`, either a positive or negative occurrence of a variable. -/
inductive CnfLit (V : Type*) | pos (v : V) : CnfLit V
  | neg (v : V) : CnfLit V
```

#### `CnfSatisfiable`

A CNF formula (a list of clauses, each a list of literals) is satisfiable if there is a truth assignment such that every clause contains at least one true literal.

```lean
/-- A CNF formula is satisfiable if there exists a truth assignment satisfying at least one literal in each clause. -/
def CnfSatisfiable {V : Type*} (f : List (List (CnfLit V))) : Prop := ∃ τ : V → Bool, ∀ c ∈ f, ∃ l ∈ c, match l with
    | CnfLit.pos v => τ v = true
    | CnfLit.neg v => τ v = false
```

Depends on: `CnfLit`

#### `cnf_empty_satisfiable`

The empty CNF formula has no clauses to satisfy, hence is satisfiable under any truth assignment.

```lean
/-- The empty CNF formula is vacuously satisfiable. -/
theorem cnf_empty_satisfiable (V : Type*) : CnfSatisfiable (V := V) [] := ⟨fun _ => true, fun _ h => nomatch h⟩
```

Depends on: `CnfSatisfiable`

#### `cnf_satisfiable_subset`

If every clause of a CNF formula `f1` is contained in a CNF formula `f2` (that is, `f1 ⊆ f2`), and `f2` is satisfiable (`CnfSatisfiable f2`), then `f1` is also satisfiable (`CnfSatisfiable f1`).

```lean
/-- Subformula monotonicity: any subformula (subset of clauses) of a satisfiable CNF formula is satisfiable. -/
theorem cnf_satisfiable_subset {V : Type*} {f1 f2 : List (List (CnfLit V))}
    (hsub : f1 ⊆ f2) (hsat : CnfSatisfiable f2) : CnfSatisfiable f1 := by
  obtain ⟨τ, hτ⟩ := hsat
  exact ⟨τ, fun c hc => hτ c (hsub hc)⟩
```

Depends on: `CnfSatisfiable`, `CnfLit`

#### `cnf_single_clause_satisfiable_iff`

A CNF formula consisting of a single clause `c`, namely `[c]`, is satisfiable (`CnfSatisfiable [c]`) if and only if the clause `c` is non-empty (`c ≠ []`).

```lean
/-- A single-clause CNF formula [c] is satisfiable if and only if the clause c is non-empty. -/
theorem cnf_single_clause_satisfiable_iff {V : Type*} (c : List (CnfLit V)) :
    CnfSatisfiable [c] ↔ c ≠ [] := by
  constructor
  · rintro ⟨τ, hτ⟩ rfl
    obtain ⟨l, hl, -⟩ := hτ [] (List.Mem.head _)
    cases hl
  · intro hc
    cases c with
    | nil => contradiction
    | cons l ls =>
      cases l with
      | pos v =>
        use (fun _ => true)
        intro c' hc'
        obtain rfl := List.mem_singleton.mp hc'
        exact ⟨CnfLit.pos v, List.Mem.head _, rfl⟩
      | neg v =>
        use (fun _ => false)
        intro c' hc'
        obtain rfl := List.mem_singleton.mp hc'
        exact ⟨CnfLit.neg v, List.Mem.head _, rfl⟩
```

Depends on: `CnfSatisfiable`, `CnfLit`

#### `cnf_resolution_soundness`

Soundness of the resolution rule: for any truth assignment `τ : V → Bool`, variable `v : V`, and clauses `C, D : List (CnfLit V)`, if there exists a literal in `C ++ [CnfLit.pos v]` satisfied by `τ` (that is, `match l with | CnfLit.pos u => τ u = true | CnfLit.neg u => τ u = false`) and a literal in `D ++ [CnfLit.neg v]` satisfied by `τ`, then there exists a literal in `C ++ D` satisfied by `τ`.

```lean
/-- Soundness of the resolution rule: if an assignment satisfies both C ∨ v and D ∨ ¬v, it satisfies C ∨ D. -/
theorem cnf_resolution_soundness {V : Type*} (τ : V → Bool) (v : V)
    (C D : List (CnfLit V))
    (hC : ∃ l ∈ C ++ [CnfLit.pos v], match l with | CnfLit.pos u => τ u = true | CnfLit.neg u => τ u = false)
    (hD : ∃ l ∈ D ++ [CnfLit.neg v], match l with | CnfLit.pos u => τ u = true | CnfLit.neg u => τ u = false) :
    ∃ l ∈ C ++ D, match l with | CnfLit.pos u => τ u = true | CnfLit.neg u => τ u = false := by
  cases hv : τ v
  · rcases hC with ⟨l, hl, hsat⟩
    rw [List.mem_append] at hl
    cases hl with
    | inl hlC =>
      refine ⟨l, List.mem_append_left D hlC, hsat⟩
    | inr hlv =>
      simp only [List.mem_singleton] at hlv
      subst hlv
      dsimp at hsat
      rw [hv] at hsat
      contradiction
  · rcases hD with ⟨l, hl, hsat⟩
    rw [List.mem_append] at hl
    cases hl with
    | inl hlD =>
      refine ⟨l, List.mem_append_right C hlD, hsat⟩
    | inr hlv =>
      simp only [List.mem_singleton] at hlv
      subst hlv
      dsimp at hsat
      rw [hv] at hsat
      contradiction
```

Depends on: `CnfLit`

#### `cnf_satisfiable_of_append`

If the concatenation `f1 ++ f2` of two CNF formulas is satisfiable (`CnfSatisfiable (f1 ++ f2)`), then both `f1` and `f2` are satisfiable (`CnfSatisfiable f1 ∧ CnfSatisfiable f2`).

```lean
/-- If a concatenated CNF formula f1 ++ f2 is satisfiable, then both f1 and f2 are satisfiable. -/
theorem cnf_satisfiable_of_append {V : Type*} {f1 f2 : List (List (CnfLit V))} (h : CnfSatisfiable (f1 ++ f2)) : CnfSatisfiable f1 ∧ CnfSatisfiable f2 := ⟨cnf_satisfiable_subset (List.subset_append_left f1 f2) h, cnf_satisfiable_subset (List.subset_append_right f1 f2) h⟩
```

Depends on: `CnfSatisfiable`, `cnf_satisfiable_subset`, `CnfLit`

## Game Theory & Mathematical Economics

Strategic interaction and the theory of collective decisions: when equilibria exist, what aggregation rules are possible, and what mechanisms can be made incentive-compatible.

### Equilibria in Games

`equilibria`

#### `StrategicGame`

A strategic-form game with player type Player consists of a family of strategy types Strategy i for each player i : Player, and a real-valued payoff function payoff i : (∀ j : Player, Strategy j) → ℝ for each player i : Player.

```lean
/-- A strategic-form (normal-form) game with player type `Player`. -/
structure StrategicGame (Player : Type*) where
  Strategy : Player → Type*
  payoff : (i : Player) → (∀ j, Strategy j) → ℝ
```

#### `is_pure_nash_equilibrium`

In a strategic-form game G with player type Player, a strategy profile s : ∀ i, G.Strategy i is a pure Nash equilibrium if for every player i : Player and every alternative strategy s_i' : G.Strategy i, player i's payoff from unilaterally deviating to s_i' satisfies G.payoff i (Function.update s i s_i') ≤ G.payoff i s.

```lean
/-- Predicate asserting that a pure strategy profile is a Nash equilibrium. -/
def is_pure_nash_equilibrium {Player : Type*} [DecidableEq Player] (G : StrategicGame Player)
    (s : ∀ i, G.Strategy i) : Prop :=
  ∀ (i : Player) (s_i' : G.Strategy i), G.payoff i (Function.update s i s_i') ≤ G.payoff i s
```

Depends on: `StrategicGame`

#### `pure_nash_of_common_payoff_maximizer`

In a strategic-form game G where all players have the same payoff function u (that is, G.payoff i s = u s for every player i and strategy profile s), any strategy profile s that globally maximizes u (that is, u s' ≤ u s for all strategy profiles s') is a pure Nash equilibrium.

```lean
/-- In a common-payoff game, any strategy profile that globally maximizes the common payoff is a pure Nash equilibrium. -/
theorem pure_nash_of_common_payoff_maximizer {Player : Type*} [DecidableEq Player]
    (G : StrategicGame Player) (u : (∀ j, G.Strategy j) → ℝ)
    (h_common : ∀ (i : Player) (s : ∀ j, G.Strategy j), G.payoff i s = u s)
    (s : ∀ i, G.Strategy i)
    (h_max : ∀ s' : ∀ j, G.Strategy j, u s' ≤ u s) :
    is_pure_nash_equilibrium G s := by
  intro i s_i'
  rw [h_common, h_common]
  exact h_max (Function.update s i s_i')
```

Depends on: `StrategicGame`, `is_pure_nash_equilibrium`

#### `not_pure_nash_of_exists_better_response`

In a strategic-form game G, if some player i has an alternative strategy s_i' yielding a strictly higher payoff than at strategy profile s (that is, G.payoff i s < G.payoff i (Function.update s i s_i')), then s is not a pure Nash equilibrium.

```lean
/-- A strategy profile is not a pure Nash equilibrium if some player has a strictly profitable unilateral deviation. -/
theorem not_pure_nash_of_exists_better_response {Player : Type*} [DecidableEq Player]
    (G : StrategicGame Player) (s : ∀ i, G.Strategy i)
    (i : Player) (s_i' : G.Strategy i)
    (h : G.payoff i s < G.payoff i (Function.update s i s_i')) :
    ¬ is_pure_nash_equilibrium G s := fun hnash => not_le_of_gt h (hnash i s_i')
```

Depends on: `StrategicGame`, `is_pure_nash_equilibrium`

### Matching & Market Design

`matching_markets`

#### `MarriageMarket`

A marriage market with types M and W consists of a relation pref_m : M → W → W → Prop representing men's preferences over women, and a relation pref_w : W → M → M → Prop representing women's preferences over men.

```lean
/-- A two-sided marriage market with agent types M and W and preference relations. -/
structure MarriageMarket (M W : Type*) where
  pref_m : M → W → W → Prop
  pref_w : W → M → M → Prop
```

#### `stable_matching_not_pref_of_pref`

In a marriage market market with agent types M and W, if a matching equivalence μ : M ≃ W has no blocking pairs (that is, for all m : M and w : W, ¬ (market.pref_m m w (μ m) ∧ market.pref_w w m (μ.symm w))), and a man m : M strictly prefers woman w : W to his assigned partner μ m under market.pref_m, then woman w does not strictly prefer m to her assigned partner μ.symm w under market.pref_w.

```lean
/-- In a stable matching, if a man prefers another woman to his partner, that woman does not prefer him to hers. -/
theorem stable_matching_not_pref_of_pref {M W : Type*} (market : MarriageMarket M W) (μ : M ≃ W) (h_stable : ∀ (m : M) (w : W), ¬ (market.pref_m m w (μ m) ∧ market.pref_w w m (μ.symm w))) (m : M) (w : W) (h : market.pref_m m w (μ m)) : ¬ market.pref_w w m (μ.symm w) := fun hw => h_stable m w ⟨h, hw⟩
```

Depends on: `MarriageMarket`

#### `stable_matching_of_all_men_top_choice`

In a marriage market market with agent types M and W, if every man m : M is matched under equivalence μ : M ≃ W to a woman μ m such that for all women w : W he does not strictly prefer w to μ m (that is, ∀ (m : M) (w : W), ¬ market.pref_m m w (μ m)), then the matching has no blocking pairs, meaning that for all m : M and w : W, ¬ (market.pref_m m w (μ m) ∧ market.pref_w w m (μ.symm w)).

```lean
/-- A matching in which every man receives his top choice has no blocking pairs. -/
theorem stable_matching_of_all_men_top_choice {M W : Type*} (market : MarriageMarket M W) (μ : M ≃ W) (h_top : ∀ (m : M) (w : W), ¬ market.pref_m m w (μ m)) : ∀ (m : M) (w : W), ¬ (market.pref_m m w (μ m) ∧ market.pref_w w m (μ.symm w)) := by
  intro m w ⟨h1, _⟩
  exact h_top m w h1
```

Depends on: `MarriageMarket`

### Mechanism Design & Auctions

`mechanism_design`

#### `DirectMechanism`

A direct mechanism with player type Player, type spaces Theta i for each player i : Player, and outcome type Outcome, consists of an allocation rule allocation : (∀ i : Player, Theta i) → Outcome and a payment rule payment : Player → (∀ i : Player, Theta i) → ℝ.

```lean
/-- A direct mechanism consists of an allocation rule and a profile of payment rules for each player. -/
structure DirectMechanism (Player : Type*) (Theta : Player → Type*) (Outcome : Type*) where
  allocation : (∀ i, Theta i) → Outcome
  payment : Player → (∀ i, Theta i) → ℝ
```

### Social Choice Theory

`social_choice`

#### `condorcet_winner`

In a profile of preferences P where a finite set of voters V have pairwise preferences over alternatives A, an alternative x : A is a Condorcet winner if for every alternative y ≠ x, the number of voters who strictly prefer x to y is strictly greater than the number of voters who strictly prefer y to x.

```lean
/-- An alternative is a Condorcet winner if it strictly defeats every other alternative in pairwise majority comparison. -/
def condorcet_winner {V A : Type*} [Fintype V]
    (P : V → A → A → Prop) [∀ v, DecidableRel (P v)] (x : A) : Prop := ∀ y : A, y ≠ x →
    (Finset.filter (fun v => P v x y) Finset.univ).card >
    (Finset.filter (fun v => P v y x) Finset.univ).card
```

#### `condorcet_winner_unique`

If x and y are both Condorcet winners under a preference profile P with a finite voter set V, then x = y.

```lean
/-- A Condorcet winner is unique: no two distinct alternatives can both be Condorcet winners. -/
theorem condorcet_winner_unique {V A : Type*} [Fintype V]
    (P : V → A → A → Prop) [∀ v, DecidableRel (P v)] (x y : A)
    (hx : condorcet_winner P x) (hy : condorcet_winner P y) :
    x = y := by
  by_contra hne
  have h1 := hx y (Ne.symm hne)
  have h2 := hy x hne
  omega
```

Depends on: `condorcet_winner`
