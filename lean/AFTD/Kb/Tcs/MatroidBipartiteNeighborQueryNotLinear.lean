import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidBipartiteNeighborQueryLinear
import AFTD.Kb.Tcs.MatroidIndepQueryTreeDepth
import AFTD.Kb.Tcs.MatroidIndepQueryTree
import AFTD.Kb.Tcs.MatroidIndepQueryTreeEval
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# matroid_bipartite_neighbor_query_not_linear

Topic: algorithms   Node: a0b6446dc79a

Provenance: original. Related work: Proposed restriction-model lower bound related to OP-1998 and https://arxiv.org/abs/2611.23624; finite certificate experiments 44194, 44197 and 44199.

There is no constant C for which all finite bipartite graphs admit a deterministic connectedness decision tree using at most C times the number of vertices single-right-vertex neighborhood-intersection queries.
-/

private def rowLeaf {α : Type*} (o : Finset α → Bool) : MatroidIndepQueryTree α → ℕ
  | .leaf _ => 0
  | .query s l r => if o s then 2 * rowLeaf o r + 1 else 2 * rowLeaf o l

private theorem rowLeaf_lt {α : Type*} (o : Finset α → Bool) (t : MatroidIndepQueryTree α) :
    rowLeaf o t < 2 ^ t.depth := by
  induction t with
  | leaf b => simp [rowLeaf, MatroidIndepQueryTree.depth]
  | query s l r hl hr =>
    have h₁ : (2 : ℕ) ^ l.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by decide) (le_max_left ..)
    have h₂ : (2 : ℕ) ^ r.depth ≤ 2 ^ max l.depth r.depth := Nat.pow_le_pow_right (by decide) (le_max_right ..)
    simp only [rowLeaf, MatroidIndepQueryTree.depth, pow_add, pow_one]
    split <;> omega

private theorem rowLeaf_mix {α : Type*} (a b c : Finset α → Bool)
    (hm : ∀ s, c s = a s ∨ c s = b s) (t : MatroidIndepQueryTree α)
    (h : rowLeaf a t = rowLeaf b t) : t.eval c = t.eval a := by
  induction t with
  | leaf _ => rfl
  | query s l r hl hr =>
    rcases hm s with hs | hs <;>
      cases ha : a s <;> cases hb : b s <;>
      simp [rowLeaf, ha, hb] at h <;>
      simp [MatroidIndepQueryTree.eval, ha, hb, hs] <;>
      first | apply hl; omega | apply hr; omega | omega

private def rowGraph {m : ℕ} (f : Fin m → Fin m) : SimpleGraph (Fin (m+1) ⊕ Fin m) where
  Adj
    | .inl x, .inr i | .inr i, .inl x => x = 0 ∨ x = (f i).succ
    | _, _ => False
  symm := ⟨by intro a b; cases a <;> cases b <;> simp⟩
  loopless := by constructor; intro a; cases a <;> simp

private theorem rowGraph_connected {m : ℕ} (f : Fin m → Fin m) :
    (rowGraph f).Connected ↔ Function.Surjective f := by
  constructor
  · intro h y
    have hn := (h (.inl y.succ) (.inl 0)).nonempty_neighborSet_left (by simp)
    obtain ⟨v, hv⟩ := hn
    cases v with
    | inl _ => exact False.elim hv
    | inr i =>
      change y.succ = 0 ∨ y.succ = (f i).succ at hv
      exact ⟨i, (Fin.succ_inj.mp (hv.resolve_left (Fin.succ_ne_zero y))).symm⟩
  · intro h
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨.inl 0, ?_⟩
    have star (i : Fin m) : (rowGraph f).Adj (.inl 0) (.inr i) := Or.inl rfl
    intro v
    cases v with
    | inr i => exact (star i).reachable
    | inl x =>
      refine Fin.cases SimpleGraph.Reachable.rfl (fun y => ?_) x
      obtain ⟨i, rfl⟩ := h y
      have edge : (rowGraph f).Adj (.inr i) (.inl (f i).succ) := Or.inr rfl
      exact (star i).reachable.trans edge.reachable

private def onlyRow {m : ℕ} (Q : Finset (Fin (m+1) ⊕ Fin m)) (i : Fin m) : Prop :=
  ∀ j : Fin m, Sum.inr j ∈ Q ↔ j = i

private noncomputable def rowOracle {m : ℕ} (f : Fin m → Fin m)
    (Q : Finset (Fin (m+1) ⊕ Fin m)) : Bool := by
  classical
  exact if h : ∃ i, onlyRow Q i then
    decide (Sum.inl 0 ∈ Q ∨ Sum.inl (f h.choose).succ ∈ Q)
  else false

private theorem rowOracle_spec {m : ℕ} (f : Fin m → Fin m)
    (Q : Finset (Fin (m+1) ⊕ Fin m)) :
    rowOracle f Q = true ↔ ∃ e : Fin m, onlyRow Q e ∧
      ∃ b : Fin (m+1), Sum.inl b ∈ Q ∧ (rowGraph f).Adj (.inl b) (.inr e) := by
  classical
  by_cases h : ∃ i, onlyRow Q i
  · simp only [rowOracle, dif_pos h, decide_eq_true_eq]
    constructor
    · intro hx
      refine ⟨h.choose, h.choose_spec, ?_⟩
      rcases hx with h₀ | h₁
      · exact ⟨0, h₀, Or.inl rfl⟩
      · exact ⟨_, h₁, Or.inr rfl⟩
    · rintro ⟨e, he, b, hb, hadj⟩
      have he' : e = h.choose := (h.choose_spec e).mp ((he e).mpr rfl)
      subst e
      rcases hadj with rfl | rfl
      · exact Or.inl hb
      · exact Or.inr hb
  · simp only [rowOracle, dif_neg h, Bool.false_eq_true, false_iff]
    rintro ⟨i, hi, _⟩
    exact h ⟨i, hi⟩

private theorem rowOracle_mix {m : ℕ} (f g : Fin m → Fin m) (i : Fin m)
    (Q : Finset (Fin (m+1) ⊕ Fin m)) :
    rowOracle (Function.update f i (g i)) Q = rowOracle f Q ∨
    rowOracle (Function.update f i (g i)) Q = rowOracle g Q := by
  classical
  by_cases h : ∃ j, onlyRow Q j
  · by_cases hi : h.choose = i
    · right; simp [rowOracle, h, hi]
    · left; simp [rowOracle, h, hi]
  · simp [rowOracle, h]

private theorem rowGraph_count {m : ℕ} (t : MatroidIndepQueryTree (Fin (m+1) ⊕ Fin m))
    (ht : ∀ f : Fin m → Fin m, t.eval (rowOracle f) = true ↔ Function.Surjective f) :
    m.factorial ≤ 2 ^ t.depth := by
  classical
  let code (p : Equiv.Perm (Fin m)) : Fin (2 ^ t.depth) :=
    ⟨rowLeaf (rowOracle p) t, rowLeaf_lt _ _⟩
  have hi : Function.Injective code := by
    intro p q hpq
    have hd : rowLeaf (rowOracle p) t = rowLeaf (rowOracle q) t := congrArg Fin.val hpq
    apply Equiv.ext; intro i
    have hm := rowLeaf_mix _ _ _ (rowOracle_mix p q i) t hd
    have hs := (ht _).mp (hm.trans ((ht p).mpr p.surjective))
    obtain ⟨j, hj⟩ := hs (p i)
    by_cases hji : j = i
    · simpa [hji] using hj.symm
    · have he : p j = p i := by simpa [Function.update_of_ne hji] using hj
      exact (hji (p.injective he)).elim
  simpa [Fintype.card_perm] using Fintype.card_le_of_injective code hi

theorem matroid_bipartite_neighbor_query_not_linear : ¬ matroid_bipartite_neighbor_query_linear := by
  rintro ⟨C, H⟩
  obtain ⟨m, hm⟩ := (Nat.eventually_mul_pow_lt_factorial_sub (2^C) (2^(2*C)) 0).exists
  simp only [Nat.sub_zero] at hm
  obtain ⟨t, hd, ht⟩ := H (m+1) m
  have hcorrect (f : Fin m → Fin m) : t.eval (rowOracle f) = true ↔ Function.Surjective f :=
    (ht (rowGraph f) (rowOracle f) (fun _ _ h => h.elim) (fun _ _ h => h.elim)
      (rowOracle_spec f)).trans (rowGraph_connected f)
  have hle := (rowGraph_count t hcorrect).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
  rw [← pow_mul, ← pow_add] at hm
  have hexp : C * (m + 1 + m) = C + 2*C*m := by ring
  rw [hexp] at hle
  exact (Nat.not_lt_of_ge hle) hm
