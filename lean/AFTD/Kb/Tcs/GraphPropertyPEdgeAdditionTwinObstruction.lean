import AFTD.Prelude
import AFTD.Kb.Tcs.GraphHasPropertyP
import AFTD.Kb.Tcs.GraphPropertyPZeroInverseBlockBound

/-!
# graph_property_p_edge_addition_twin_obstruction

Topic: graphs   Node: 4e05e440f1e0

Provenance: helper lemma. Obstruction for OP-3804, arXiv:2612.24884 Conjecture 2. Adapt the two-class sum in not_figure_eight_graph_has_property_p to a single extra edge and apply the zero-block rank bound.

Let G be a finite simple graph with real vertex weights of sum zero such that the weights of the endpoints of each edge add to zero. Let u and v be distinct vertices both of weight one. If there is a set S of more than two vertices disjoint from {u,v}, each having all its neighbours in {u,v}, then the graph obtained from G by adding the edge {u,v} does not have property (P).
-/

theorem graph_property_p_edge_addition_twin_obstruction
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (c : V → ℝ) (hc : ∑ i, c i = 0)
    (hb : ∀ i j, G.Adj i j → c i + c j = 0)
    (u v : V) (hne : u ≠ v) (hu : c u = 1) (hv : c v = 1)
    (S : Finset V) (hsize : 2 < S.card)
    (hdis : ∀ i ∈ S, i ≠ u ∧ i ≠ v)
    (hN : ∀ i ∈ S, ∀ j, G.Adj i j → j = u ∨ j = v) :
    ¬ graph_has_property_p (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)}) := by
  rintro ⟨A,hs,supp,unit,diag⟩
  have eq := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp unit)
  have sym : (A⁻¹).transpose = A⁻¹ := by rw [Matrix.transpose_nonsing_inv,hs]
  let w := fun i j => A i j * A⁻¹ j i
  have ws (i j : V) : w i j = w j i := by
    have a : A i j = A j i := congrArg (fun M : Matrix V V ℝ => M j i) hs
    have b : A⁻¹ j i = A⁻¹ i j := congrArg (fun M : Matrix V V ℝ => M i j) sym
    simp only [w,a,b]
  have row (i : V) : ∑ j, w i j = 1 := by
    simpa only [w,Matrix.mul_apply,Matrix.one_apply_eq] using
      congrArg (fun M : Matrix V V ℝ => M i i) eq
  have sum : ∑ i, ∑ j, c i * w i j = 0 := by simp_rw [← Finset.mul_sum,row,mul_one]; exact hc
  have both : ∑ i, ∑ j, (c i + c j) * w i j = 0 := by
    simp_rw [add_mul,Finset.sum_add_distrib]
    rw [sum,zero_add,Finset.sum_comm]
    exact (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (c i * ·) (ws j i)).trans sum
  simp only [SimpleGraph.sup_adj,SimpleGraph.fromEdgeSet_adj,Set.mem_singleton_iff,Sym2.eq_iff] at supp
  have pt (i j : V) : (c i + c j) * w i j =
      (if i = u then if j = v then 2 * w u v else 0 else 0) +
      (if i = v then if j = u then 2 * w u v else 0 else 0) := by
    by_cases l : i = u ∧ j = v
    · rcases l with ⟨rfl,rfl⟩
      simp [hne,hu,hv,one_add_one_eq_two]
    by_cases r : i = v ∧ j = u
    · rcases r with ⟨rfl,rfl⟩
      simp [hne.symm,hu,hv,one_add_one_eq_two,ws i j]
    have off : (c i + c j) * w i j = 0 := by
      by_cases e : i = j
      · subst j; simp [w,diag]
      by_cases a : A i j = 0
      · simp [w,a]
      have g := ((supp i j e).mp a).resolve_right (fun h => h.1.elim l r)
      rw [hb i j g,zero_mul]
    rw [off]
    split_ifs <;> simp_all only [not_true_eq_false, and_self, add_zero]
  simp_rw [pt] at both
  simp [Finset.sum_add_distrib] at both
  have w0 : w u v = 0 := by linarith
  have non := (supp u v hne).mpr (.inr ⟨.inl ⟨rfl,rfl⟩,hne⟩)
  have z : A⁻¹ v u = 0 := (mul_eq_zero.mp w0).resolve_left non
  have z' : A⁻¹ u v = 0 :=
    (show A⁻¹ u v = A⁻¹ v u from congrArg (fun M : Matrix V V ℝ => M v u) sym).trans z
  have lim : S.card ≤ ({u,v} : Finset V).card := by
    apply graph_property_p_zero_inverse_block_bound A hs unit diag
    · simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hdis
    · intro i hi j ne hn
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases (supp i j ne).mp hn with g|⟨e,_⟩
      · exact hN i hi j g
      exact e.elim (fun h => .inr h.2) (fun h => .inl h.2)
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro i (rfl|rfl) j (rfl|rfl) <;> first | apply diag | assumption
  simp [hne] at lim
  exact (not_lt.mpr lim) hsize
