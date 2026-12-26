import AFTD.Prelude

/-!
# quadratic_potential_at_weights_eq

Topic: graphs   Node: e6281aefab98

Provenance: helper lemma. arXiv:2612.41282, Section 2

For a finite simple graph $G$ and any $k \in \mathbb{N}$, let $r = k + 1$ and $p(v) = \frac{r}{\deg(v) + r}$. Then $\sum_{v} (2 p(v) - p(v)^2) - \frac{2}{r} \sum_{uv \in E(G)} p(u) p(v) = \sum_{v} p(v) + \frac{1}{r} \sum_{uv \in E(G)} (p(u) - p(v))^2$.
-/

lemma quadratic_potential_at_weights_eq_sum_edge_add_eq_sum_degree_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : V → ℝ) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v => g u + g v, fun _ _ => add_comm _ _⟩ e =
      ∑ v, (G.degree v : ℝ) * g v := by
  let F : Sym2 V → ℝ := Sym2.lift ⟨fun u v => g u + g v, fun _ _ => add_comm _ _⟩
  have h_dart_sum : ∑ d : G.Dart, F d.edge = 2 * ∑ e ∈ G.edgeFinset, F e := by
    have Hmaps : ∀ d ∈ (Finset.univ : Finset G.Dart), d.edge ∈ G.edgeFinset := by
      intro d _
      rw [SimpleGraph.mem_edgeFinset]
      exact d.edge_mem
    have H := Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.Dart.edge) (s := (Finset.univ : Finset G.Dart))
      (t := G.edgeFinset) Hmaps (fun d => F d.edge)
    rw [← H, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [SimpleGraph.mem_edgeFinset] at he
    have h_eq : ∀ d ∈ Finset.filter (fun d : G.Dart => d.edge = e) Finset.univ, F d.edge = F e := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [hd.2]
    rw [Finset.sum_congr rfl h_eq, Finset.sum_const, nsmul_eq_mul]
    have hcard := G.dart_edge_fiber_card e he
    exact_mod_cast (congrArg (fun n : ℕ => (n : ℝ) * F e) hcard).trans (by ring)
  have h_F_dart : ∀ d : G.Dart, F d.edge = g d.fst + g d.snd := by
    intro d
    change Sym2.lift ⟨fun u v => g u + g v, fun _ _ => add_comm _ _⟩ s(d.fst, d.snd) = g d.fst + g d.snd
    rw [Sym2.lift_mk]
  have h_dart_fst : ∑ d : G.Dart, g d.fst = ∑ v, (G.degree v : ℝ) * g v := by
    have H := Finset.sum_fiberwise_of_maps_to (g := fun (d : G.Dart) => d.fst) (s := Finset.univ) (t := Finset.univ)
      (fun d _ => Finset.mem_univ _) (fun (d : G.Dart) => g d.fst)
    rw [← H]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h_eq : ∀ d ∈ Finset.filter (fun d : G.Dart => d.fst = v) Finset.univ, g d.fst = g v := by
      intro d hd
      rw [Finset.mem_filter] at hd
      rw [hd.2]
    rw [Finset.sum_congr rfl h_eq, Finset.sum_const, nsmul_eq_mul]
    congr 1
    exact_mod_cast G.dart_fst_fiber_card_eq_degree v
  have h_dart_snd : ∑ d : G.Dart, g d.snd = ∑ d : G.Dart, g d.fst := by
    let e : G.Dart ≃ G.Dart :=
      { toFun := SimpleGraph.Dart.symm
        invFun := SimpleGraph.Dart.symm
        left_inv := SimpleGraph.Dart.symm_symm
        right_inv := SimpleGraph.Dart.symm_symm }
    have h := Equiv.sum_comp e (fun d => g d.fst)
    rw [← h]
    refine Finset.sum_congr rfl fun d _ => ?_
    change g d.snd = g (SimpleGraph.Dart.symm d).fst
    rfl
  have h_dart_split : ∑ d : G.Dart, F d.edge = 2 * ∑ v, (G.degree v : ℝ) * g v := by
    calc ∑ d : G.Dart, F d.edge
      _ = ∑ d : G.Dart, (g d.fst + g d.snd) := Finset.sum_congr rfl (fun d _ => h_F_dart d)
      _ = (∑ d : G.Dart, g d.fst) + (∑ d : G.Dart, g d.snd) := Finset.sum_add_distrib
      _ = (∑ d : G.Dart, g d.fst) + (∑ d : G.Dart, g d.fst) := by rw [h_dart_snd]
      _ = 2 * ∑ d : G.Dart, g d.fst := by ring
      _ = 2 * ∑ v, (G.degree v : ℝ) * g v := by rw [h_dart_fst]
  linarith

/-- Algebraic identity evaluating the quadratic potential function at the probability weights. -/
lemma quadratic_potential_at_weights_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    let r : ℝ := (k + 1 : ℝ)
    let p : V → ℝ := fun v => r / (G.degree v + r)
    (∑ v, (2 * p v - (p v)^2)) - (2 / r) * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => p u * p v, fun u v => mul_comm (p u) (p v)⟩ e =
      (∑ v, p v) + (1 / r) * ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (p u - p v)^2, fun u v => by ring⟩ e := by
  intro r p
  have hr : 0 < r := by positivity
  have hr_ne : r ≠ 0 := hr.ne'
  have h_vert : ∀ v : V, p v - (p v)^2 = (G.degree v / r) * (p v)^2 := by
    intro v
    have hden : 0 < (G.degree v : ℝ) + r := by positivity
    have hden_ne : (G.degree v : ℝ) + r ≠ 0 := hden.ne'
    dsimp [p]
    field_simp
    ring
  let S1 := ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => p u * p v, fun u v => mul_comm (p u) (p v)⟩ e
  let S2 := ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v => (p u - p v)^2, fun u v => by ring⟩ e
  have h_edge_comb : ∀ e ∈ G.edgeFinset,
      2 * (Sym2.lift ⟨fun u v => p u * p v, fun u v => mul_comm (p u) (p v)⟩ e) +
      (Sym2.lift ⟨fun u v => (p u - p v)^2, fun u v => by ring⟩ e) =
      Sym2.lift ⟨fun u v => (p u)^2 + (p v)^2, fun _ _ => add_comm _ _⟩ e := by
    intro e _
    induction e using Sym2.ind with
    | h u v =>
      simp only [Sym2.lift_mk]
      ring
  have h_edge_sum : 2 * S1 + S2 =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v => (p u)^2 + (p v)^2, fun _ _ => add_comm _ _⟩ e := by
    change 2 * (∑ e ∈ G.edgeFinset, _) + (∑ e ∈ G.edgeFinset, _) = _
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl h_edge_comb
  have h_degree_sum := quadratic_potential_at_weights_eq_sum_edge_add_eq_sum_degree_mul G (fun v => (p v)^2)
  have h_sum_vert : ∑ v, (p v - (p v)^2) = ∑ v, ((G.degree v : ℝ) / r) * (p v)^2 :=
    Finset.sum_congr rfl (fun v _ => h_vert v)
  have h_div_r : (1 / r) * ∑ e ∈ G.edgeFinset,
      Sym2.lift ⟨fun u v => (p u)^2 + (p v)^2, fun _ _ => add_comm _ _⟩ e =
      ∑ v, ((G.degree v : ℝ) / r) * (p v)^2 := by
    rw [h_degree_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  have h_alg : (∑ v, (2 * p v - (p v)^2)) - (2 / r) * S1 =
      (∑ v, p v) + (1 / r) * S2 ↔
      (∑ v, (2 * p v - (p v)^2)) - (∑ v, p v) = (1 / r) * (2 * S1 + S2) := by
    have H : (1 / r) * (2 * S1 + S2) = (2 / r) * S1 + (1 / r) * S2 := by ring
    rw [H]
    constructor <;> intro h <;> linarith
  rw [h_alg]
  have h_left : (∑ v, (2 * p v - (p v)^2)) - (∑ v, p v) = ∑ v, (p v - (p v)^2) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [h_left, h_sum_vert, ← h_div_r]
  congr 1
  exact h_edge_sum.symm
