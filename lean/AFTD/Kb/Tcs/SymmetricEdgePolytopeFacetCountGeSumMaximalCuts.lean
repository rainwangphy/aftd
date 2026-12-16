import AFTD.Prelude
import AFTD.Kb.Tcs.CutSubgraph
import AFTD.Kb.Tcs.IsInclusionMaximalCut
import AFTD.Kb.Tcs.MaximalCutSubgraphConnected
import AFTD.Kb.Tcs.SymmetricEdgePolytopeFacetCount
import AFTD.Kb.Tcs.TightEdgeGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsLipschitzLabeling
import AFTD.Kb.Tcs.FacetLabelingSetoid
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsFacetLabeling
import AFTD.Kb.Tcs.IsGraphCut

/-!
# symmetric_edge_polytope_facet_count_ge_sum_maximal_cuts

Topic: combinatorics   Node: 1b328777fe48

Provenance: formalization of a published result. Source: arXiv:2612.21463, Lemma 2.2

Let G be a finite simple connected graph on n ≥ 2 vertices, let {δ(A₁), ..., δ(Aₛ)} be the set of inclusion-maximal cuts of G, and let a_i = c(G[A_i]) and b_i = c(G[V(G) \ A_i]) be the number of connected components of the induced subgraphs. Then the facet number F(G) of the symmetric edge polytope satisfies F(G) ≥ ∑_{i=1}^s (2^(a_i) + 2^(b_i) - 2).
-/

noncomputable def sepfsc_lab {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) : V → ℤ := by
  classical
  exact fun v =>
    if hv : v ∈ S then
      if α (SimpleGraph.connectedComponentMk (G.induce S) ⟨v, hv⟩) then (1 : ℤ) else (-1 : ℤ)
    else 0

lemma sepfsc_val_out {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) {v : V} (hv : v ∉ S) :
    sepfsc_lab G S α v = 0 := by
  classical
  simp [sepfsc_lab, hv]

lemma sepfsc_val_mem {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) {v : V} (hv : v ∈ S) :
    sepfsc_lab G S α v = 1 ∨ sepfsc_lab G S α v = -1 := by
  classical
  simp only [sepfsc_lab, dif_pos hv]
  split <;> simp

lemma sepfsc_rep {V : Type*} (G : SimpleGraph V) (S : Set V)
    (q : (G.induce S).ConnectedComponent) :
    ∃ x : S, SimpleGraph.connectedComponentMk (G.induce S) x = q :=
  Quot.exists_rep q

lemma sepfsc_lab_on_mem {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) {v : V} (hv : v ∈ S) :
    sepfsc_lab G S α v =
      if α (SimpleGraph.connectedComponentMk (G.induce S) ⟨v, hv⟩) then (1 : ℤ) else (-1 : ℤ) := by
  classical
  simp [sepfsc_lab, dif_pos hv]

lemma sepfsc_bool_both {α : Type*} {g : α → Bool}
    (h : ¬ ∃ b : Bool, ∀ a, g a = b) :
    (∃ a, g a = true) ∧ (∃ a, g a = false) := by
  constructor
  · by_contra hno
    have hg : ∀ a, g a = false := by
      intro a
      cases hv : g a with
      | false => rfl
      | true => exact absurd ⟨a, hv⟩ hno
    exact h ⟨false, hg⟩
  · by_contra hno
    have hg : ∀ a, g a = true := by
      intro a
      cases hv : g a with
      | false => exact absurd ⟨a, hv⟩ hno
      | true => rfl
    exact h ⟨true, hg⟩

lemma sepfsc_lab_both_vals {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool)
    (hα : ¬ ∃ b : Bool, ∀ q, α q = b) :
    (∃ v ∈ S, sepfsc_lab G S α v = 1) ∧ (∃ v ∈ S, sepfsc_lab G S α v = -1) := by
  classical
  have hb := sepfsc_bool_both hα
  constructor
  · obtain ⟨q, hq⟩ := hb.1
    obtain ⟨x, hx⟩ := sepfsc_rep G S q
    refine ⟨x.1, x.2, ?_⟩
    rw [sepfsc_lab_on_mem G S α x.2, hx, hq]; simp
  · obtain ⟨q, hq⟩ := hb.2
    obtain ⟨x, hx⟩ := sepfsc_rep G S q
    refine ⟨x.1, x.2, ?_⟩
    rw [sepfsc_lab_on_mem G S α x.2, hx, hq]; simp

lemma sepfsc_bool_eq_of_lab_eq {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α α' : (G.induce S).ConnectedComponent → Bool)
    (h : ∀ v ∈ S, sepfsc_lab G S α v = sepfsc_lab G S α' v) : α = α' := by
  classical
  funext q
  obtain ⟨x, hx⟩ := sepfsc_rep G S q
  have h1 := h x.1 x.2
  rw [sepfsc_lab_on_mem G S α x.2, sepfsc_lab_on_mem G S α' x.2] at h1
  rw [hx] at h1
  cases ha : α q <;> cases ha' : α' q <;> simp_all

lemma sepfsc_cut_compl {V : Type*} (G : SimpleGraph V) (S : Set V) :
    cut_subgraph G Sᶜ = cut_subgraph G S := by
  classical
  apply SimpleGraph.ext
  funext u v
  apply propext
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;>
    simp [cut_subgraph, hu, hv]

lemma sepfsc_lab_tight {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) :
    tight_edge_graph G (sepfsc_lab G S α) = cut_subgraph G S := by
  classical
  apply SimpleGraph.ext
  funext u v
  apply propext
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v
  · have hadjI : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := SimpleGraph.induce_adj.mpr hadj
    have hcomp : SimpleGraph.connectedComponentMk (G.induce S) ⟨u, hu⟩ =
        SimpleGraph.connectedComponentMk (G.induce S) ⟨v, hv⟩ :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadjI)
    simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab, hcomp]
  · simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab]
  · simp only [tight_edge_graph, cut_subgraph, hadj, true_and, sepfsc_lab,
      dif_pos hu, dif_neg hv]
    split <;> simp_all
  · simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab]
  · simp only [tight_edge_graph, cut_subgraph, hadj, true_and, sepfsc_lab,
      dif_neg hu, dif_pos hv]
    split <;> simp_all
  · simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab]
  · simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab]
  · simp [tight_edge_graph, cut_subgraph, hu, hv, hadj, sepfsc_lab]

lemma sepfsc_lab_lipschitz {V : Type*} (G : SimpleGraph V) (S : Set V)
    (α : (G.induce S).ConnectedComponent → Bool) :
    is_lipschitz_labeling G (sepfsc_lab G S α) := by
  classical
  intro u v hadj
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
  · have hadjI : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := SimpleGraph.induce_adj.mpr hadj
    have hcomp : SimpleGraph.connectedComponentMk (G.induce S) ⟨u, hu⟩ =
        SimpleGraph.connectedComponentMk (G.induce S) ⟨v, hv⟩ :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hadjI)
    simp [sepfsc_lab, hu, hv, hcomp]
  · simp only [sepfsc_lab, dif_pos hu, dif_neg hv]
    split <;> simp_all
  · simp only [sepfsc_lab, dif_neg hu, dif_pos hv]
    split <;> simp_all
  · simp [sepfsc_lab, hu, hv]

lemma sepfsc_lab_is_facet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S : Set V) (α : (G.induce S).ConnectedComponent → Bool)
    (hmax : is_inclusion_maximal_cut G (cut_subgraph G S).edgeSet) :
    is_facet_labeling G (sepfsc_lab G S α) := by
  constructor
  · exact sepfsc_lab_lipschitz G S α
  · rw [sepfsc_lab_tight]
    exact maximal_cut_subgraph_connected G hconn hn S hmax

lemma sepfsc_tight_of_add_const {V : Type*} (G : SimpleGraph V)
    {f g : V → ℤ} (c : ℤ) (h : ∀ v, f v = g v + c) :
    tight_edge_graph G f = tight_edge_graph G g := by
  apply SimpleGraph.ext
  funext u v
  apply propext
  have hdiff : f u - f v = g u - g v := by rw [h u, h v]; ring
  simp [tight_edge_graph, hdiff]

lemma sepfsc_shift_facet {V : Type*} (G : SimpleGraph V) {f : V → ℤ}
    (hf : is_facet_labeling G f) (c : ℤ) :
    is_facet_labeling G (fun v => f v + c) := by
  constructor
  · intro u v hadj
    have h1 := hf.1 hadj
    have hdiff : (f u + c) - (f v + c) = f u - f v := by ring
    rw [hdiff]; exact h1
  · have htg : tight_edge_graph G (fun v => f v + c) = tight_edge_graph G f := by
      apply SimpleGraph.ext; funext u v; apply propext
      simp only [tight_edge_graph]
      have hdiff : (f u + c) - (f v + c) = f u - f v := by ring
      rw [hdiff]
    rw [htg]; exact hf.2

lemma sepfsc_sides_nonempty {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S : Set V) (hmax : is_inclusion_maximal_cut G (cut_subgraph G S).edgeSet) :
    (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) := by
  classical
  have hNontriv : Nontrivial V := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    have hle : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hs
    omega
  have hEdgeNonempty : ((cut_subgraph G S).edgeSet).Nonempty := by
    by_contra hne
    have hCempty : (cut_subgraph G S).edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    obtain ⟨a⟩ := hconn.nonempty
    obtain ⟨b, hab⟩ := hconn.preconnected.exists_adj_of_nontrivial a
    have hcutAdj : (cut_subgraph G {a}).Adj a b := ⟨hab, Or.inl ⟨by simp, by simp [hab.ne']⟩⟩
    have hC'mem : s(a, b) ∈ (cut_subgraph G {a}).edgeSet :=
      (SimpleGraph.mem_edgeSet _).mpr hcutAdj
    have hcut' : is_graph_cut G (cut_subgraph G {a}).edgeSet := ⟨{a}, rfl⟩
    have hsub : (cut_subgraph G S).edgeSet ⊆ (cut_subgraph G {a}).edgeSet := by
      rw [hCempty]; exact Set.empty_subset _
    have hEq := hmax.2 _ hcut' hsub
    have hmem : s(a, b) ∈ (cut_subgraph G S).edgeSet := by rw [← hEq]; exact hC'mem
    rw [hCempty] at hmem
    exact hmem
  rcases hEdgeNonempty with ⟨e, he⟩
  revert he
  refine Sym2.ind ?_ e
  intro x y he
  have hadj : (cut_subgraph G S).Adj x y := (SimpleGraph.mem_edgeSet _).mp he
  change G.Adj x y ∧ (x ∈ S ∧ y ∉ S ∨ x ∉ S ∧ y ∈ S) at hadj
  rcases hadj.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  · exact ⟨⟨y, hy⟩, ⟨x, hx⟩⟩

lemma sepfsc_finite_cc {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    Finite (G.induce S).ConnectedComponent :=
  Finite.of_surjective (SimpleGraph.connectedComponentMk (G.induce S))
    (fun q => sepfsc_rep G S q)

instance sepfsc_inst_cc_finite {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    Finite (G.induce S).ConnectedComponent := sepfsc_finite_cc G S

lemma sepfsc_walk_abs_le {V : Type*} {G : SimpleGraph V} {f : V → ℤ}
    (hf : is_lipschitz_labeling G f) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    have h1 : |f a - f b| ≤ 1 := hf hadj
    have h2 : |f a - f c| ≤ |f a - f b| + |f b - f c| := abs_sub_le _ _ _
    have h3 : ((SimpleGraph.Walk.cons hadj q).length : ℤ) = (q.length : ℤ) + 1 := by
      rw [SimpleGraph.Walk.length_cons]; push_cast; ring
    linarith

lemma sepfsc_abs_le {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected)
    {f : V → ℤ} (hf : is_lipschitz_labeling G f) (v₀ v : V) :
    |f v - f v₀| ≤ (Fintype.card V : ℤ) := by
  obtain ⟨p, hp⟩ := (hconn.preconnected v v₀).exists_isPath
  have h1 := sepfsc_walk_abs_le hf p
  have h2 : p.length < Fintype.card V := hp.length_lt
  have h3 : (p.length : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast Nat.le_of_lt h2
  linarith

lemma sepfsc_nat_card_bool : Nat.card Bool = 2 := by
  rw [Nat.card_eq_fintype_card]; simp

lemma sepfsc_nat_card_nonconst_bool {α : Type*} [Finite α] :
    Nat.card {g : α → Bool // ¬ ∃ b : Bool, ∀ c, g c = b} = 2 ^ Nat.card α - 2 := by
  classical
  haveI : Fintype α := Fintype.ofFinite α
  rcases isEmpty_or_nonempty α with hα | hα
  · have hempty : IsEmpty {g : α → Bool // ¬ ∃ b : Bool, ∀ c, g c = b} :=
      ⟨fun g => g.2 ⟨true, fun c => (hα.false c).elim⟩⟩
    have hc0 : Nat.card α = 0 := Nat.card_eq_zero.mpr (Or.inl hα)
    have hc1 : Nat.card {g : α → Bool // ¬ ∃ b : Bool, ∀ c, g c = b} = 0 :=
      Nat.card_eq_zero.mpr (Or.inl hempty)
    rw [hc1, hc0]; simp
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let P : (α → Bool) → Prop := fun g => ∃ b : Bool, ∀ c, g c = b
    let C := {g : α → Bool // P g}
    have hCardC : Fintype.card C = 2 := by
      let e : Bool ≃ C :=
      { toFun := fun b => ⟨fun _ => b, ⟨b, fun _ => rfl⟩⟩
        invFun := fun g => Classical.choose g.2
        left_inv := by
          intro b
          have h := Classical.choose_spec
            (show ∃ b' : Bool, ∀ c : α, (fun _ : α => b) c = b' from ⟨b, fun _ => rfl⟩)
          exact (h (Classical.arbitrary α)).symm
        right_inv := by
          intro g
          apply Subtype.ext
          funext c
          exact (Classical.choose_spec g.2 c).symm }
      calc
        Fintype.card C = Fintype.card Bool := (Fintype.card_congr e).symm
        _ = 2 := Fintype.card_bool
    have h := Fintype.card_subtype_compl (α := α → Bool) (p := P)
    calc
      Fintype.card {g : α → Bool // ¬ ∃ b : Bool, ∀ c, g c = b}
          = Fintype.card (α → Bool) - Fintype.card C := h
      _ = 2 ^ Fintype.card α - 2 := by
        rw [Fintype.card_fun, Fintype.card_bool, hCardC]

lemma sepfsc_cc_card_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V)
    (h : S.Nonempty) : 1 ≤ Nat.card (G.induce S).ConnectedComponent := by
  haveI := sepfsc_finite_cc G S
  obtain ⟨x, hx⟩ := h
  haveI : Nonempty (G.induce S).ConnectedComponent :=
    ⟨SimpleGraph.connectedComponentMk (G.induce S) ⟨x, hx⟩⟩
  have := Nat.card_pos (α := (G.induce S).ConnectedComponent)
  omega

abbrev sepfsc_NC {V : Type*} (G : SimpleGraph V) (S : Set V) : Type _ :=
  {α : (G.induce S).ConnectedComponent → Bool // ¬ ∃ b : Bool, ∀ q, α q = b}

abbrev sepfsc_Idx {V : Type*} (G : SimpleGraph V) (S : Set V) : Type _ :=
  ((G.induce S).ConnectedComponent → Bool) ⊕ sepfsc_NC G Sᶜ

instance sepfsc_inst_Idx_finite {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    Finite (sepfsc_Idx G S) := by
  haveI h1 : Finite (G.induce S).ConnectedComponent := sepfsc_inst_cc_finite G S
  haveI h2 : Finite (G.induce Sᶜ).ConnectedComponent := sepfsc_inst_cc_finite G Sᶜ
  exact inferInstance

noncomputable def sepfsc_idxLabel {V : Type*} (G : SimpleGraph V) (S : Set V) :
    sepfsc_Idx G S → (V → ℤ)
  | Sum.inl γ => sepfsc_lab G S γ
  | Sum.inr β => sepfsc_lab G Sᶜ β.1

lemma sepfsc_idxLabel_tight {V : Type*} (G : SimpleGraph V) (S : Set V)
    (d : sepfsc_Idx G S) :
    tight_edge_graph G (sepfsc_idxLabel G S d) = cut_subgraph G S := by
  rcases d with γ | β
  · exact sepfsc_lab_tight G S γ
  · exact (sepfsc_lab_tight G Sᶜ β.1).trans (sepfsc_cut_compl G S)

lemma sepfsc_idxLabel_is_facet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (S : Set V) (hmax : is_inclusion_maximal_cut G (cut_subgraph G S).edgeSet)
    (d : sepfsc_Idx G S) :
    is_facet_labeling G (sepfsc_idxLabel G S d) := by
  rcases d with γ | β
  · exact sepfsc_lab_is_facet G hconn hn S γ hmax
  · have hmax' : is_inclusion_maximal_cut G (cut_subgraph G Sᶜ).edgeSet := by
      rwa [sepfsc_cut_compl]
    exact sepfsc_lab_is_facet G hconn hn Sᶜ β.1 hmax'

lemma sepfsc_idxLabel_inj {V : Type*} (G : SimpleGraph V) (S : Set V)
    (hS : S.Nonempty) (hS' : Sᶜ.Nonempty)
    {d d' : sepfsc_Idx G S}
    (h : ∃ c : ℤ, ∀ v, sepfsc_idxLabel G S d v = sepfsc_idxLabel G S d' v + c) :
    d = d' := by
  classical
  obtain ⟨c, hc⟩ := h
  obtain ⟨y, hy⟩ := hS'
  obtain ⟨x, hx⟩ := hS
  have hxc : x ∉ Sᶜ := by simpa using hx
  rcases d with γ | β <;> rcases d' with γ' | β'
  · have hcy : (0 : ℤ) = 0 + c := by
      have e := hc y
      simp only [sepfsc_idxLabel] at e
      rw [sepfsc_val_out G S γ hy, sepfsc_val_out G S γ' hy] at e; exact e
    have hzero : c = 0 := by omega
    have hγ : γ = γ' := by
      refine sepfsc_bool_eq_of_lab_eq G S γ γ' (fun v hv => ?_)
      have e := hc v
      simp only [sepfsc_idxLabel] at e
      rw [hzero, add_zero] at e
      exact e
    rw [hγ]
  · obtain ⟨v1, hv1, e1⟩ := (sepfsc_lab_both_vals G Sᶜ β'.1 β'.2).1
    obtain ⟨v2, hv2, e2⟩ := (sepfsc_lab_both_vals G Sᶜ β'.1 β'.2).2
    have h1 := hc v1
    have h2 := hc v2
    simp only [sepfsc_idxLabel] at h1 h2
    rw [sepfsc_val_out G S γ hv1, e1] at h1
    rw [sepfsc_val_out G S γ hv2, e2] at h2
    omega
  · obtain ⟨v1, hv1, e1⟩ := (sepfsc_lab_both_vals G Sᶜ β.1 β.2).1
    obtain ⟨v2, hv2, e2⟩ := (sepfsc_lab_both_vals G Sᶜ β.1 β.2).2
    have h1 := hc v1
    have h2 := hc v2
    simp only [sepfsc_idxLabel] at h1 h2
    rw [e1, sepfsc_val_out G S γ' hv1] at h1
    rw [e2, sepfsc_val_out G S γ' hv2] at h2
    omega
  · have hcy : (0 : ℤ) = 0 + c := by
      have e := hc x
      simp only [sepfsc_idxLabel] at e
      rw [sepfsc_val_out G Sᶜ β.1 hxc, sepfsc_val_out G Sᶜ β'.1 hxc] at e; exact e
    have hzero : c = 0 := by omega
    have hβ : β.1 = β'.1 := by
      refine sepfsc_bool_eq_of_lab_eq G Sᶜ β.1 β'.1 (fun v hv => ?_)
      have e := hc v
      simp only [sepfsc_idxLabel] at e
      rw [hzero, add_zero] at e
      exact e
    rw [Subtype.ext hβ]

lemma sepfsc_finite_quotient {V : Type*} [Fintype V] (G : SimpleGraph V) (hconn : G.Connected) :
    Finite (Quotient (facet_labeling_setoid G)) := by
  classical
  obtain ⟨v₀⟩ := hconn.nonempty
  let n : ℤ := (Fintype.card V : ℤ)
  let Bset : Set ℤ := Set.Icc (-n) n
  have hBfin : Bset.Finite := Set.finite_Icc (-n) n
  haveI : Finite Bset := hBfin.to_subtype
  let D := {g : V → ℤ // is_facet_labeling G g ∧ ∀ v, |g v| ≤ n}
  have hDfin : Finite D := by
    have hinj : Function.Injective
        (fun g : D => fun v : V => (⟨g.1 v, by
          have h := g.2.2 v
          exact abs_le.mp h⟩ : Bset)) := by
      intro a b hab
      apply Subtype.ext
      funext v
      exact congrArg Subtype.val (congrFun hab v)
    exact Finite.of_injective _ hinj
  haveI : Finite D := hDfin
  refine Finite.of_surjective
    (fun g : D => (Quotient.mk (facet_labeling_setoid G) ⟨g.1, g.2.1⟩ :
      Quotient (facet_labeling_setoid G))) ?_
  intro q
  obtain ⟨a, ha⟩ := Quotient.exists_rep q
  obtain ⟨f, hf⟩ := a
  refine ⟨⟨fun v => f v + -(f v₀), sepfsc_shift_facet G hf (-(f v₀)), fun v => ?_⟩, ?_⟩
  · have h := sepfsc_abs_le G hconn hf.1 v₀ v
    have heq : f v + -(f v₀) = f v - f v₀ := by ring
    show |f v + -(f v₀)| ≤ n
    rw [heq]
    exact h
  · rw [← ha]
    exact Quotient.sound ⟨-(f v₀), fun v => by simp⟩

lemma sepfsc_idx_card {V : Type*} [Fintype V] (G : SimpleGraph V) (S : Set V) :
    Nat.card (sepfsc_Idx G S) =
      2 ^ Nat.card (G.induce S).ConnectedComponent
        + (2 ^ Nat.card (G.induce Sᶜ).ConnectedComponent - 2) := by
  haveI h1 : Finite (G.induce S).ConnectedComponent := sepfsc_inst_cc_finite G S
  haveI h2 : Finite (G.induce Sᶜ).ConnectedComponent := sepfsc_inst_cc_finite G Sᶜ
  rw [Nat.card_sum, Nat.card_fun, sepfsc_nat_card_bool, sepfsc_nat_card_nonconst_bool]

/-- The facet number F(G) of the symmetric edge polytope is at least the sum over all inclusion-maximal cuts δ(A_i) of 2^(c(G[A_i])) + 2^(c(G[V \ A_i])) - 2. -/
theorem symmetric_edge_polytope_facet_count_ge_sum_maximal_cuts
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (s : ℕ) (A : Fin s → Set V)
    (h_cuts : ∀ C : Set (Sym2 V), is_inclusion_maximal_cut G C ↔ ∃ i : Fin s, C = (cut_subgraph G (A i)).edgeSet)
    (h_inj : ∀ i j : Fin s, (cut_subgraph G (A i)).edgeSet = (cut_subgraph G (A j)).edgeSet → i = j) :
    symmetric_edge_polytope_facet_count G ≥
      ∑ i : Fin s, (2 ^ Nat.card (G.induce (A i)).ConnectedComponent +
                    2 ^ Nat.card (G.induce (A i)ᶜ).ConnectedComponent - 2) := by
  classical
  haveI hfinQ : Finite (Quotient (facet_labeling_setoid G)) := sepfsc_finite_quotient G hconn
  have hmax : ∀ i : Fin s, is_inclusion_maximal_cut G (cut_subgraph G (A i)).edgeSet :=
    fun i => (h_cuts _).mpr ⟨i, rfl⟩
  have hsides : ∀ i : Fin s, (A i).Nonempty ∧ (A i)ᶜ.Nonempty := by
    intro i
    have h := sepfsc_sides_nonempty G hconn hn (A i) (hmax i)
    exact ⟨h.1, by obtain ⟨x, hx⟩ := h.2; exact ⟨x, by simpa using hx⟩⟩
  have hpos : ∀ i : Fin s,
      1 ≤ Nat.card (G.induce (A i)).ConnectedComponent ∧
      1 ≤ Nat.card (G.induce (A i)ᶜ).ConnectedComponent :=
    fun i => ⟨sepfsc_cc_card_pos G (A i) (hsides i).1,
              sepfsc_cc_card_pos G (A i)ᶜ (hsides i).2⟩
  haveI hIdxFin : ∀ i : Fin s, Finite (sepfsc_Idx G (A i)) := fun i => sepfsc_inst_Idx_finite G (A i)
  haveI hSigFin : Finite (Σ i : Fin s, sepfsc_Idx G (A i)) := inferInstance
  have hΦinj : Function.Injective
      (fun p : (Σ i : Fin s, sepfsc_Idx G (A i)) =>
        (Quotient.mk (facet_labeling_setoid G)
          ⟨sepfsc_idxLabel G (A p.1) p.2,
            sepfsc_idxLabel_is_facet G hconn hn (A p.1) (hmax p.1) p.2⟩ :
            Quotient (facet_labeling_setoid G))) := by
    rintro ⟨i, d⟩ ⟨j, d'⟩ hp
    have hrel : (facet_labeling_setoid G).r
        ⟨sepfsc_idxLabel G (A i) d,
          sepfsc_idxLabel_is_facet G hconn hn (A i) (hmax i) d⟩
        ⟨sepfsc_idxLabel G (A j) d',
          sepfsc_idxLabel_is_facet G hconn hn (A j) (hmax j) d'⟩ := by
      simpa using Quotient.exact hp
    obtain ⟨c, hc⟩ := hrel
    have hc' : ∃ c : ℤ, ∀ v, sepfsc_idxLabel G (A i) d v = sepfsc_idxLabel G (A j) d' v + c :=
      ⟨c, fun v => by simpa using hc v⟩
    obtain ⟨c1, hc1⟩ := hc'
    have htight : cut_subgraph G (A i) = cut_subgraph G (A j) := by
      rw [← sepfsc_idxLabel_tight G (A i) d, ← sepfsc_idxLabel_tight G (A j) d']
      exact sepfsc_tight_of_add_const G c1 hc1
    have hie : (cut_subgraph G (A i)).edgeSet = (cut_subgraph G (A j)).edgeSet := by rw [htight]
    have hij : i = j := h_inj i j hie
    cases hij
    have hdd : d = d' :=
      sepfsc_idxLabel_inj G (A i) (hsides i).1 (hsides i).2 ⟨c1, hc1⟩
    exact congrArg (Sigma.mk i) hdd
  rw [symmetric_edge_polytope_facet_count]
  calc
    (∑ i : Fin s, (2 ^ Nat.card (G.induce (A i)).ConnectedComponent +
        2 ^ Nat.card (G.induce (A i)ᶜ).ConnectedComponent - 2))
        = ∑ i : Fin s, Nat.card (sepfsc_Idx G (A i)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [sepfsc_idx_card G (A i)]
          have h2 : 2 ≤ 2 ^ Nat.card (G.induce (A i)ᶜ).ConnectedComponent := by
            calc (2 : ℕ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ Nat.card (G.induce (A i)ᶜ).ConnectedComponent :=
                  Nat.pow_le_pow_right (by norm_num) (hpos i).2
          exact Nat.add_sub_assoc h2 _
    _ = Nat.card (Σ i : Fin s, sepfsc_Idx G (A i)) :=
        (Nat.card_sigma (α := Fin s) (β := fun i => sepfsc_Idx G (A i))).symm
    _ ≤ Nat.card (Quotient (facet_labeling_setoid G)) :=
        Nat.card_le_card_of_injective _ hΦinj
