import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphWeakOddness
import AFTD.Kb.Tcs.IsEvenFactor
import AFTD.Kb.Tcs.Support

/-!
# weak_oddness_le_card_all_three_add_card_zero

Topic: graphs   Node: 39c62e8a87d5

Provenance: helper lemma. arXiv:2611.32276 (weak oddness to resistance ratios in snarks), proof of Theorem 1: the final counting step (removing the edges coloured 3 leaves an even factor whose only odd components are vertices with all three edges coloured 3 and cycles through a 0-edge). Helper for weak_oddness_le_two_mul_resistance_sub_two.

Let G be a cubic graph on a finite vertex type and c an assignment of colours 0,1,2,3 to the edges (any function Sym2 V → Fin 4) such that every vertex is incident with an odd number of edges coloured 3 (one or three), and no two distinct edges at a vertex share colour 1, nor share colour 2 (repeated colours 0 and 3 are allowed). Then the weak oddness of G is at most the number of vertices all of whose edges are coloured 3 plus the number of edges of G coloured 0.
-/

theorem in1199_card_split {V : Type*} [Fintype V] (P Q : V → Prop) :
    Nat.card {w // P w} = Nat.card {w // P w ∧ Q w} + Nat.card {w // P w ∧ ¬ Q w} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_filter_add_card_filter_not (p := Q) (s := Finset.univ.filter P)]
  simp [Finset.filter_filter]

theorem in1199_even_of_involution {α : Type*} [Fintype α] (σ : α → α)
    (h2 : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) : Even (Fintype.card α) := by
  classical
  let τ : Equiv.Perm α := Function.Involutive.toPerm σ h2
  have hτ : τ ^ 2 ^ 1 = 1 := by
    ext x; show σ (σ x) = x; exact h2 x
  have hmod := Equiv.Perm.card_compl_support_modEq (p := 2) (n := 1) hτ
  have hsupp : τ.supportᶜ = ∅ := by
    ext x; simp only [Finset.mem_compl, Equiv.Perm.mem_support, not_not, Finset.notMem_empty,
      iff_false]; exact hne x
  rw [hsupp, Finset.card_empty] at hmod
  rw [Nat.even_iff]; exact hmod.symm

theorem weak_oddness_le_card_all_three_add_card_zero
    {V : Type*} [Fintype V] (G : SimpleGraph V) (c : Sym2 V → Fin 4)
    (hcub : ∀ v, Nat.card (G.neighborSet v) = 3)
    (hthree : ∀ v, Odd (Nat.card {w // G.Adj v w ∧ c s(v, w) = 3}))
    (hprop : ∀ v w₁ w₂, G.Adj v w₁ → G.Adj v w₂ → w₁ ≠ w₂ → c s(v, w₁) = c s(v, w₂) →
      c s(v, w₁) = 0 ∨ c s(v, w₁) = 3) :
    simple_graph_weak_oddness G ≤
      Nat.card {v // ∀ w, G.Adj v w → c s(v, w) = 3} +
        Nat.card {e // e ∈ G.edgeSet ∧ c e = 0} := by
  classical
  let F : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c s(u, v) ≠ 3
      symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun u h => G.irrefl h.1⟩ }
  have hFadj : ∀ u v, F.Adj u v ↔ G.Adj u v ∧ c s(u, v) ≠ 3 := fun _ _ => Iff.rfl
  -- F-degrees are even
  have hdeg : ∀ v, Even (Nat.card {w // G.Adj v w ∧ ¬ c s(v, w) = 3}) := by
    intro v
    have h1 := in1199_card_split (fun w => G.Adj v w) (fun w => c s(v, w) = 3)
    have h3 : Nat.card {w // G.Adj v w} = 3 := hcub v
    have ho := hthree v
    rw [h3] at h1
    obtain ⟨k, hk⟩ := ho
    refine ⟨1 - k, ?_⟩
    omega
  have hF : is_even_factor G F := by
    refine ⟨fun u v h => h.1, fun v => ?_⟩
    exact hdeg v
  have hle : simple_graph_weak_oddness G ≤ F.oddComponents.ncard :=
    Nat.sInf_le ⟨F, hF, rfl⟩
  refine hle.trans ?_
  -- each odd component contains an all-3 vertex or an endpoint of a 0-edge
  have hclaim : ∀ cc : F.ConnectedComponent, cc ∈ F.oddComponents →
      (∃ v : {v // ∀ w, G.Adj v w → c s(v, w) = 3}, F.connectedComponentMk v.1 = cc) ∨
      (∃ e : {e // e ∈ G.edgeSet ∧ c e = 0}, ∀ x ∈ e.1, F.connectedComponentMk x = cc) := by
    intro cc hodd
    by_contra hno
    push Not at hno
    obtain ⟨hA, hB⟩ := hno
    -- every vertex of cc has a unique colour-1 neighbour
    have hex : ∀ v, F.connectedComponentMk v = cc → ∃ w, G.Adj v w ∧ c s(v, w) = 1 := by
      intro v hv
      have hnot : ¬ ∀ w, G.Adj v w → c s(v, w) = 3 := fun h => hA ⟨v, h⟩ hv
      push Not at hnot
      obtain ⟨w₁, hw₁, hc₁⟩ := hnot
      have hz : ∀ w, G.Adj v w → c s(v, w) ≠ 3 → c s(v, w) ≠ 0 := by
        intro w hw hc h0
        obtain ⟨x, hx1, hx2⟩ := hB ⟨s(v, w), hw, h0⟩
        rcases Sym2.mem_iff.mp hx1 with rfl | rfl
        · exact hx2 hv
        · apply hx2
          rw [← hv]
          exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (show F.Adj v x from ⟨hw, hc⟩)).symm
      have hval : ∀ w, G.Adj v w → c s(v, w) ≠ 3 → c s(v, w) = 1 ∨ c s(v, w) = 2 := by
        intro w hw hc
        have := hz w hw hc
        omega
      rcases hval w₁ hw₁ hc₁ with h | h
      · exact ⟨w₁, hw₁, h⟩
      · -- find a second non-3 neighbour
        have hev := hdeg v
        have hpos : 0 < Nat.card {w // G.Adj v w ∧ ¬ c s(v, w) = 3} :=
          Nat.card_pos_iff.mpr ⟨⟨⟨w₁, hw₁, hc₁⟩⟩, inferInstance⟩
        have h2 : 1 < Nat.card {w // G.Adj v w ∧ ¬ c s(v, w) = 3} := by
          obtain ⟨k, hk⟩ := hev
          omega
        rw [Nat.card_eq_fintype_card] at h2
        obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card h2 ⟨w₁, hw₁, hc₁⟩
        have hyne : y.1 ≠ w₁ := fun h' => hy (Subtype.ext h')
        rcases hval y.1 y.2.1 y.2.2 with h' | h'
        · exact ⟨y.1, y.2.1, h'⟩
        · exfalso
          rcases hprop v y.1 w₁ y.2.1 hw₁ hyne (by rw [h, h']) with h'' | h'' <;>
            rw [h'] at h'' <;> exact absurd h'' (by decide)
    have huniq : ∀ v w₁ w₂, G.Adj v w₁ → c s(v, w₁) = 1 → G.Adj v w₂ → c s(v, w₂) = 1 →
        w₁ = w₂ := by
      intro v w₁ w₂ h₁ c₁ h₂ c₂
      by_contra hne
      rcases hprop v w₁ w₂ h₁ h₂ hne (by rw [c₁, c₂]) with h | h <;> rw [c₁] at h <;>
        exact absurd h (by decide)
    let S := {v // F.connectedComponentMk v = cc}
    have hS : ∀ x : S, ∃ w, G.Adj x.1 w ∧ c s(x.1, w) = 1 := fun x => hex x.1 x.2
    let σ : S → S := fun x =>
      ⟨Classical.choose (hS x), by
        have h := Classical.choose_spec (hS x)
        exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          (show F.Adj x.1 _ from ⟨h.1, by rw [h.2]; decide⟩)).symm.trans x.2⟩
    have hσ : ∀ x : S, G.Adj x.1 (σ x).1 ∧ c s(x.1, (σ x).1) = 1 :=
      fun x => Classical.choose_spec (hS x)
    have h2 : ∀ x, σ (σ x) = x := by
      intro x
      apply Subtype.ext
      have a := hσ x
      have b := hσ (σ x)
      exact huniq _ _ _ b.1 b.2 a.1.symm (by rw [Sym2.eq_swap]; exact a.2)
    have hne : ∀ x, σ x ≠ x := by
      intro x h
      have a := (hσ x).1
      rw [h] at a
      exact G.irrefl a
    have hev := in1199_even_of_involution σ h2 hne
    have hcard : cc.supp.ncard = Fintype.card S := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.subtypeEquivRight (fun v => Iff.rfl))
    have hodd' : Odd cc.supp.ncard := hodd
    rw [hcard] at hodd'
    exact (Nat.not_even_iff_odd.mpr hodd') hev
  -- the injection
  let A := {v // ∀ w, G.Adj v w → c s(v, w) = 3}
  let B := {e // e ∈ G.edgeSet ∧ c e = 0}
  let φ : F.oddComponents → A ⊕ B := fun cc =>
    if h : ∃ v : A, F.connectedComponentMk v.1 = cc.1 then Sum.inl (Classical.choose h)
    else Sum.inr (Classical.choose ((hclaim cc.1 cc.2).resolve_left h))
  have hφ : Function.Injective φ := by
    intro c₁ c₂ heq
    apply Subtype.ext
    simp only [φ] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have e := Sum.inl_injective heq
      rw [← Classical.choose_spec h₁, ← Classical.choose_spec h₂, e]
    · have e := Sum.inr_injective heq
      have s₁ := Classical.choose_spec ((hclaim c₁.1 c₁.2).resolve_left h₁)
      have s₂ := Classical.choose_spec ((hclaim c₂.1 c₂.2).resolve_left h₂)
      rw [e] at s₁
      set e₀ := Classical.choose ((hclaim c₂.1 c₂.2).resolve_left h₂)
      have hm : e₀.1.out.1 ∈ e₀.1 := Sym2.out_fst_mem _
      rw [← s₁ _ hm, ← s₂ _ hm]
  have hcardle := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_sum] at hcardle
  rw [← Nat.card_coe_set_eq]
  exact hcardle
