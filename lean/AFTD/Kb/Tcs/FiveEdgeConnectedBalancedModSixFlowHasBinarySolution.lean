import AFTD.Prelude
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.Supp

/-!
# five_edge_connected_balanced_mod_six_flow_has_binary_solution

Topic: graphs   Node: 73ba91b03af8

Provenance: helper lemma. step towards five_edge_connected_balanced_mod_six_flow_congruent_six_flow_lift

Every finite 5-edge-connected bidirected multigraph with a balanced nowhere-zero Z/6Z-flow f (with 1 ≤ f e ≤ 5) admits a binary edge assignment x : E → {0, 1} such that net_flow f v = 6 * net_flow x v for every vertex v.
-/

set_option linter.unusedSectionVars false

/-- number of core nodes of the gadget at `v` -/
def in1734_k {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) (v : V) : ℕ :=
  ((∑ e : E, ((if src e = v then (if srcOut e then 6 - f e else f e) else 0)
    + (if tgt e = v then (if tgtOut e then 6 - f e else f e) else 0))) / 6).toNat

theorem in1734_k_spec {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    (6 : ℤ) * (in1734_k src tgt srcOut tgtOut f v : ℤ) =
      ∑ e : E, ((if src e = v then (if srcOut e then 6 - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then 6 - f e else f e) else 0)) := by
  set T := ∑ e : E, ((if src e = v then (if srcOut e then 6 - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then 6 - f e else f e) else 0)) with hT
  have h0 : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro e _
    have := hf e
    split_ifs <;> omega
  have h6 : (6 : ℤ) ∣ T := by
    have : T = 6 * (∑ e : E, ((if src e = v then (if srcOut e then (1 : ℤ) else 0) else 0)
        + (if tgt e = v then (if tgtOut e then (1 : ℤ) else 0) else 0)))
        - bidirected_multigraph_net_flow src tgt srcOut tgtOut f v := by
      rw [hT, bidirected_multigraph_net_flow, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) (hflow v)
  unfold in1734_k
  rw [← hT, Int.toNat_of_nonneg (Int.ediv_nonneg h0 (by norm_num)), Int.mul_ediv_cancel' h6]

/-- weight of the core side of a half-edge: `1 - f/6` at an outward end, `f/6` at an inward end -/
def in1734_w (o : Bool) (fe : ℤ) : ℚ := if o then 1 - (fe : ℚ) / 6 else (fe : ℚ) / 6

/-- gadget nodes: one primary node per edge, one secondary node per negative edge
(`srcOut e = tgtOut e`), and `in1734_k v` core nodes per vertex -/
abbrev in1734_Node {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :=
  E ⊕ {e : E // srcOut e = tgtOut e} ⊕ (Σ v : V, Fin (in1734_k src tgt srcOut tgtOut f v))

/-- core weight of the primary node of `e` towards the cores of `v` (before dividing by `k v`) -/
def in1734_A {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) (e : E) (v : V) : ℚ :=
  (if src e = v then in1734_w (srcOut e) (f e) else 0)
    + (if srcOut e = tgtOut e then 0 else if tgt e = v then in1734_w (tgtOut e) (f e) else 0)

open Classical in
/-- the fractional perfect matching of the gadget -/
noncomputable def in1734_y {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :
    in1734_Node src tgt srcOut tgtOut f → in1734_Node src tgt srcOut tgtOut f → ℚ
  | .inl e, .inr (.inl q) => if q.1 = e then 1 - in1734_w (srcOut e) (f e) else 0
  | .inr (.inl q), .inl e => if q.1 = e then 1 - in1734_w (srcOut e) (f e) else 0
  | .inl e, .inr (.inr c) =>
      in1734_A src tgt srcOut tgtOut f e c.1 / (in1734_k src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inr c), .inl e =>
      in1734_A src tgt srcOut tgtOut f e c.1 / (in1734_k src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inl q), .inr (.inr c) =>
      (if tgt q.1 = c.1 then in1734_w (tgtOut q.1) (f q.1) else 0)
        / (in1734_k src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inr c), .inr (.inl q) =>
      (if tgt q.1 = c.1 then in1734_w (tgtOut q.1) (f q.1) else 0)
        / (in1734_k src tgt srcOut tgtOut f c.1 : ℚ)
  | _, _ => 0

theorem in1734_y_symm {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (a b : in1734_Node src tgt srcOut tgtOut f) :
    in1734_y src tgt srcOut tgtOut f a b = in1734_y src tgt srcOut tgtOut f b a := by
  rcases a with e | q | c <;> rcases b with e' | q' | c' <;> simp [in1734_y]

theorem in1734_y_self {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (a : in1734_Node src tgt srcOut tgtOut f) :
    in1734_y src tgt srcOut tgtOut f a a = 0 := by
  rcases a with e | q | c <;> simp [in1734_y]

/-- the gadget graph: nodes joined when their weight is nonzero -/
noncomputable def in1734_G {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :
    SimpleGraph (in1734_Node src tgt srcOut tgtOut f) where
  Adj a b := in1734_y src tgt srcOut tgtOut f a b ≠ 0
  symm := ⟨fun a b h => by
    show in1734_y src tgt srcOut tgtOut f b a ≠ 0
    rw [in1734_y_symm]; exact h⟩
  loopless := ⟨fun a h => h (in1734_y_self src tgt srcOut tgtOut f a)⟩

theorem in1734_w_pos (o : Bool) (fe : ℤ) (h : 1 ≤ fe ∧ fe ≤ 5) :
    0 < in1734_w o fe ∧ in1734_w o fe < 1 := by
  have h1 : (1 : ℚ) ≤ fe := by exact_mod_cast h.1
  have h2 : (fe : ℚ) ≤ 5 := by exact_mod_cast h.2
  unfold in1734_w
  split_ifs <;> constructor <;> linarith

theorem in1734_perfect_matching_of_fractional_odd_cut {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) (y : W → W → ℚ)
    (hy0 : ∀ a b, 0 ≤ y a b) (hadj : ∀ a b, ¬ G.Adj a b → y a b = 0)
    (hdeg : ∀ b, ∑ a, y a b ≤ 1)
    (hcut : ∀ C : Finset W, Odd C.card → 1 ≤ ∑ a ∈ C, ∑ b ∈ Cᶜ, y a b) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := open Finset in by
  classical
  rw [SimpleGraph.tutte]
  intro u hviol
  unfold SimpleGraph.IsTutteViolator at hviol
  set S := (⊤ : G.Subgraph).deleteVerts u with hS
  let cf : W → Option S.coe.ConnectedComponent := fun a =>
    if h : a ∈ S.verts then some (S.coe.connectedComponentMk ⟨a, h⟩) else none
  let Cc : S.coe.ConnectedComponent → Finset W := fun c => univ.filter (fun a => cf a = some c)
  have hmem : ∀ c a, a ∈ Cc c ↔ ∃ h : a ∈ S.verts, S.coe.connectedComponentMk ⟨a, h⟩ = c := by
    intro c a
    simp only [Cc, cf, mem_filter, mem_univ, true_and]
    by_cases h : a ∈ S.verts
    · simp [h]
    · simp [h]
  have hcard : ∀ c, (Cc c).card = c.supp.ncard := by
    intro c
    have : Cc c = (c.supp.toFinset).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext a
      rw [hmem]
      simp only [mem_map, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, hc⟩; exact ⟨⟨a, h⟩, hc, rfl⟩
      · rintro ⟨⟨a', h⟩, hc, rfl⟩; exact ⟨h, hc⟩
    rw [this, card_map, Set.ncard_eq_toFinset_card']
  have hverts : ∀ a, a ∈ S.verts ↔ a ∉ u := by
    intro a; simp [hS]
  let U : Finset W := u.toFinset
  let gW : W → ℚ := fun a => ∑ b ∈ U, y a b
  have hg0 : ∀ a, 0 ≤ gW a := fun a => sum_nonneg fun b _ => hy0 a b
  let O : Finset S.coe.ConnectedComponent := S.coe.oddComponents.toFinset
  have h1 : ∀ c ∈ O, (1 : ℚ) ≤ ∑ a ∈ Cc c, gW a := by
    intro c hc
    have hodd : Odd (Cc c).card := by
      rw [hcard]
      simpa [O, SimpleGraph.oddComponents] using hc
    refine (hcut _ hodd).trans (sum_le_sum fun a ha => ?_)
    have hsub : ∑ b ∈ (Cc c)ᶜ, y a b = ∑ b ∈ (Cc c)ᶜ.filter (· ∈ U), y a b := by
      symm
      apply sum_filter_of_ne
      intro b hb hne
      by_contra hbU
      have hbu : b ∉ u := by simpa [U] using hbU
      have hab : G.Adj a b := by
        by_contra h; exact hne (hadj a b h)
      obtain ⟨ha', hca⟩ := (hmem c a).1 ha
      have hb' : b ∈ S.verts := (hverts b).2 hbu
      have : b ∈ Cc c := by
        rw [hmem]
        refine ⟨hb', ?_⟩
        rw [← hca]
        apply SimpleGraph.ConnectedComponent.sound
        apply SimpleGraph.Adj.reachable
        show S.coe.Adj ⟨b, hb'⟩ ⟨a, ha'⟩
        simp only [SimpleGraph.Subgraph.coe_adj, hS, SimpleGraph.Subgraph.deleteVerts_adj]
        refine ⟨by simp, hbu, by simp, (hverts a).1 ha', ?_⟩
        simpa using hab.symm
      exact (mem_compl.1 hb) this
    rw [hsub]
    exact sum_le_sum_of_subset_of_nonneg (fun b hb => (mem_filter.1 hb).2) (fun b _ _ => hy0 a b)
  have h2 : ∑ c ∈ O, ∑ a ∈ Cc c, gW a ≤ ∑ a, gW a := by
    have : ∀ c, ∑ a ∈ Cc c, gW a = ∑ a, if cf a = some c then gW a else 0 := by
      intro c; simp only [Cc, sum_filter]
    simp only [this]
    rw [sum_comm]
    refine sum_le_sum fun a _ => ?_
    rcases hcf : cf a with _ | c0
    · simpa using hg0 a
    · simp only [Option.some.injEq]
      rw [sum_ite_eq]
      split_ifs
      · exact le_refl _
      · exact hg0 a
  have h3 : ∑ a, gW a ≤ U.card := by
    simp only [gW]
    rw [sum_comm]
    calc ∑ b ∈ U, ∑ a, y a b ≤ ∑ b ∈ U, (1 : ℚ) := sum_le_sum fun b _ => hdeg b
      _ = U.card := by simp
  have h4 : (O.card : ℚ) ≤ U.card := by
    calc (O.card : ℚ) = ∑ c ∈ O, (1 : ℚ) := by simp
      _ ≤ ∑ c ∈ O, ∑ a ∈ Cc c, gW a := sum_le_sum h1
      _ ≤ _ := h2.trans h3
  have h5 : O.card ≤ U.card := by exact_mod_cast h4
  have e1 : u.ncard = U.card := by simp [U, Set.ncard_eq_toFinset_card']
  have e2 : S.coe.oddComponents.ncard = O.card := by simp [O, Set.ncard_eq_toFinset_card']
  omega

def in1734_sg (x y : Bool) : ℤ := if x = y then 0 else 1
def in1734_W6 (o : Bool) (fe : ℤ) : ℤ := if o then 6 - fe else fe
def in1734_c6 (ps qs a b o t : Bool) (fe : ℤ) : ℤ :=
  in1734_sg ps a * in1734_W6 o fe + (if o = t then 0 else in1734_sg ps b * in1734_W6 t fe)
    + (if o = t then in1734_sg ps qs * (6 - in1734_W6 o fe) + in1734_sg qs b * in1734_W6 t fe else 0)

theorem in1734_edge_cases (ps qs a b o t : Bool) (fe : ℤ) (h1 : 1 ≤ fe) (h2 : fe ≤ 5) :
    6 ≤ in1734_c6 ps qs a b o t fe ∨
    ((in1734_c6 ps qs a b o t fe - ((if a then (if o then fe else -fe) else 0)
        + (if b then (if t then fe else -fe) else 0))) % 2 = 0 ∧
     (a ≠ b → 1 ≤ in1734_c6 ps qs a b o t fe) ∧
     (a = false → b = false →
        ((if ps then 1 else 0) + (if o = t then (if qs then 1 else 0) else 0) : ℕ) % 2 = 0) ∧
     (a = true → b = true →
        ((if ps then 0 else 1) + (if o = t then (if qs then 0 else 1) else 0) : ℕ) % 2 = 0)) := by
  cases ps <;> cases qs <;> cases a <;> cases b <;> cases o <;> cases t <;>
    simp [in1734_c6, in1734_sg, in1734_W6] <;> omega

theorem in1734_c6_nonneg (ps qs a b o t : Bool) (fe : ℤ) (h1 : 1 ≤ fe) (h2 : fe ≤ 5) :
    0 ≤ in1734_c6 ps qs a b o t fe := by
  cases ps <;> cases qs <;> cases a <;> cases b <;> cases o <;> cases t <;>
    simp [in1734_c6, in1734_sg, in1734_W6] <;> omega

theorem in1734_node_parity (o t : Bool) (fe : ℤ) :
    (4 : ℤ) ∣ in1734_W6 o fe + in1734_W6 t fe + 6 * (1 + if o = t then 1 else 0)
      - 2 * (if o = t ∧ Odd fe then 1 else 0) := by
  rcases Int.even_or_odd' fe with ⟨k, rfl | rfl⟩
  · have he : ¬ Odd (2 * k) := Int.not_odd_iff_even.2 ⟨k, by ring⟩
    cases o <;> cases t <;> simp [in1734_W6, he] <;> omega
  · have ho : Odd (2 * k + 1) := ⟨k, rfl⟩
    cases o <;> cases t <;> simp [in1734_W6, ho] <;> omega

theorem in1734_sum_sub {E M : Type*} [Fintype E] [AddCommMonoid M] (p : E → Prop) [DecidablePred p]
    (gW : E → M) : ∑ q : {e // p e}, gW q.1 = ∑ e, if p e then gW e else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter p) (by simp) gW).symm

theorem in1734_cut_symm {W : Type*} [Fintype W] [DecidableEq W] (y : W → W → ℚ)
    (hs : ∀ a b, y a b = y b a) (C : Finset W) (m : W → Bool) (hm : ∀ a, m a = true ↔ a ∈ C) :
    2 * ∑ a ∈ C, ∑ b ∈ Cᶜ, y a b = ∑ a, ∑ b, ((in1734_sg (m a) (m b) : ℤ) : ℚ) * y a b := by
  have e2 : ∑ a ∈ C, ∑ b ∈ Cᶜ, y a b = ∑ a, ∑ b, if m a = true ∧ m b = false then y a b else 0 := by
    have hC : C = Finset.univ.filter (fun a => m a = true) := by ext a; simp [hm]
    have hCc : Cᶜ = Finset.univ.filter (fun a => m a = false) := by
      ext a; simp [← hm]
    rw [hC] at *
    rw [hCc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_filter]
    by_cases ha : m a = true
    · simp [ha]
    · simp [ha]
  have e3 : ∑ a ∈ C, ∑ b ∈ Cᶜ, y a b = ∑ a, ∑ b, if m b = true ∧ m a = false then y a b else 0 := by
    rw [e2, Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [hs b a]
  rw [two_mul]
  nth_rewrite 1 [e2]
  rw [e3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  cases ha : m a <;> cases hb : m b <;> simp [in1734_sg]

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

local notation "Nd" => in1734_Node src tgt srcOut tgtOut f
local notation "kk" => in1734_k src tgt srcOut tgtOut f
local notation "yy" => in1734_y src tgt srcOut tgtOut f
local notation "AA" => in1734_A src tgt srcOut tgtOut f

def in1734_qin (m : Nd → Bool) (e : E) : Bool :=
  if h : srcOut e = tgtOut e then m (Sum.inr (Sum.inl ⟨e, h⟩)) else false

def in1734_s (m : Nd → Bool) (v : V) : Bool :=
  decide (∃ i : Fin (kk v), m (Sum.inr (Sum.inr ⟨v, i⟩)) = true)

theorem in1734_kq (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    (kk v : ℚ) = ∑ e, ((if src e = v then in1734_w (srcOut e) (f e) else 0)
      + (if tgt e = v then in1734_w (tgtOut e) (f e) else 0)) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (in1734_k_spec src tgt srcOut tgtOut f hf hflow v)
  push_cast at h
  have : (kk v : ℚ) = (1 / 6) * (6 * (kk v : ℚ)) := by ring
  rw [this, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold in1734_w
  split_ifs <;> ring

theorem in1734_k_ne (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (e : E) (v : V) (h : src e = v ∨ tgt e = v) : (kk v : ℚ) ≠ 0 := by
  rw [in1734_kq src tgt srcOut tgtOut f hf hflow]
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro e' _
    have a := (in1734_w_pos (srcOut e') (f e') (hf e')).1
    have b := (in1734_w_pos (tgtOut e') (f e') (hf e')).1
    split_ifs <;> linarith
  · refine ⟨e, Finset.mem_univ _, ?_⟩
    have a := (in1734_w_pos (srcOut e) (f e) (hf e)).1
    have b := (in1734_w_pos (tgtOut e) (f e) (hf e)).1
    rcases h with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith

theorem in1734_A_nonneg (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5) (e : E) (v : V) : 0 ≤ AA e v := by
  have a := (in1734_w_pos (srcOut e) (f e) (hf e)).1
  have b := (in1734_w_pos (tgtOut e) (f e) (hf e)).1
  unfold in1734_A
  split_ifs <;> linarith

theorem in1734_core_total (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    ∑ e, AA e v + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) = (kk v : ℚ) := by
  rw [in1734_sum_sub (fun e => srcOut e = tgtOut e)
    (fun e => if tgt e = v then in1734_w (tgtOut e) (f e) else 0), ← Finset.sum_add_distrib,
    in1734_kq src tgt srcOut tgtOut f hf hflow]
  apply Finset.sum_congr rfl
  intro e _
  unfold in1734_A
  split_ifs <;> ring

theorem in1734_blocks (m : Nd → Bool) :
    ∑ a : Nd, ∑ b : Nd, ((in1734_sg (m a) (m b) : ℤ) : ℚ) * yy a b =
    2 * ((∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q)))
      + (∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)))
      + (∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)))) := by
  have hsym : ∀ a b : Nd, ((in1734_sg (m a) (m b) : ℤ) : ℚ) * yy a b
      = ((in1734_sg (m b) (m a) : ℤ) : ℚ) * yy b a := by
    intro a b
    rw [in1734_y_symm]
    congr 2
    unfold in1734_sg
    simp [eq_comm]
  have c1 : ∑ q : {e : E // srcOut e = tgtOut e}, ∑ e : E,
      ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inl e)) : ℤ) : ℚ)
        * yy (Sum.inr (Sum.inl q)) (Sum.inl e)
      = ∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => hsym _ _
  have c2 : ∑ c : (Σ v : V, Fin (kk v)), ∑ e : E,
      ((in1734_sg (m (Sum.inr (Sum.inr c))) (m (Sum.inl e)) : ℤ) : ℚ)
        * yy (Sum.inr (Sum.inr c)) (Sum.inl e)
      = ∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => hsym _ _
  have c3 : ∑ c : (Σ v : V, Fin (kk v)), ∑ q : {e : E // srcOut e = tgtOut e},
      ((in1734_sg (m (Sum.inr (Sum.inr c))) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
        * yy (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inl q))
      = ∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => hsym _ _
  have h1 : ∀ e e' : E, yy (Sum.inl e) (Sum.inl e') = 0 := fun _ _ => rfl
  have h2 : ∀ q q' : {e : E // srcOut e = tgtOut e},
      yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inl q')) = 0 := fun _ _ => rfl
  have h3 : ∀ c c' : (Σ v : V, Fin (kk v)),
      yy (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr c')) = 0 := fun _ _ => rfl
  simp only [Fintype.sum_sum_type, h1, h2, h3, mul_zero, Finset.sum_const_zero, zero_add, add_zero,
    Finset.sum_add_distrib]
  linarith [c1, c2, c3]

end

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

local notation "Nd" => in1734_Node src tgt srcOut tgtOut f
local notation "kk" => in1734_k src tgt srcOut tgtOut f
local notation "yy" => in1734_y src tgt srcOut tgtOut f
local notation "AA" => in1734_A src tgt srcOut tgtOut f
local notation "ss" => in1734_s src tgt srcOut tgtOut f
local notation "qq" => in1734_qin src tgt srcOut tgtOut f

theorem in1734_qin_eq (m : Nd → Bool) (q : {e : E // srcOut e = tgtOut e}) :
    m (Sum.inr (Sum.inl q)) = qq m q.1 := by
  simp [in1734_qin, q.2]

theorem in1734_nosplit (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (m : Nd → Bool)
    (hns : ∀ v (i : Fin (kk v)), m (Sum.inr (Sum.inr ⟨v, i⟩)) = ss m v) :
    (∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q)))
      + (∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)))
      + (∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)))
    = ((∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) : ℤ) : ℚ) / 6 := by
  classical
  have b1 : (∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q)))
      = ∑ e : E, if srcOut e = tgtOut e then
          ((in1734_sg (m (Sum.inl e)) (qq m e) : ℤ) : ℚ) * (1 - in1734_w (srcOut e) (f e)) else 0 := by
    rw [Finset.sum_comm]
    have : ∀ q : {e : E // srcOut e = tgtOut e}, ∑ e : E,
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q))
        = ((in1734_sg (m (Sum.inl q.1)) (qq m q.1) : ℤ) : ℚ) * (1 - in1734_w (srcOut q.1) (f q.1)) := by
      intro q
      simp only [in1734_y, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        in1734_qin_eq]
    simp only [this]
    exact in1734_sum_sub (fun e => srcOut e = tgtOut e)
      (fun e => ((in1734_sg (m (Sum.inl e)) (qq m e) : ℤ) : ℚ) * (1 - in1734_w (srcOut e) (f e)))
  have b2 : (∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)))
      = ∑ e : E, (((in1734_sg (m (Sum.inl e)) (ss m (src e)) : ℤ) : ℚ) * in1734_w (srcOut e) (f e)
          + (if srcOut e = tgtOut e then 0 else
              ((in1734_sg (m (Sum.inl e)) (ss m (tgt e)) : ℤ) : ℚ) * in1734_w (tgtOut e) (f e))) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_sigma]
    have : ∀ v, ∑ i : Fin (kk v), ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr ⟨v, i⟩))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i⟩))
        = ((in1734_sg (m (Sum.inl e)) (ss m v) : ℤ) : ℚ) * AA e v := by
      intro v
      simp only [in1734_y, hns]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hA : AA e v = 0
      · simp [hA]
      · have hk : (kk v : ℚ) ≠ 0 := by
          apply in1734_k_ne src tgt srcOut tgtOut f hf hflow e v
          by_contra h
          push Not at h
          apply hA
          unfold in1734_A
          simp [h.1, h.2]
        field_simp
    simp only [this]
    unfold in1734_A
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases hn : srcOut e = tgtOut e <;> simp [hn]
  have b3 : (∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)))
      = ∑ e : E, if srcOut e = tgtOut e then
          ((in1734_sg (qq m e) (ss m (tgt e)) : ℤ) : ℚ) * in1734_w (tgtOut e) (f e) else 0 := by
    have : ∀ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c))
        = ((in1734_sg (qq m q.1) (ss m (tgt q.1)) : ℤ) : ℚ) * in1734_w (tgtOut q.1) (f q.1) := by
      intro q
      rw [Fintype.sum_sigma]
      have : ∀ v, ∑ i : Fin (kk v),
            ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr ⟨v, i⟩))) : ℤ) : ℚ)
              * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩))
          = if tgt q.1 = v then
              ((in1734_sg (qq m q.1) (ss m v) : ℤ) : ℚ) * in1734_w (tgtOut q.1) (f q.1) else 0 := by
        intro v
        have hy : ∀ i : Fin (kk v), yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩))
            = (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) / (kk v : ℚ) :=
          fun i => rfl
        simp only [hy, hns, in1734_qin_eq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases ht : tgt q.1 = v
        · have hk := in1734_k_ne src tgt srcOut tgtOut f hf hflow q.1 v (Or.inr ht)
          simp only [ht, if_true]
          field_simp
        · simp [ht]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [this]
    exact in1734_sum_sub (fun e => srcOut e = tgtOut e)
      (fun e => ((in1734_sg (qq m e) (ss m (tgt e)) : ℤ) : ℚ) * in1734_w (tgtOut e) (f e))
  rw [b1, b2, b3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [in1734_c6, in1734_sg, in1734_W6, in1734_w]
  push_cast
  split_ifs <;> ring

theorem in1734_split (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (m : Nd → Bool) (v0 : V) (i j : Fin (kk v0))
    (hi : m (Sum.inr (Sum.inr ⟨v0, i⟩)) = true) (hj : m (Sum.inr (Sum.inr ⟨v0, j⟩)) = false) :
    1 ≤ (∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)))
      + (∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c))) := by
  classical
  have hk0 : (0 : ℚ) < (kk v0 : ℚ) := by exact_mod_cast Fin.pos i
  have hsg0 : ∀ x y : Bool, (0 : ℚ) ≤ ((in1734_sg x y : ℤ) : ℚ) := by
    intro x y; unfold in1734_sg; split_ifs <;> simp
  have hsum : ∀ x : Bool, (1 : ℚ) ≤ ∑ i' : Fin (kk v0),
      ((in1734_sg x (m (Sum.inr (Sum.inr ⟨v0, i'⟩))) : ℤ) : ℚ) := by
    intro x
    cases x
    · refine le_trans ?_ (Finset.single_le_sum (fun i' _ => hsg0 _ _) (Finset.mem_univ i))
      simp [in1734_sg, hi]
    · refine le_trans ?_ (Finset.single_le_sum (fun i' _ => hsg0 _ _) (Finset.mem_univ j))
      simp [in1734_sg, hj]
  have hT0 : ∀ (q : {e : E // srcOut e = tgtOut e}) (v : V),
      (0 : ℚ) ≤ (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) := by
    intro q v
    have b := (in1734_w_pos (tgtOut q.1) (f q.1) (hf q.1)).1
    split_ifs <;> linarith
  have hkn : ∀ v, (0 : ℚ) ≤ (kk v : ℚ) := fun v => Nat.cast_nonneg _
  have p2 : ∀ e : E, AA e v0 / (kk v0 : ℚ) ≤ ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)) := by
    intro e
    rw [Fintype.sum_sigma]
    have hA := in1734_A_nonneg src tgt srcOut tgtOut f hf e
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => ∑ i' : Fin (kk v),
        ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr ⟨v, i'⟩))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i'⟩))) (fun v _ => Finset.sum_nonneg fun i' _ =>
        mul_nonneg (hsg0 _ _) (by simp only [in1734_y]; exact div_nonneg (hA v) (hkn v)))
      (Finset.mem_univ v0))
    simp only [in1734_y]
    rw [← Finset.sum_mul]
    have := hsum (m (Sum.inl e))
    have h0 : 0 ≤ AA e v0 / (kk v0 : ℚ) := div_nonneg (hA v0) (hkn v0)
    nlinarith
  have p3 : ∀ q : {e : E // srcOut e = tgtOut e},
      (if tgt q.1 = v0 then in1734_w (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ)
        ≤ ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)) := by
    intro q
    rw [Fintype.sum_sigma]
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => ∑ i' : Fin (kk v),
        ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr ⟨v, i'⟩))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i'⟩))) (fun v _ => Finset.sum_nonneg fun i' _ =>
        mul_nonneg (hsg0 _ _) (by simp only [in1734_y]; exact div_nonneg (hT0 q v) (hkn v)))
      (Finset.mem_univ v0))
    have hy : ∀ i : Fin (kk v0), yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v0, i⟩))
        = (if tgt q.1 = v0 then in1734_w (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) :=
      fun i => rfl
    simp only [hy]
    rw [← Finset.sum_mul]
    have := hsum (m (Sum.inr (Sum.inl q)))
    have h0 : 0 ≤ (if tgt q.1 = v0 then in1734_w (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) :=
      div_nonneg (hT0 q v0) (hkn v0)
    nlinarith
  have htot := in1734_core_total src tgt srcOut tgtOut f hf hflow v0
  calc (1 : ℚ) = (∑ e, AA e v0 + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v0 then in1734_w (tgtOut q.1) (f q.1) else 0)) / (kk v0 : ℚ) := by
        rw [htot]; field_simp
    _ = ∑ e, AA e v0 / (kk v0 : ℚ) + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v0 then in1734_w (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) := by
        rw [add_div, Finset.sum_div, Finset.sum_div]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun e _ => p2 e) (Finset.sum_le_sum fun q _ => p3 q)

end

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

local notation "Nd" => in1734_Node src tgt srcOut tgtOut f
local notation "kk" => in1734_k src tgt srcOut tgtOut f
local notation "yy" => in1734_y src tgt srcOut tgtOut f
local notation "AA" => in1734_A src tgt srcOut tgtOut f
local notation "ss" => in1734_s src tgt srcOut tgtOut f
local notation "qq" => in1734_qin src tgt srcOut tgtOut f

theorem in1734_global
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      5 ≤ (bidirected_multigraph_edge_cut src tgt S).card)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card)
    (m : Nd → Bool)
    (hns : ∀ v (i : Fin (kk v)), m (Sum.inr (Sum.inr ⟨v, i⟩)) = ss m v)
    (hodd : Odd (∑ n : Nd, if m n = true then 1 else 0 : ℕ)) :
    6 ≤ ∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) := by
  classical
  by_contra hlt
  push Not at hlt
  have hnn : ∀ e, 0 ≤ in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) :=
    fun e => in1734_c6_nonneg _ _ _ _ _ _ _ (hf e).1 (hf e).2
  have hcase := fun e => (in1734_edge_cases (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
      (srcOut e) (tgtOut e) (f e) (hf e).1 (hf e).2).resolve_left (by
        intro h
        have := Finset.single_le_sum (f := fun e => in1734_c6 (m (Sum.inl e)) (qq m e)
          (ss m (src e)) (ss m (tgt e)) (srcOut e) (tgtOut e) (f e)) (fun e _ => hnn e)
          (Finset.mem_univ e)
        have this' : in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) ≤ _ := this
        linarith)
  let S : Finset V := Finset.univ.filter (fun v => ss m v = true)
  have hnet : ∑ v ∈ S, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v
      = ∑ e, ((if ss m (src e) = true then (if srcOut e = true then f e else -f e) else 0)
        + (if ss m (tgt e) = true then (if tgtOut e = true then f e else -f e) else 0)) := by
    unfold bidirected_multigraph_net_flow
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp [S]
  have heven : (2 : ℤ) ∣ ∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) := by
    have h1 : (2 : ℤ) ∣ (∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e))
          - ∑ v ∈ S, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v := by
      rw [hnet, ← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro e _
      exact Int.dvd_of_emod_eq_zero (hcase e).1
    have h2 : (2 : ℤ) ∣ ∑ v ∈ S, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v :=
      Finset.dvd_sum fun v _ => dvd_trans (by norm_num) (hflow v)
    have := dvd_add h1 h2
    simpa using this
  have hcount : (∑ n : Nd, if m n = true then 1 else 0 : ℕ)
      = ∑ e : E, ((if m (Sum.inl e) = true then 1 else 0)
          + (if srcOut e = tgtOut e then (if qq m e = true then 1 else 0) else 0))
        + ∑ v : V, (if ss m v = true then kk v else 0) := by
    have hQ : ∑ q : {e : E // srcOut e = tgtOut e},
        (if m (Sum.inr (Sum.inl q)) = true then 1 else 0 : ℕ)
        = ∑ e : E, if srcOut e = tgtOut e then (if qq m e = true then 1 else 0) else 0 := by
      simp only [in1734_qin_eq]
      exact in1734_sum_sub (fun e => srcOut e = tgtOut e) (fun e => if qq m e = true then 1 else 0)
    have hK : ∑ c : (Σ v : V, Fin (kk v)), (if m (Sum.inr (Sum.inr c)) = true then 1 else 0 : ℕ)
        = ∑ v : V, if ss m v = true then kk v else 0 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v _
      simp only [hns]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      split_ifs <;> simp
    simp only [Fintype.sum_sum_type]
    rw [hQ, hK, Finset.sum_add_distrib]
    ring
  by_cases hS0 : S = ∅
  · have hs : ∀ v, ss m v = false := by
      intro v
      have : v ∉ S := by rw [hS0]; simp
      simpa [S] using this
    have h2 : 2 ∣ (∑ n : Nd, if m n = true then 1 else 0 : ℕ) := by
      rw [hcount]
      apply dvd_add
      · apply Finset.dvd_sum
        intro e _
        exact Nat.dvd_of_mod_eq_zero ((hcase e).2.2.1 (hs _) (hs _))
      · apply Finset.dvd_sum
        intro v _
        simp [hs v]
    rcases hodd with ⟨r, hr⟩
    omega
  · by_cases hS1 : S = Finset.univ
    · have hs : ∀ v, ss m v = true := by
        intro v
        have : v ∈ S := by rw [hS1]; simp
        simpa [S] using this
      have hn2 : 2 ∣ ∑ e : E, ((if m (Sum.inl e) = true then 0 else 1)
          + (if srcOut e = tgtOut e then (if qq m e = true then 0 else 1) else 0) : ℕ) :=
        Finset.dvd_sum fun e _ => Nat.dvd_of_mod_eq_zero ((hcase e).2.2.2 (hs _) (hs _))
      set X : ℕ := ∑ n : Nd, if m n = true then 1 else 0 with hXd
      set Y : ℕ := ∑ e : E, ((if m (Sum.inl e) = true then 0 else 1)
          + (if srcOut e = tgtOut e then (if qq m e = true then 0 else 1) else 0) : ℕ) with hYd
      have hsumk : (6 : ℤ) * ∑ v : V, (kk v : ℤ)
          = ∑ e : E, (in1734_W6 (srcOut e) (f e) + in1734_W6 (tgtOut e) (f e)) := by
        rw [Finset.mul_sum]
        simp only [in1734_k_spec src tgt srcOut tgtOut f hf hflow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [in1734_W6]
      have h4 : (4 : ℤ) ∣ ∑ e : E, (in1734_W6 (srcOut e) (f e) + in1734_W6 (tgtOut e) (f e)
          + 6 * (1 + if srcOut e = tgtOut e then 1 else 0)
          - 2 * (if srcOut e = tgtOut e ∧ Odd (f e) then 1 else 0)) :=
        Finset.dvd_sum fun e _ => in1734_node_parity _ _ _
      have hb : ((Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card : ℤ)
          = ∑ e : E, (if srcOut e = tgtOut e ∧ Odd (f e) then 1 else 0) := by
        rw [Finset.card_filter]
        push_cast
        rfl
      have hXY : X + Y
          = ∑ e : E, (1 + if srcOut e = tgtOut e then 1 else 0 : ℕ) + ∑ v : V, kk v := by
        rw [hcount, hYd]
        have : ∑ v : V, (if ss m v = true then kk v else 0) = ∑ v : V, kk v :=
          Finset.sum_congr rfl fun v _ => by simp [hs v]
        rw [this]
        have : ∑ e : E, ((if m (Sum.inl e) = true then 1 else 0)
              + (if srcOut e = tgtOut e then (if qq m e = true then 1 else 0) else 0) : ℕ)
            + ∑ e : E, ((if m (Sum.inl e) = true then 0 else 1)
              + (if srcOut e = tgtOut e then (if qq m e = true then 0 else 1) else 0) : ℕ)
            = ∑ e : E, (1 + if srcOut e = tgtOut e then 1 else 0 : ℕ) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro e _
          split_ifs <;> rfl
        omega
      have hXYz := congrArg (Nat.cast : ℕ → ℤ) hXY
      push_cast at hXYz
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← hsumk, ← hb] at h4
      rcases hodd with ⟨r, hr⟩
      rcases hbal with ⟨r', hr'⟩
      omega
    · have h5 := hconn S (Finset.nonempty_iff_ne_empty.2 hS0) hS1
      unfold bidirected_multigraph_edge_cut at h5
      rw [Finset.card_filter] at h5
      have hle : ((∑ e : E, if ¬ (src e ∈ S ↔ tgt e ∈ S) then 1 else 0 : ℕ) : ℤ)
          ≤ ∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) := by
        push_cast
        apply Finset.sum_le_sum
        intro e _
        split_ifs with h
        · exact hnn e
        · exact (hcase e).2.1 (by
            intro heq
            apply h
            simp [S, heq])
      omega

theorem in1734_cut [DecidableEq Nd]
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      5 ≤ (bidirected_multigraph_edge_cut src tgt S).card)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card)
    (C : Finset Nd) (hodd : Odd C.card) :
    1 ≤ ∑ a ∈ C, ∑ b ∈ Cᶜ, yy a b := by
  let m : Nd → Bool := fun n => decide (n ∈ C)
  have hm : ∀ a, m a = true ↔ a ∈ C := by intro a; simp [m]
  have h2 := in1734_cut_symm yy (in1734_y_symm src tgt srcOut tgtOut f) C m hm
  rw [in1734_blocks] at h2
  have hcardm : (∑ n : Nd, if m n = true then 1 else 0 : ℕ) = C.card := by
    rw [← Finset.card_filter]
    congr 1
    ext n
    simp [hm]
  have hsg0 : ∀ x y : Bool, (0 : ℚ) ≤ ((in1734_sg x y : ℤ) : ℚ) := by
    intro x y; unfold in1734_sg; split_ifs <;> simp
  by_cases hsp : ∃ v, ∃ i j : Fin (kk v), m (Sum.inr (Sum.inr ⟨v, i⟩)) = true ∧
      m (Sum.inr (Sum.inr ⟨v, j⟩)) = false
  · obtain ⟨v, i, j, hi, hj⟩ := hsp
    have h := in1734_split src tgt srcOut tgtOut f hf hflow m v i j hi hj
    have hB1 : 0 ≤ (∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q))) := by
      apply Finset.sum_nonneg; intro e _
      apply Finset.sum_nonneg; intro q _
      apply mul_nonneg (hsg0 _ _)
      have := (in1734_w_pos (srcOut e) (f e) (hf e)).2
      simp only [in1734_y]
      split_ifs <;> linarith
    linarith
  · have hns : ∀ v (i : Fin (kk v)), m (Sum.inr (Sum.inr ⟨v, i⟩)) = ss m v := by
      intro v i
      push Not at hsp
      cases hmi : m (Sum.inr (Sum.inr ⟨v, i⟩))
      · symm
        simp only [in1734_s, decide_eq_false_iff_not]
        rintro ⟨j, hj⟩
        have := hsp v j i hj
        simp [hmi] at this
      · symm
        simp only [in1734_s, decide_eq_true_eq]
        exact ⟨i, hmi⟩
    have h3 := in1734_nosplit src tgt srcOut tgtOut f hf hflow m hns
    have h6 := in1734_global src tgt srcOut tgtOut f hconn hf hflow hbal m hns
      (by rw [hcardm]; exact hodd)
    have h6q : (6 : ℚ) ≤ ((∑ e : E, in1734_c6 (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) : ℤ) : ℚ) := by exact_mod_cast h6
    linarith

end

theorem in1734_t1_kq {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    (in1734_k src tgt srcOut tgtOut f v : ℚ) =
      ∑ e : E, ((if src e = v then in1734_w (srcOut e) (f e) else 0)
        + (if tgt e = v then in1734_w (tgtOut e) (f e) else 0)) := by
  have h := in1734_k_spec src tgt srcOut tgtOut f hf hflow v
  have key : ∀ e : E,
      (((if src e = v then (if srcOut e then 6 - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then 6 - f e else f e) else 0) : ℤ) : ℚ) =
      6 * ((if src e = v then in1734_w (srcOut e) (f e) else 0)
        + (if tgt e = v then in1734_w (tgtOut e) (f e) else 0)) := by
    intro e
    unfold in1734_w
    split_ifs <;> push_cast <;> ring
  have h' := congrArg (Int.cast : ℤ → ℚ) h
  rw [Int.cast_mul, Int.cast_sum, Finset.sum_congr rfl (fun e _ => key e), ← Finset.mul_sum] at h'
  have h6 : ((6 : ℤ) : ℚ) = 6 := by norm_num
  rw [h6, Int.cast_natCast] at h'
  linarith

theorem in1734_t1_k_ne {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V)
    (e : E) (hv : src e = v ∨ tgt e = v) :
    (in1734_k src tgt srcOut tgtOut f v : ℚ) ≠ 0 := by
  rw [in1734_t1_kq src tgt srcOut tgtOut f hf hflow v]
  apply ne_of_gt
  have hw : ∀ (o : Bool) (e : E), 0 < in1734_w o (f e) :=
    fun o e => (in1734_w_pos o (f e) (hf e)).1
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (f := fun e : E => ((if src e = v then in1734_w (srcOut e) (f e) else 0)
        + (if tgt e = v then in1734_w (tgtOut e) (f e) else 0))) ?_ (Finset.mem_univ e))
  · have h1 := hw (srcOut e) e
    have h2 := hw (tgtOut e) e
    rcases hv with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith
  · intro e' _
    have h1 := hw (srcOut e') e'
    have h2 := hw (tgtOut e') e'
    split_ifs <;> linarith

theorem in1734_sub_sum {E : Type*} [Fintype E] (P : E → Prop) [DecidablePred P] (gW : E → ℚ) :
    ∑ q : {e // P e}, gW q.1 = ∑ e, if P e then gW e else 0 := by
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) gW).symm

theorem in1734_core_sum {V : Type*} [Fintype V] (k : V → ℕ) (gW : V → ℚ)
    (hg : ∀ v, gW v ≠ 0 → (k v : ℚ) ≠ 0) :
    ∑ c : (Σ v, Fin (k v)), gW c.1 / (k c.1 : ℚ) = ∑ v, gW v := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  by_cases h : gW v = 0
  · simp [h]
  · have := hg v h
    field_simp

theorem in1734_y_nonneg {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (a b : in1734_Node src tgt srcOut tgtOut f) :
    0 ≤ in1734_y src tgt srcOut tgtOut f a b := by
  have hw : ∀ (o : Bool) (e : E), 0 < in1734_w o (f e) ∧ in1734_w o (f e) < 1 :=
    fun o e => in1734_w_pos o (f e) (hf e)
  have hA : ∀ (e : E) (v : V), 0 ≤ in1734_A src tgt srcOut tgtOut f e v := by
    intro e v
    unfold in1734_A
    have h1 := hw (srcOut e) e
    have h2 := hw (tgtOut e) e
    split_ifs <;> linarith
  rcases a with e | q | c <;> rcases b with e' | q' | c' <;> simp only [in1734_y, le_refl] <;>
    (try refine div_nonneg ?_ (Nat.cast_nonneg _)) <;> (try split_ifs) <;>
    first
      | exact le_refl _
      | exact hA _ _
      | exact (hw _ _).1.le
      | exact sub_nonneg.mpr (hw _ _).2.le

theorem in1734_y_colsum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (b : in1734_Node src tgt srcOut tgtOut f) :
    ∑ a, in1734_y src tgt srcOut tgtOut f a b ≤ 1 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases b with e | q | ⟨v, i⟩
  · have h1 : ∑ e' : E, in1734_y src tgt srcOut tgtOut f (Sum.inl e') (Sum.inl e) = 0 := by
      simp [in1734_y]
    have h2 : ∑ q : {e // srcOut e = tgtOut e},
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inl q)) (Sum.inl e) =
          if srcOut e = tgtOut e then 1 - in1734_w (srcOut e) (f e) else 0 := by
      by_cases hneg : srcOut e = tgtOut e
      · rw [if_pos hneg, Finset.sum_eq_single (⟨e, hneg⟩ : {e // srcOut e = tgtOut e})]
        · simp [in1734_y]
        · intro q _ hq
          simp only [in1734_y]
          rw [if_neg]
          intro h
          exact hq (Subtype.ext h)
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [if_neg hneg]
        apply Finset.sum_eq_zero
        intro q _
        simp only [in1734_y]
        rw [if_neg]
        intro h
        exact hneg (h ▸ q.2)
    have h3 : ∑ c : (Σ v, Fin (in1734_k src tgt srcOut tgtOut f v)),
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inl e) =
          ∑ v, in1734_A src tgt srcOut tgtOut f e v := by
      refine in1734_core_sum (in1734_k src tgt srcOut tgtOut f)
        (fun v => in1734_A src tgt srcOut tgtOut f e v) ?_
      intro v hA
      by_cases h : src e = v ∨ tgt e = v
      · exact in1734_t1_k_ne src tgt srcOut tgtOut f hf hflow v e h
      · rw [not_or] at h
        exact absurd (by simp [in1734_A, h.1, h.2]) hA
    have h4 : ∑ v, in1734_A src tgt srcOut tgtOut f e v =
        in1734_w (srcOut e) (f e)
          + if srcOut e = tgtOut e then 0 else in1734_w (tgtOut e) (f e) := by
      unfold in1734_A
      rw [Finset.sum_add_distrib]
      by_cases hneg : srcOut e = tgtOut e
      · simp [hneg]
      · simp [hneg]
    rw [h1, h2, h3, h4]
    by_cases hneg : srcOut e = tgtOut e
    · rw [if_pos hneg, if_pos hneg]; linarith
    · rw [if_neg hneg, if_neg hneg]
      have : in1734_w (srcOut e) (f e) + in1734_w (tgtOut e) (f e) = 1 := by
        revert hneg
        generalize srcOut e = a
        generalize tgtOut e = b
        rcases a with _ | _ <;> rcases b with _ | _ <;> intro h <;>
          simp [in1734_w] at h ⊢
      linarith
  · have h1 : ∑ e' : E, in1734_y src tgt srcOut tgtOut f (Sum.inl e') (Sum.inr (Sum.inl q)) =
        1 - in1734_w (srcOut q.1) (f q.1) := by
      simp [in1734_y]
    have h2 : ∑ q' : {e // srcOut e = tgtOut e},
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inl q')) (Sum.inr (Sum.inl q)) = 0 := by
      simp [in1734_y]
    have h3 : ∑ c : (Σ v, Fin (in1734_k src tgt srcOut tgtOut f v)),
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inl q)) =
          ∑ v, (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) := by
      refine in1734_core_sum (in1734_k src tgt srcOut tgtOut f)
        (fun v => if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) ?_
      intro v hv
      refine in1734_t1_k_ne src tgt srcOut tgtOut f hf hflow v q.1 (Or.inr ?_)
      by_contra h
      exact hv (if_neg h)
    have h4 : ∑ v, (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) =
        in1734_w (tgtOut q.1) (f q.1) := by
      simp
    have hq := q.2
    rw [h1, h2, h3, h4, hq]
    linarith
  · have hk : (in1734_k src tgt srcOut tgtOut f v : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    have h1 : ∑ e : E, in1734_y src tgt srcOut tgtOut f (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i⟩)) =
        (∑ e : E, in1734_A src tgt srcOut tgtOut f e v)
          / (in1734_k src tgt srcOut tgtOut f v : ℚ) := by
      rw [Finset.sum_div]; rfl
    have h2 : ∑ q : {e // srcOut e = tgtOut e},
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩)) =
        (∑ q : {e // srcOut e = tgtOut e},
            (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0))
          / (in1734_k src tgt srcOut tgtOut f v : ℚ) := by
      rw [Finset.sum_div]; rfl
    have h2' : ∑ q : {e // srcOut e = tgtOut e},
            (if tgt q.1 = v then in1734_w (tgtOut q.1) (f q.1) else 0) =
        ∑ e : E, if srcOut e = tgtOut e then
          (if tgt e = v then in1734_w (tgtOut e) (f e) else 0) else 0 :=
      in1734_sub_sum (fun e => srcOut e = tgtOut e)
        (fun e => if tgt e = v then in1734_w (tgtOut e) (f e) else 0)
    have h3 : ∑ c : (Σ v, Fin (in1734_k src tgt srcOut tgtOut f v)),
        in1734_y src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr ⟨v, i⟩)) = 0 := by
      simp [in1734_y]
    rw [h1, h2, h2', h3, add_zero, ← add_div, ← Finset.sum_add_distrib]
    have hsum : ∑ e : E, (in1734_A src tgt srcOut tgtOut f e v
        + if srcOut e = tgtOut e then
          (if tgt e = v then in1734_w (tgtOut e) (f e) else 0) else 0) =
        (in1734_k src tgt srcOut tgtOut f v : ℚ) := by
      rw [in1734_t1_kq src tgt srcOut tgtOut f hf hflow v]
      apply Finset.sum_congr rfl
      intro e _
      unfold in1734_A
      split_ifs <;> simp
    rw [hsum, div_self hk]

section
variable {V E : Type*} [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

theorem in1734_adj_PP (e e' : E) :
    ¬ (in1734_G src tgt srcOut tgtOut f).Adj (.inl e) (.inl e') := by
  simp [in1734_G, in1734_y]

theorem in1734_adj_PQ (e : E) (q : {e : E // srcOut e = tgtOut e})
    (h : (in1734_G src tgt srcOut tgtOut f).Adj (.inl e) (.inr (.inl q))) : q.1 = e := by
  simp only [in1734_G, in1734_y] at h
  by_contra hne
  exact h (if_neg hne)

theorem in1734_adj_PC (e : E) (c : Σ v : V, Fin (in1734_k src tgt srcOut tgtOut f v))
    (h : (in1734_G src tgt srcOut tgtOut f).Adj (.inl e) (.inr (.inr c))) :
    c.1 = src e ∨ (srcOut e ≠ tgtOut e ∧ c.1 = tgt e) := by
  simp only [in1734_G, in1734_y] at h
  by_contra hne
  push Not at hne
  apply h
  have h1 : ¬ src e = c.1 := fun hh => hne.1 hh.symm
  unfold in1734_A
  rw [if_neg h1]
  by_cases h2 : srcOut e = tgtOut e
  · simp [h2]
  · have h3 : ¬ tgt e = c.1 := fun hh => hne.2 h2 hh.symm
    simp [h2, h3]

theorem in1734_adj_QQ (q q' : {e : E // srcOut e = tgtOut e}) :
    ¬ (in1734_G src tgt srcOut tgtOut f).Adj (.inr (.inl q)) (.inr (.inl q')) := by
  simp [in1734_G, in1734_y]

theorem in1734_adj_QC (q : {e : E // srcOut e = tgtOut e})
    (c : Σ v : V, Fin (in1734_k src tgt srcOut tgtOut f v))
    (h : (in1734_G src tgt srcOut tgtOut f).Adj (.inr (.inl q)) (.inr (.inr c))) :
    c.1 = tgt q.1 := by
  simp only [in1734_G, in1734_y] at h
  by_contra hne
  apply h
  have h1 : ¬ tgt q.1 = c.1 := fun hh => hne hh.symm
  simp [h1]

theorem in1734_adj_CC (c c' : Σ v : V, Fin (in1734_k src tgt srcOut tgtOut f v)) :
    ¬ (in1734_G src tgt srcOut tgtOut f).Adj (.inr (.inr c)) (.inr (.inr c')) := by
  simp [in1734_G, in1734_y]

/-- indicator that a node is a core of `v` -/
def in1734_g (v : V) : in1734_Node src tgt srcOut tgtOut f → ℤ
  | .inr (.inr c) => if c.1 = v then 1 else 0
  | _ => 0

open Classical in
/-- the extracted 0/1 function -/
noncomputable def in1734_x
    (mate : in1734_Node src tgt srcOut tgtOut f → in1734_Node src tgt srcOut tgtOut f)
    (e : E) : ℤ :=
  if h : srcOut e = tgtOut e then
    (if srcOut e then (if mate (.inl e) = .inr (.inl ⟨e, h⟩) then 1 else 0)
      else (if mate (.inl e) = .inr (.inl ⟨e, h⟩) then 0 else 1))
  else if srcOut e then 1 - in1734_g src tgt srcOut tgtOut f (src e) (mate (.inl e))
  else 1 - in1734_g src tgt srcOut tgtOut f (tgt e) (mate (.inl e))

theorem in1734_x_01
    (mate : in1734_Node src tgt srcOut tgtOut f → in1734_Node src tgt srcOut tgtOut f)
    (e : E) : in1734_x src tgt srcOut tgtOut f mate e = 0 ∨
      in1734_x src tgt srcOut tgtOut f mate e = 1 := by
  have hg : ∀ v n, in1734_g src tgt srcOut tgtOut f v n = 0 ∨
      in1734_g src tgt srcOut tgtOut f v n = 1 := by
    intro v n
    rcases n with e | q | c <;> simp [in1734_g]
    by_cases h : c.1 = v <;> simp [h]
  unfold in1734_x
  split_ifs <;> first | (simp; done) | (rcases hg _ (mate (.inl e)) with h | h <;> rw [h] <;> simp)

theorem in1734_edge
    (mate : in1734_Node src tgt srcOut tgtOut f → in1734_Node src tgt srcOut tgtOut f)
    (hadj : ∀ n, (in1734_G src tgt srcOut tgtOut f).Adj n (mate n))
    (hinv : ∀ n, mate (mate n) = n) (e : E) (v : V) :
    in1734_g src tgt srcOut tgtOut f v (mate (.inl e))
      + (if h : srcOut e = tgtOut e then
          in1734_g src tgt srcOut tgtOut f v (mate (.inr (.inl ⟨e, h⟩))) else 0)
    = (if src e = v then (if srcOut e then 1 - in1734_x src tgt srcOut tgtOut f mate e
          else in1734_x src tgt srcOut tgtOut f mate e) else 0)
      + (if tgt e = v then (if tgtOut e then 1 - in1734_x src tgt srcOut tgtOut f mate e
          else in1734_x src tgt srcOut tgtOut f mate e) else 0) := by
  have h1 := hadj (.inl e)
  by_cases h : srcOut e = tgtOut e
  · unfold in1734_x
    rw [dif_pos h, dif_pos h]
    rcases hm : mate (.inl e) with e' | q' | c
    · rw [hm] at h1; exact absurd h1 (in1734_adj_PP _ _ _ _ _ _ _)
    · rw [hm] at h1
      have hq := in1734_adj_PQ _ _ _ _ _ _ _ h1
      obtain rfl : q' = ⟨e, h⟩ := Subtype.ext hq
      have h2 : mate (.inr (.inl ⟨e, h⟩)) = .inl e := by rw [← hm, hinv]
      rw [h2]
      simp only [in1734_g, h.symm]
      split_ifs <;> simp
    · rw [hm] at h1
      rcases in1734_adj_PC _ _ _ _ _ _ _ h1 with hc | ⟨hne, _⟩
      swap
      · exact absurd h hne
      have h3 := hadj (.inr (.inl ⟨e, h⟩))
      rcases hm2 : mate (.inr (.inl ⟨e, h⟩)) with e' | q' | c'
      · rw [hm2] at h3
        have he := in1734_adj_PQ _ _ _ _ _ _ _ h3.symm
        simp only at he
        subst he
        have := hinv (.inr (.inl ⟨e, h⟩))
        rw [hm2, hm] at this
        simp at this
      · rw [hm2] at h3; exact absurd h3 (in1734_adj_QQ _ _ _ _ _ _ _)
      · rw [hm2] at h3
        have hc' := in1734_adj_QC _ _ _ _ _ _ _ h3
        simp only at hc'
        simp only [in1734_g, hc, hc', h.symm]
        split_ifs <;> simp_all
  · unfold in1734_x
    rw [dif_neg h, dif_neg h]
    rcases hm : mate (.inl e) with e' | q' | c
    · rw [hm] at h1; exact absurd h1 (in1734_adj_PP _ _ _ _ _ _ _)
    · rw [hm] at h1
      have hq := in1734_adj_PQ _ _ _ _ _ _ _ h1
      exact absurd (hq ▸ q'.2) h
    · rw [hm] at h1
      simp only [in1734_g]
      have ht : tgtOut e = !srcOut e := by
        revert h; cases srcOut e <;> cases tgtOut e <;> simp
      rw [ht]
      have hPC := in1734_adj_PC _ _ _ _ _ _ _ h1
      clear hadj hinv h1 hm ht h
      rcases hPC with hc | ⟨_, hc⟩ <;> rw [hc] <;> cases srcOut e <;> grind

end

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

theorem in1734_sum_subtype {E : Type*} [Fintype E] (p : E → Prop) [DecidablePred p]
    (F : {e : E // p e} → ℤ) :
    ∑ e : E, (if h : p e then F ⟨e, h⟩ else 0) = ∑ q : {e : E // p e}, F q := by
  calc ∑ e : E, (if h : p e then F ⟨e, h⟩ else 0)
      = ∑ e : E, if p e then (if h : p e then F ⟨e, h⟩ else 0) else 0 := by
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> rfl
    _ = ∑ q : {e : E // p e}, (if h : p q.1 then F ⟨q.1, h⟩ else 0) := by
        rw [← Finset.sum_filter]; exact Finset.sum_subtype _ (by simp) _
    _ = _ := by apply Finset.sum_congr rfl; intro q _; rw [dif_pos q.2]

theorem in1734_sum_g (v : V) :
    ∑ n : in1734_Node src tgt srcOut tgtOut f, in1734_g src tgt srcOut tgtOut f v n
      = (in1734_k src tgt srcOut tgtOut f v : ℤ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [in1734_g, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem in1734_count
    (mate : in1734_Node src tgt srcOut tgtOut f → in1734_Node src tgt srcOut tgtOut f)
    (hadj : ∀ n, (in1734_G src tgt srcOut tgtOut f).Adj n (mate n))
    (hinv : ∀ n, mate (mate n) = n) (v : V) :
    (in1734_k src tgt srcOut tgtOut f v : ℤ) =
      ∑ e : E, (in1734_g src tgt srcOut tgtOut f v (mate (.inl e))
        + (if h : srcOut e = tgtOut e then
            in1734_g src tgt srcOut tgtOut f v (mate (.inr (.inl ⟨e, h⟩))) else 0)) := by
  have h2 : ∑ n, in1734_g src tgt srcOut tgtOut f v (mate n)
      = ∑ n, in1734_g src tgt srcOut tgtOut f v n :=
    Equiv.sum_comp (Function.Involutive.toPerm mate hinv) (in1734_g src tgt srcOut tgtOut f v)
  have h3 : ∀ c, in1734_g src tgt srcOut tgtOut f v (mate (.inr (.inr c))) = 0 := by
    intro c
    have := hadj (.inr (.inr c))
    rcases hm : mate (.inr (.inr c)) with e | q | c'
    · simp [in1734_g]
    · simp [in1734_g]
    · rw [hm] at this; exact absurd this (in1734_adj_CC _ _ _ _ _ _ _)
  have hs := in1734_sum_subtype (fun e => srcOut e = tgtOut e)
    (fun q => in1734_g src tgt srcOut tgtOut f v (mate (.inr (.inl q))))
  rw [← in1734_sum_g, ← h2, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib,
    hs]
  simp [h3]

end

theorem in1734_extract {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (M : (in1734_G src tgt srcOut tgtOut f).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ x : E → ℤ, (∀ e, x e = 0 ∨ x e = 1) ∧
      ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v =
        6 * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
  have hex : ∀ n, ∃ w, M.Adj n w ∧ ∀ y, M.Adj n y → y = w := fun n => hM.1 (hM.2 n)
  choose mate hm hu using hex
  have hinv : ∀ n, mate (mate n) = n := fun n => (hu (mate n) n (hm n).symm).symm
  have hadj : ∀ n, (in1734_G src tgt srcOut tgtOut f).Adj n (mate n) := fun n => M.adj_sub (hm n)
  refine ⟨in1734_x src tgt srcOut tgtOut f mate, in1734_x_01 src tgt srcOut tgtOut f mate, ?_⟩
  intro v
  have hk := in1734_k_spec src tgt srcOut tgtOut f hf hflow v
  have hc := in1734_count src tgt srcOut tgtOut f mate hadj hinv v
  rw [Finset.sum_congr rfl (fun e _ => in1734_edge src tgt srcOut tgtOut f mate hadj hinv e v)]
    at hc
  set x := in1734_x src tgt srcOut tgtOut f mate
  have hA : ∑ e : E, ((if src e = v then (if srcOut e then 6 - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then 6 - f e else f e) else 0))
      = 6 * (∑ e : E, ((if src e = v then (if srcOut e then (1 : ℤ) else 0) else 0)
        + (if tgt e = v then (if tgtOut e then (1 : ℤ) else 0) else 0)))
        - bidirected_multigraph_net_flow src tgt srcOut tgtOut f v := by
    rw [bidirected_multigraph_net_flow, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  have hB : ∑ e : E, ((if src e = v then (if srcOut e then 1 - x e else x e) else 0)
        + (if tgt e = v then (if tgtOut e then 1 - x e else x e) else 0))
      = (∑ e : E, ((if src e = v then (if srcOut e then (1 : ℤ) else 0) else 0)
        + (if tgt e = v then (if tgtOut e then (1 : ℤ) else 0) else 0)))
        - bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
    rw [bidirected_multigraph_net_flow, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    split_ifs <;> ring
  rw [hA] at hk
  rw [hB] at hc
  linarith

/-- A 5-edge-connected bidirected multigraph with a balanced nowhere-zero Z/6Z-flow admits a binary edge assignment whose net flow at every vertex is (1/6) of the net flow of f. -/
theorem five_edge_connected_balanced_mod_six_flow_has_binary_solution
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      5 ≤ (bidirected_multigraph_edge_cut src tgt S).card)
    (hf : ∀ e, 1 ≤ f e ∧ f e ≤ 5)
    (hflow : ∀ v, (6 : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Even (Finset.univ.filter fun e => srcOut e = tgtOut e ∧ Odd (f e)).card) :
    ∃ x : E → ℤ,
      (∀ e, x e = 0 ∨ x e = 1) ∧
      ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v =
        6 * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
  classical
  obtain ⟨M, hM⟩ := in1734_perfect_matching_of_fractional_odd_cut
    (in1734_G src tgt srcOut tgtOut f) (in1734_y src tgt srcOut tgtOut f)
    (in1734_y_nonneg src tgt srcOut tgtOut f hf)
    (fun a b h => by by_contra h'; exact h h')
    (in1734_y_colsum src tgt srcOut tgtOut f hf hflow)
    (fun C hC => in1734_cut src tgt srcOut tgtOut f hconn hf hflow hbal C hC)
  exact in1734_extract src tgt srcOut tgtOut f hf hflow M hM
