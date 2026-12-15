import AFTD.Prelude
import AFTD.Kb.Tcs.FiveEdgeConnectedBalancedModSixFlowHasBinarySolution
import AFTD.Kb.Tcs.BidirectedMultigraphNetFlow
import AFTD.Kb.Tcs.BidirectedMultigraphEdgeCut
import AFTD.Kb.Tcs.BidirectedOrientedNegativeSum
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Weight

/-!
# prescribed_signed_flow_weighted_binary

Topic: graphs   Node: 1fcf14653478

Provenance: helper lemma. OP-3300 on prescribed signed-flow lifts. Generalizing the matching construction of OP-3190, related to arXiv:2612.06685 Appendix A.

For positive integral modulus q, a compatible bidirected modular flow with residues from 1 to q−1 has a binary assignment with divergence equal to that of the flow divided by q, provided every proper nonempty vertex cut has total weight at least q−1, weighting each edge by the minimum of its residue and its complement.
-/

set_option linter.unusedSectionVars false
section
variable (Q : {z : ℤ // 0 < z})

/-- number of core nodes of the gadget at `v` -/
def slift_k {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) (v : V) : ℕ :=
  ((∑ e : E, ((if src e = v then (if srcOut e then Q.val - f e else f e) else 0)
    + (if tgt e = v then (if tgtOut e then Q.val - f e else f e) else 0))) / Q.val).toNat

theorem slift_k_spec {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    (Q.val : ℤ) * (slift_k Q src tgt srcOut tgtOut f v : ℤ) =
      ∑ e : E, ((if src e = v then (if srcOut e then Q.val - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then Q.val - f e else f e) else 0)) := by
  set T := ∑ e : E, ((if src e = v then (if srcOut e then Q.val - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then Q.val - f e else f e) else 0)) with hT
  have h0 : 0 ≤ T := by
    apply Finset.sum_nonneg
    intro e _
    have := hf e
    split_ifs <;> omega
  have h6 : (Q.val : ℤ) ∣ T := by
    have : T = Q.val * (∑ e : E, ((if src e = v then (if srcOut e then (1 : ℤ) else 0) else 0)
        + (if tgt e = v then (if tgtOut e then (1 : ℤ) else 0) else 0)))
        - bidirected_multigraph_net_flow src tgt srcOut tgtOut f v := by
      rw [hT, bidirected_multigraph_net_flow, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e _
      split_ifs <;> ring
    rw [this]
    exact dvd_sub (dvd_mul_right _ _) (hflow v)
  unfold slift_k
  rw [← hT, Int.toNat_of_nonneg (Int.ediv_nonneg h0 Q.property.le), Int.mul_ediv_cancel' h6]
/-- weight of the core side of a half-edge: `1 - f/q` at an outward end, `f/q` at an inward end -/
def slift_w (o : Bool) (fe : ℤ) : ℚ := if o then 1 - (fe : ℚ) / (Q.val : ℚ) else (fe : ℚ) / (Q.val : ℚ)

/-- gadget nodes: one primary node per edge, one secondary node per negative edge
(`srcOut e = tgtOut e`), and `slift_k v` core nodes per vertex -/
abbrev slift_Node {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :=
  E ⊕ {e : E // srcOut e = tgtOut e} ⊕ (Σ v : V, Fin (slift_k Q src tgt srcOut tgtOut f v))

/-- core weight of the primary node of `e` towards the cores of `v` (before dividing by `k v`) -/
def slift_A {V E : Type*} [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) (e : E) (v : V) : ℚ :=
  (if src e = v then slift_w Q (srcOut e) (f e) else 0)
    + (if srcOut e = tgtOut e then 0 else if tgt e = v then slift_w Q (tgtOut e) (f e) else 0)

open Classical in
/-- the fractional perfect matching of the gadget -/
noncomputable def slift_y {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :
    slift_Node Q src tgt srcOut tgtOut f → slift_Node Q src tgt srcOut tgtOut f → ℚ
  | .inl e, .inr (.inl q) => if q.1 = e then 1 - slift_w Q (srcOut e) (f e) else 0
  | .inr (.inl q), .inl e => if q.1 = e then 1 - slift_w Q (srcOut e) (f e) else 0
  | .inl e, .inr (.inr c) =>
      slift_A Q src tgt srcOut tgtOut f e c.1 / (slift_k Q src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inr c), .inl e =>
      slift_A Q src tgt srcOut tgtOut f e c.1 / (slift_k Q src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inl q), .inr (.inr c) =>
      (if tgt q.1 = c.1 then slift_w Q (tgtOut q.1) (f q.1) else 0)
        / (slift_k Q src tgt srcOut tgtOut f c.1 : ℚ)
  | .inr (.inr c), .inr (.inl q) =>
      (if tgt q.1 = c.1 then slift_w Q (tgtOut q.1) (f q.1) else 0)
        / (slift_k Q src tgt srcOut tgtOut f c.1 : ℚ)
  | _, _ => 0

theorem slift_y_symm {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (a b : slift_Node Q src tgt srcOut tgtOut f) :
    slift_y Q src tgt srcOut tgtOut f a b = slift_y Q src tgt srcOut tgtOut f b a := by
  rcases a with e | q | c <;> rcases b with e' | q' | c' <;> simp [slift_y]

theorem slift_y_self {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (a : slift_Node Q src tgt srcOut tgtOut f) :
    slift_y Q src tgt srcOut tgtOut f a a = 0 := by
  rcases a with e | q | c <;> simp [slift_y]

/-- the gadget graph: nodes joined when their weight is nonzero -/
noncomputable def slift_G {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ) :
    SimpleGraph (slift_Node Q src tgt srcOut tgtOut f) where
  Adj a b := slift_y Q src tgt srcOut tgtOut f a b ≠ 0
  symm := ⟨fun a b h => by
    show slift_y Q src tgt srcOut tgtOut f b a ≠ 0
    rw [slift_y_symm]; exact h⟩
  loopless := ⟨fun a h => h (slift_y_self Q src tgt srcOut tgtOut f a)⟩

theorem slift_w_pos (o : Bool) (fe : ℤ) (h : 1 ≤ fe ∧ fe < Q.val) :
    0 < slift_w Q o fe ∧ slift_w Q o fe < 1 := by
  have h1 : (1 : ℚ) ≤ fe := by exact_mod_cast h.1
  have h2 : (fe : ℚ) < Q.val := by exact_mod_cast h.2
  have hp : (0 : ℚ) < Q.val := by exact_mod_cast Q.property
  have hh : 0 < (fe : ℚ) / Q.val := div_pos (by linarith) hp
  have ht : (fe : ℚ) / Q.val < 1 := (div_lt_one hp).mpr h2
  unfold slift_w
  split_ifs <;> constructor <;> linarith

def slift_W (o : Bool) (fe : ℤ) : ℤ := if o then Q.val - fe else fe
def slift_cost (ps qs a b o t : Bool) (fe : ℤ) : ℤ :=
  in1734_sg ps a * slift_W Q o fe + (if o = t then 0 else in1734_sg ps b * slift_W Q t fe)
    + (if o = t then in1734_sg ps qs * (Q.val - slift_W Q o fe) + in1734_sg qs b * slift_W Q t fe else 0)

theorem slift_edge_cases (ps qs a b o t : Bool) (fe : ℤ) (h1 : 1 ≤ fe) (h2 : fe < Q.val) :
    Q.val ≤ slift_cost Q ps qs a b o t fe ∨
    ((slift_cost Q ps qs a b o t fe - Q.val *
      ((if ps then 1 else 0) + (if o = t then (if qs then 1 else 0) else 0))
      - ((if a then slift_W Q o fe else 0) + (if b then slift_W Q t fe else 0))) % 2 = 0 ∧
     (a ≠ b → min fe (Q.val - fe) ≤ slift_cost Q ps qs a b o t fe) ∧
     (a = false → b = false →
        ((if ps then 1 else 0) + (if o = t then (if qs then 1 else 0) else 0) : ℕ) % 2 = 0) ∧
     (a = true → b = true →
        ((if ps then 0 else 1) + (if o = t then (if qs then 0 else 1) else 0) : ℕ) % 2 = 0)) := by
  cases ps <;> cases qs <;> cases a <;> cases b <;> cases o <;> cases t <;>
    simp [slift_cost, in1734_sg, slift_W] <;> omega

theorem slift_cost_nonneg (ps qs a b o t : Bool) (fe : ℤ) (h1 : 1 ≤ fe) (h2 : fe < Q.val) :
    0 ≤ slift_cost Q ps qs a b o t fe := by
  cases ps <;> cases qs <;> cases a <;> cases b <;> cases o <;> cases t <;>
    simp [slift_cost, in1734_sg, slift_W] <;> omega

theorem slift_node_parity (o t : Bool) (fe : ℤ) :
    slift_W Q o fe + slift_W Q t fe + Q.val * (1 + if o = t then 1 else 0)
      + 2 * (if o = t then (if o then fe else -fe) else 0) =
        Q.val * (2 * (if o = true ∧ t = true then 2 else 1)) := by
  cases o <;> cases t <;> simp [slift_W] <;> ring

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

local notation "Nd" => slift_Node Q src tgt srcOut tgtOut f
local notation "kk" => slift_k Q src tgt srcOut tgtOut f
local notation "yy" => slift_y Q src tgt srcOut tgtOut f
local notation "AA" => slift_A Q src tgt srcOut tgtOut f

def slift_qin (m : Nd → Bool) (e : E) : Bool :=
  if h : srcOut e = tgtOut e then m (Sum.inr (Sum.inl ⟨e, h⟩)) else false

def slift_s (m : Nd → Bool) (v : V) : Bool :=
  decide (∃ i : Fin (kk v), m (Sum.inr (Sum.inr ⟨v, i⟩)) = true)

theorem slift_kq (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    (kk v : ℚ) = ∑ e, ((if src e = v then slift_w Q (srcOut e) (f e) else 0)
      + (if tgt e = v then slift_w Q (tgtOut e) (f e) else 0)) := by
  have h := congrArg (Int.cast : ℤ → ℚ) (slift_k_spec Q src tgt srcOut tgtOut f hf hflow v)
  push_cast at h
  have hp : (0 : ℚ) < Q.val := by exact_mod_cast Q.property
  have : (kk v : ℚ) = (1 / (Q.val : ℚ)) * (Q.val * (kk v : ℚ)) := by field_simp
  rw [this, h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  unfold slift_w
  split_ifs <;> field_simp <;> ring

theorem slift_k_ne (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (e : E) (v : V) (h : src e = v ∨ tgt e = v) : (kk v : ℚ) ≠ 0 := by
  rw [slift_kq Q src tgt srcOut tgtOut f hf hflow]
  apply ne_of_gt
  apply Finset.sum_pos'
  · intro e' _
    have a := (slift_w_pos Q (srcOut e') (f e') (hf e')).1
    have b := (slift_w_pos Q (tgtOut e') (f e') (hf e')).1
    split_ifs <;> linarith
  · refine ⟨e, Finset.mem_univ _, ?_⟩
    have a := (slift_w_pos Q (srcOut e) (f e) (hf e)).1
    have b := (slift_w_pos Q (tgtOut e) (f e) (hf e)).1
    rcases h with h | h
    · rw [if_pos h]; split_ifs <;> linarith
    · rw [if_pos h]; split_ifs <;> linarith

theorem slift_A_nonneg (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val) (e : E) (v : V) : 0 ≤ AA e v := by
  have a := (slift_w_pos Q (srcOut e) (f e) (hf e)).1
  have b := (slift_w_pos Q (tgtOut e) (f e) (hf e)).1
  unfold slift_A
  split_ifs <;> linarith

theorem slift_core_total (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v) (v : V) :
    ∑ e, AA e v + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) = (kk v : ℚ) := by
  rw [in1734_sum_sub (fun e => srcOut e = tgtOut e)
    (fun e => if tgt e = v then slift_w Q (tgtOut e) (f e) else 0), ← Finset.sum_add_distrib,
    slift_kq Q src tgt srcOut tgtOut f hf hflow]
  apply Finset.sum_congr rfl
  intro e _
  unfold slift_A
  split_ifs <;> ring

theorem slift_blocks (m : Nd → Bool) :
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
    rw [slift_y_symm]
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

local notation "Nd" => slift_Node Q src tgt srcOut tgtOut f
local notation "kk" => slift_k Q src tgt srcOut tgtOut f
local notation "yy" => slift_y Q src tgt srcOut tgtOut f
local notation "AA" => slift_A Q src tgt srcOut tgtOut f
local notation "ss" => slift_s Q src tgt srcOut tgtOut f
local notation "qq" => slift_qin Q src tgt srcOut tgtOut f

theorem slift_qin_eq (m : Nd → Bool) (q : {e : E // srcOut e = tgtOut e}) :
    m (Sum.inr (Sum.inl q)) = qq m q.1 := by
  simp [slift_qin, q.2]

theorem slift_nosplit (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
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
    = ((∑ e : E, slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) : ℤ) : ℚ) / (Q.val : ℚ) := by
  classical
  have b1 : (∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q)))
      = ∑ e : E, if srcOut e = tgtOut e then
          ((in1734_sg (m (Sum.inl e)) (qq m e) : ℤ) : ℚ) * (1 - slift_w Q (srcOut e) (f e)) else 0 := by
    rw [Finset.sum_comm]
    have : ∀ q : {e : E // srcOut e = tgtOut e}, ∑ e : E,
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q))
        = ((in1734_sg (m (Sum.inl q.1)) (qq m q.1) : ℤ) : ℚ) * (1 - slift_w Q (srcOut q.1) (f q.1)) := by
      intro q
      simp only [slift_y, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
        slift_qin_eq]
    simp only [this]
    exact in1734_sum_sub (fun e => srcOut e = tgtOut e)
      (fun e => ((in1734_sg (m (Sum.inl e)) (qq m e) : ℤ) : ℚ) * (1 - slift_w Q (srcOut e) (f e)))
  have b2 : (∑ e : E, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)))
      = ∑ e : E, (((in1734_sg (m (Sum.inl e)) (ss m (src e)) : ℤ) : ℚ) * slift_w Q (srcOut e) (f e)
          + (if srcOut e = tgtOut e then 0 else
              ((in1734_sg (m (Sum.inl e)) (ss m (tgt e)) : ℤ) : ℚ) * slift_w Q (tgtOut e) (f e))) := by
    apply Finset.sum_congr rfl
    intro e _
    rw [Fintype.sum_sigma]
    have : ∀ v, ∑ i : Fin (kk v), ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr ⟨v, i⟩))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i⟩))
        = ((in1734_sg (m (Sum.inl e)) (ss m v) : ℤ) : ℚ) * AA e v := by
      intro v
      simp only [slift_y, hns]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      by_cases hA : AA e v = 0
      · simp [hA]
      · have hk : (kk v : ℚ) ≠ 0 := by
          apply slift_k_ne Q src tgt srcOut tgtOut f hf hflow e v
          by_contra h
          push Not at h
          apply hA
          unfold slift_A
          simp [h.1, h.2]
        field_simp
    simp only [this]
    unfold slift_A
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    by_cases hn : srcOut e = tgtOut e <;> simp [hn]
  have b3 : (∑ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)))
      = ∑ e : E, if srcOut e = tgtOut e then
          ((in1734_sg (qq m e) (ss m (tgt e)) : ℤ) : ℚ) * slift_w Q (tgtOut e) (f e) else 0 := by
    have : ∀ q : {e : E // srcOut e = tgtOut e}, ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c))
        = ((in1734_sg (qq m q.1) (ss m (tgt q.1)) : ℤ) : ℚ) * slift_w Q (tgtOut q.1) (f q.1) := by
      intro q
      rw [Fintype.sum_sigma]
      have : ∀ v, ∑ i : Fin (kk v),
            ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr ⟨v, i⟩))) : ℤ) : ℚ)
              * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩))
          = if tgt q.1 = v then
              ((in1734_sg (qq m q.1) (ss m v) : ℤ) : ℚ) * slift_w Q (tgtOut q.1) (f q.1) else 0 := by
        intro v
        have hy : ∀ i : Fin (kk v), yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩))
            = (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) / (kk v : ℚ) :=
          fun i => rfl
        simp only [hy, hns, slift_qin_eq]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        by_cases ht : tgt q.1 = v
        · have hk := slift_k_ne Q src tgt srcOut tgtOut f hf hflow q.1 v (Or.inr ht)
          simp only [ht, if_true]
          field_simp
        · simp [ht]
      simp only [this, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    simp only [this]
    exact in1734_sum_sub (fun e => srcOut e = tgtOut e)
      (fun e => ((in1734_sg (qq m e) (ss m (tgt e)) : ℤ) : ℚ) * slift_w Q (tgtOut e) (f e))
  rw [b1, b2, b3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  have hw : ∀ o fe, slift_w Q o fe = (slift_W Q o fe : ℚ) / Q.val := by
    intro o fe
    have hp : (0 : ℚ) < Q.val := by exact_mod_cast Q.property
    unfold slift_w slift_W
    split_ifs <;> push_cast <;> field_simp <;> ring
  have hw' : ∀ o fe, 1 - slift_w Q o fe = ((Q.val : ℚ) - slift_W Q o fe) / Q.val := by
    intro o fe
    have hp : (0 : ℚ) < Q.val := by exact_mod_cast Q.property
    rw [hw]
    field_simp
  simp only [hw']
  simp only [slift_cost, hw]
  push_cast
  split_ifs <;> ring

theorem slift_split (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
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
      (0 : ℚ) ≤ (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) := by
    intro q v
    have b := (slift_w_pos Q (tgtOut q.1) (f q.1) (hf q.1)).1
    split_ifs <;> linarith
  have hkn : ∀ v, (0 : ℚ) ≤ (kk v : ℚ) := fun v => Nat.cast_nonneg _
  have p2 : ∀ e : E, AA e v0 / (kk v0 : ℚ) ≤ ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr c)) := by
    intro e
    rw [Fintype.sum_sigma]
    have hA := slift_A_nonneg Q src tgt srcOut tgtOut f hf e
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => ∑ i' : Fin (kk v),
        ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inr ⟨v, i'⟩))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i'⟩))) (fun v _ => Finset.sum_nonneg fun i' _ =>
        mul_nonneg (hsg0 _ _) (by simp only [slift_y]; exact div_nonneg (hA v) (hkn v)))
      (Finset.mem_univ v0))
    simp only [slift_y]
    rw [← Finset.sum_mul]
    have := hsum (m (Sum.inl e))
    have h0 : 0 ≤ AA e v0 / (kk v0 : ℚ) := div_nonneg (hA v0) (hkn v0)
    nlinarith
  have p3 : ∀ q : {e : E // srcOut e = tgtOut e},
      (if tgt q.1 = v0 then slift_w Q (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ)
        ≤ ∑ c : (Σ v : V, Fin (kk v)),
          ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr c))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr c)) := by
    intro q
    rw [Fintype.sum_sigma]
    refine le_trans ?_ (Finset.single_le_sum (f := fun v => ∑ i' : Fin (kk v),
        ((in1734_sg (m (Sum.inr (Sum.inl q))) (m (Sum.inr (Sum.inr ⟨v, i'⟩))) : ℤ) : ℚ)
            * yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i'⟩))) (fun v _ => Finset.sum_nonneg fun i' _ =>
        mul_nonneg (hsg0 _ _) (by simp only [slift_y]; exact div_nonneg (hT0 q v) (hkn v)))
      (Finset.mem_univ v0))
    have hy : ∀ i : Fin (kk v0), yy (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v0, i⟩))
        = (if tgt q.1 = v0 then slift_w Q (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) :=
      fun i => rfl
    simp only [hy]
    rw [← Finset.sum_mul]
    have := hsum (m (Sum.inr (Sum.inl q)))
    have h0 : 0 ≤ (if tgt q.1 = v0 then slift_w Q (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) :=
      div_nonneg (hT0 q v0) (hkn v0)
    nlinarith
  have htot := slift_core_total Q src tgt srcOut tgtOut f hf hflow v0
  calc (1 : ℚ) = (∑ e, AA e v0 + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v0 then slift_w Q (tgtOut q.1) (f q.1) else 0)) / (kk v0 : ℚ) := by
        rw [htot]; field_simp
    _ = ∑ e, AA e v0 / (kk v0 : ℚ) + ∑ q : {e : E // srcOut e = tgtOut e},
        (if tgt q.1 = v0 then slift_w Q (tgtOut q.1) (f q.1) else 0) / (kk v0 : ℚ) := by
        rw [add_div, Finset.sum_div, Finset.sum_div]
    _ ≤ _ := add_le_add (Finset.sum_le_sum fun e _ => p2 e) (Finset.sum_le_sum fun q _ => p3 q)

end

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

local notation "Nd" => slift_Node Q src tgt srcOut tgtOut f
local notation "kk" => slift_k Q src tgt srcOut tgtOut f
local notation "yy" => slift_y Q src tgt srcOut tgtOut f
local notation "AA" => slift_A Q src tgt srcOut tgtOut f
local notation "ss" => slift_s Q src tgt srcOut tgtOut f
local notation "qq" => slift_qin Q src tgt srcOut tgtOut f

theorem slift_global
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      Q.val - 1 ≤ ∑ e ∈ bidirected_multigraph_edge_cut src tgt S, min (f e) (Q.val - f e))
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Q.val ∣ bidirected_oriented_negative_sum srcOut tgtOut f)
    (m : Nd → Bool)
    (hns : ∀ v (i : Fin (kk v)), m (Sum.inr (Sum.inr ⟨v, i⟩)) = ss m v)
    (hodd : Odd (∑ n : Nd, if m n = true then 1 else 0 : ℕ)) :
    Q.val ≤ ∑ e : E, slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) := by
  classical
  by_contra hlt
  push Not at hlt
  have hnn : ∀ e, 0 ≤ slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) :=
    fun e => slift_cost_nonneg Q _ _ _ _ _ _ _ (hf e).1 (hf e).2
  have hcase := fun e => (slift_edge_cases Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
      (srcOut e) (tgtOut e) (f e) (hf e).1 (hf e).2).resolve_left (by
        intro h
        have := Finset.single_le_sum (f := fun e => slift_cost Q (m (Sum.inl e)) (qq m e)
          (ss m (src e)) (ss m (tgt e)) (srcOut e) (tgtOut e) (f e)) (fun e _ => hnn e)
          (Finset.mem_univ e)
        have this' : slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) ≤ _ := this
        linarith)
  let S : Finset V := Finset.univ.filter (fun v => ss m v = true)
  have hcount : (∑ n : Nd, if m n = true then 1 else 0 : ℕ)
      = ∑ e : E, ((if m (Sum.inl e) = true then 1 else 0)
          + (if srcOut e = tgtOut e then (if qq m e = true then 1 else 0) else 0))
        + ∑ v : V, (if ss m v = true then kk v else 0) := by
    have hQ : ∑ q : {e : E // srcOut e = tgtOut e},
        (if m (Sum.inr (Sum.inl q)) = true then 1 else 0 : ℕ)
        = ∑ e : E, if srcOut e = tgtOut e then (if qq m e = true then 1 else 0) else 0 := by
      simp only [slift_qin_eq]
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
      have hsumk : (Q.val : ℤ) * ∑ v : V, (kk v : ℤ)
          = ∑ e : E, (slift_W Q (srcOut e) (f e) + slift_W Q (tgtOut e) (f e)) := by
        rw [Finset.mul_sum]
        simp only [slift_k_spec Q src tgt srcOut tgtOut f hf hflow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [slift_W]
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
      obtain ⟨r', hr'⟩ := hbal
      unfold bidirected_oriented_negative_sum at hr'
      let D : ℤ := ∑ e : E, if srcOut e = true ∧ tgtOut e = true then (2 : ℤ) else 1
      have htotal : Q.val * ((X : ℤ) + Y) + 2 * (Q.val * r') = Q.val * (2 * D) := by
        rw [hXYz, add_comm (∑ _ : E, _), mul_add, hsumk, ← hr']
        unfold D
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun e _ => slift_node_parity Q (srcOut e) (tgtOut e) (f e)
      have he : (X : ℤ) + Y = 2 * (D - r') := by
        apply mul_left_cancel₀ Q.property.ne'
        linarith only [htotal]
      rcases hodd with ⟨r, hr⟩
      omega
    · have h5 := hconn S (Finset.nonempty_iff_ne_empty.2 hS0) hS1
      unfold bidirected_multigraph_edge_cut at h5
      rw [Finset.sum_filter] at h5
      have hle : (∑ e : E, if ¬ (src e ∈ S ↔ tgt e ∈ S) then min (f e) (Q.val - f e) else 0)
          ≤ ∑ e : E, slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) := by
        apply Finset.sum_le_sum
        intro e _
        split_ifs with h
        · exact hnn e
        · exact (hcase e).2.1 (by
            intro heq
            apply h
            simp [S, heq])
      have hk : Q.val * (∑ v : V, if ss m v = true then (kk v : ℤ) else 0) =
          ∑ e : E, ((if ss m (src e) then slift_W Q (srcOut e) (f e) else 0)
            + (if ss m (tgt e) then slift_W Q (tgtOut e) (f e) else 0)) := by
        rw [← Finset.sum_filter, Finset.mul_sum]
        simp only [slift_k_spec Q src tgt srcOut tgtOut f hf hflow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
        simp [slift_W]
      have heven : (2 : ℤ) ∣ (∑ e : E, slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e))
          (ss m (tgt e)) (srcOut e) (tgtOut e) (f e))
          - Q.val * ((∑ n : Nd, if m n = true then 1 else 0 : ℕ) : ℤ) := by
        rw [hcount]
        push_cast
        rw [mul_add, hk, ← sub_sub, Finset.mul_sum, ← Finset.sum_sub_distrib,
          ← Finset.sum_sub_distrib]
        apply Finset.dvd_sum
        intro e _
        exact Int.dvd_of_emod_eq_zero (hcase e).1
      obtain ⟨r, hr⟩ := hodd
      rw [hr] at heven
      push_cast at heven
      have hd := dvd_add heven (dvd_mul_right (2 : ℤ) (Q.val * r))
      rw [show Q.val * (2 * (r : ℤ) + 1) = Q.val + 2 * (Q.val * r) by ring] at hd
      omega

theorem slift_cut [DecidableEq Nd]
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      Q.val - 1 ≤ ∑ e ∈ bidirected_multigraph_edge_cut src tgt S, min (f e) (Q.val - f e))
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : Q.val ∣ bidirected_oriented_negative_sum srcOut tgtOut f)
    (C : Finset Nd) (hodd : Odd C.card) :
    1 ≤ ∑ a ∈ C, ∑ b ∈ Cᶜ, yy a b := by
  let m : Nd → Bool := fun n => decide (n ∈ C)
  have hm : ∀ a, m a = true ↔ a ∈ C := by intro a; simp [m]
  have h2 := in1734_cut_symm yy (slift_y_symm Q src tgt srcOut tgtOut f) C m hm
  rw [slift_blocks] at h2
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
    have h := slift_split Q src tgt srcOut tgtOut f hf hflow m v i j hi hj
    have hB1 : 0 ≤ (∑ e : E, ∑ q : {e : E // srcOut e = tgtOut e},
          ((in1734_sg (m (Sum.inl e)) (m (Sum.inr (Sum.inl q))) : ℤ) : ℚ)
            * yy (Sum.inl e) (Sum.inr (Sum.inl q))) := by
      apply Finset.sum_nonneg; intro e _
      apply Finset.sum_nonneg; intro q _
      apply mul_nonneg (hsg0 _ _)
      have := (slift_w_pos Q (srcOut e) (f e) (hf e)).2
      simp only [slift_y]
      split_ifs <;> linarith
    linarith
  · have hns : ∀ v (i : Fin (kk v)), m (Sum.inr (Sum.inr ⟨v, i⟩)) = ss m v := by
      intro v i
      push Not at hsp
      cases hmi : m (Sum.inr (Sum.inr ⟨v, i⟩))
      · symm
        simp only [slift_s, decide_eq_false_iff_not]
        rintro ⟨j, hj⟩
        have := hsp v j i hj
        simp [hmi] at this
      · symm
        simp only [slift_s, decide_eq_true_eq]
        exact ⟨i, hmi⟩
    have h3 := slift_nosplit Q src tgt srcOut tgtOut f hf hflow m hns
    have h6 := slift_global Q src tgt srcOut tgtOut f hconn hf hflow hbal m hns
      (by rw [hcardm]; exact hodd)
    have h6q : (Q.val : ℚ) ≤ ((∑ e : E, slift_cost Q (m (Sum.inl e)) (qq m e) (ss m (src e)) (ss m (tgt e))
          (srcOut e) (tgtOut e) (f e) : ℤ) : ℚ) := by exact_mod_cast h6
    have hp : (0 : ℚ) < Q.val := by exact_mod_cast Q.property
    have hlo := (one_le_div hp).mpr h6q
    linarith only [h2, h3, hlo]

end
theorem slift_y_nonneg {V E : Type*} [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (a b : slift_Node Q src tgt srcOut tgtOut f) :
    0 ≤ slift_y Q src tgt srcOut tgtOut f a b := by
  have hw : ∀ (o : Bool) (e : E), 0 < slift_w Q o (f e) ∧ slift_w Q o (f e) < 1 :=
    fun o e => slift_w_pos Q o (f e) (hf e)
  have hA : ∀ (e : E) (v : V), 0 ≤ slift_A Q src tgt srcOut tgtOut f e v := by
    intro e v
    unfold slift_A
    have h1 := hw (srcOut e) e
    have h2 := hw (tgtOut e) e
    split_ifs <;> linarith
  rcases a with e | q | c <;> rcases b with e' | q' | c' <;> simp only [slift_y, le_refl] <;>
    (try refine div_nonneg ?_ (Nat.cast_nonneg _)) <;> (try split_ifs) <;>
    first
      | exact le_refl _
      | exact hA _ _
      | exact (hw _ _).1.le
      | exact sub_nonneg.mpr (hw _ _).2.le

theorem slift_y_colsum {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (b : slift_Node Q src tgt srcOut tgtOut f) :
    ∑ a, slift_y Q src tgt srcOut tgtOut f a b ≤ 1 := by
  classical
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases b with e | q | ⟨v, i⟩
  · have h1 : ∑ e' : E, slift_y Q src tgt srcOut tgtOut f (Sum.inl e') (Sum.inl e) = 0 := by
      simp [slift_y]
    have h2 : ∑ q : {e // srcOut e = tgtOut e},
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inl q)) (Sum.inl e) =
          if srcOut e = tgtOut e then 1 - slift_w Q (srcOut e) (f e) else 0 := by
      by_cases hneg : srcOut e = tgtOut e
      · rw [if_pos hneg, Finset.sum_eq_single (⟨e, hneg⟩ : {e // srcOut e = tgtOut e})]
        · simp [slift_y]
        · intro q _ hq
          simp only [slift_y]
          rw [if_neg]
          intro h
          exact hq (Subtype.ext h)
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [if_neg hneg]
        apply Finset.sum_eq_zero
        intro q _
        simp only [slift_y]
        rw [if_neg]
        intro h
        exact hneg (h ▸ q.2)
    have h3 : ∑ c : (Σ v, Fin (slift_k Q src tgt srcOut tgtOut f v)),
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inl e) =
          ∑ v, slift_A Q src tgt srcOut tgtOut f e v := by
      refine in1734_core_sum (slift_k Q src tgt srcOut tgtOut f)
        (fun v => slift_A Q src tgt srcOut tgtOut f e v) ?_
      intro v hA
      by_cases h : src e = v ∨ tgt e = v
      · exact slift_k_ne Q src tgt srcOut tgtOut f hf hflow e v h
      · rw [not_or] at h
        exact absurd (by simp [slift_A, h.1, h.2]) hA
    have h4 : ∑ v, slift_A Q src tgt srcOut tgtOut f e v =
        slift_w Q (srcOut e) (f e)
          + if srcOut e = tgtOut e then 0 else slift_w Q (tgtOut e) (f e) := by
      unfold slift_A
      rw [Finset.sum_add_distrib]
      by_cases hneg : srcOut e = tgtOut e
      · simp [hneg]
      · simp [hneg]
    rw [h1, h2, h3, h4]
    by_cases hneg : srcOut e = tgtOut e
    · rw [if_pos hneg, if_pos hneg]; linarith
    · rw [if_neg hneg, if_neg hneg]
      have : slift_w Q (srcOut e) (f e) + slift_w Q (tgtOut e) (f e) = 1 := by
        revert hneg
        generalize srcOut e = a
        generalize tgtOut e = b
        rcases a with _ | _ <;> rcases b with _ | _ <;> intro h <;>
          simp [slift_w] at h ⊢
      linarith
  · have h1 : ∑ e' : E, slift_y Q src tgt srcOut tgtOut f (Sum.inl e') (Sum.inr (Sum.inl q)) =
        1 - slift_w Q (srcOut q.1) (f q.1) := by
      simp [slift_y]
    have h2 : ∑ q' : {e // srcOut e = tgtOut e},
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inl q')) (Sum.inr (Sum.inl q)) = 0 := by
      simp [slift_y]
    have h3 : ∑ c : (Σ v, Fin (slift_k Q src tgt srcOut tgtOut f v)),
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inl q)) =
          ∑ v, (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) := by
      refine in1734_core_sum (slift_k Q src tgt srcOut tgtOut f)
        (fun v => if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) ?_
      intro v hv
      refine slift_k_ne Q src tgt srcOut tgtOut f hf hflow q.1 v (Or.inr ?_)
      by_contra h
      exact hv (if_neg h)
    have h4 : ∑ v, (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) =
        slift_w Q (tgtOut q.1) (f q.1) := by
      simp
    have hq := q.2
    rw [h1, h2, h3, h4, hq]
    linarith
  · have hk : (slift_k Q src tgt srcOut tgtOut f v : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Fin.pos i).ne'
    have h1 : ∑ e : E, slift_y Q src tgt srcOut tgtOut f (Sum.inl e) (Sum.inr (Sum.inr ⟨v, i⟩)) =
        (∑ e : E, slift_A Q src tgt srcOut tgtOut f e v)
          / (slift_k Q src tgt srcOut tgtOut f v : ℚ) := by
      rw [Finset.sum_div]; rfl
    have h2 : ∑ q : {e // srcOut e = tgtOut e},
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inl q)) (Sum.inr (Sum.inr ⟨v, i⟩)) =
        (∑ q : {e // srcOut e = tgtOut e},
            (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0))
          / (slift_k Q src tgt srcOut tgtOut f v : ℚ) := by
      rw [Finset.sum_div]; rfl
    have h2' : ∑ q : {e // srcOut e = tgtOut e},
            (if tgt q.1 = v then slift_w Q (tgtOut q.1) (f q.1) else 0) =
        ∑ e : E, if srcOut e = tgtOut e then
          (if tgt e = v then slift_w Q (tgtOut e) (f e) else 0) else 0 :=
      in1734_sub_sum (fun e => srcOut e = tgtOut e)
        (fun e => if tgt e = v then slift_w Q (tgtOut e) (f e) else 0)
    have h3 : ∑ c : (Σ v, Fin (slift_k Q src tgt srcOut tgtOut f v)),
        slift_y Q src tgt srcOut tgtOut f (Sum.inr (Sum.inr c)) (Sum.inr (Sum.inr ⟨v, i⟩)) = 0 := by
      simp [slift_y]
    rw [h1, h2, h2', h3, add_zero, ← add_div, ← Finset.sum_add_distrib]
    have hsum : ∑ e : E, (slift_A Q src tgt srcOut tgtOut f e v
        + if srcOut e = tgtOut e then
          (if tgt e = v then slift_w Q (tgtOut e) (f e) else 0) else 0) =
        (slift_k Q src tgt srcOut tgtOut f v : ℚ) := by
      rw [slift_kq Q src tgt srcOut tgtOut f hf hflow v]
      apply Finset.sum_congr rfl
      intro e _
      unfold slift_A
      split_ifs <;> simp
    rw [hsum, div_self hk]

section
variable {V E : Type*} [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

theorem slift_adj_PP (e e' : E) :
    ¬ (slift_G Q src tgt srcOut tgtOut f).Adj (.inl e) (.inl e') := by
  simp [slift_G, slift_y]

theorem slift_adj_PQ (e : E) (q : {e : E // srcOut e = tgtOut e})
    (h : (slift_G Q src tgt srcOut tgtOut f).Adj (.inl e) (.inr (.inl q))) : q.1 = e := by
  simp only [slift_G, slift_y] at h
  by_contra hne
  exact h (if_neg hne)

theorem slift_adj_PC (e : E) (c : Σ v : V, Fin (slift_k Q src tgt srcOut tgtOut f v))
    (h : (slift_G Q src tgt srcOut tgtOut f).Adj (.inl e) (.inr (.inr c))) :
    c.1 = src e ∨ (srcOut e ≠ tgtOut e ∧ c.1 = tgt e) := by
  simp only [slift_G, slift_y] at h
  by_contra hne
  push Not at hne
  apply h
  have h1 : ¬ src e = c.1 := fun hh => hne.1 hh.symm
  unfold slift_A
  rw [if_neg h1]
  by_cases h2 : srcOut e = tgtOut e
  · simp [h2]
  · have h3 : ¬ tgt e = c.1 := fun hh => hne.2 h2 hh.symm
    simp [h2, h3]

theorem slift_adj_QQ (q q' : {e : E // srcOut e = tgtOut e}) :
    ¬ (slift_G Q src tgt srcOut tgtOut f).Adj (.inr (.inl q)) (.inr (.inl q')) := by
  simp [slift_G, slift_y]

theorem slift_adj_QC (q : {e : E // srcOut e = tgtOut e})
    (c : Σ v : V, Fin (slift_k Q src tgt srcOut tgtOut f v))
    (h : (slift_G Q src tgt srcOut tgtOut f).Adj (.inr (.inl q)) (.inr (.inr c))) :
    c.1 = tgt q.1 := by
  simp only [slift_G, slift_y] at h
  by_contra hne
  apply h
  have h1 : ¬ tgt q.1 = c.1 := fun hh => hne hh.symm
  simp [h1]

theorem slift_adj_CC (c c' : Σ v : V, Fin (slift_k Q src tgt srcOut tgtOut f v)) :
    ¬ (slift_G Q src tgt srcOut tgtOut f).Adj (.inr (.inr c)) (.inr (.inr c')) := by
  simp [slift_G, slift_y]

/-- indicator that a node is a core of `v` -/
def slift_g (v : V) : slift_Node Q src tgt srcOut tgtOut f → ℤ
  | .inr (.inr c) => if c.1 = v then 1 else 0
  | _ => 0

open Classical in
/-- the extracted 0/1 function -/
noncomputable def slift_x
    (mate : slift_Node Q src tgt srcOut tgtOut f → slift_Node Q src tgt srcOut tgtOut f)
    (e : E) : ℤ :=
  if h : srcOut e = tgtOut e then
    (if srcOut e then (if mate (.inl e) = .inr (.inl ⟨e, h⟩) then 1 else 0)
      else (if mate (.inl e) = .inr (.inl ⟨e, h⟩) then 0 else 1))
  else if srcOut e then 1 - slift_g Q src tgt srcOut tgtOut f (src e) (mate (.inl e))
  else 1 - slift_g Q src tgt srcOut tgtOut f (tgt e) (mate (.inl e))

theorem slift_x_01
    (mate : slift_Node Q src tgt srcOut tgtOut f → slift_Node Q src tgt srcOut tgtOut f)
    (e : E) : slift_x Q src tgt srcOut tgtOut f mate e = 0 ∨
      slift_x Q src tgt srcOut tgtOut f mate e = 1 := by
  have hg : ∀ v n, slift_g Q src tgt srcOut tgtOut f v n = 0 ∨
      slift_g Q src tgt srcOut tgtOut f v n = 1 := by
    intro v n
    rcases n with e | q | c <;> simp [slift_g]
    by_cases h : c.1 = v <;> simp [h]
  unfold slift_x
  split_ifs <;> first | (simp; done) | (rcases hg _ (mate (.inl e)) with h | h <;> rw [h] <;> simp)

theorem slift_edge
    (mate : slift_Node Q src tgt srcOut tgtOut f → slift_Node Q src tgt srcOut tgtOut f)
    (hadj : ∀ n, (slift_G Q src tgt srcOut tgtOut f).Adj n (mate n))
    (hinv : ∀ n, mate (mate n) = n) (e : E) (v : V) :
    slift_g Q src tgt srcOut tgtOut f v (mate (.inl e))
      + (if h : srcOut e = tgtOut e then
          slift_g Q src tgt srcOut tgtOut f v (mate (.inr (.inl ⟨e, h⟩))) else 0)
    = (if src e = v then (if srcOut e then 1 - slift_x Q src tgt srcOut tgtOut f mate e
          else slift_x Q src tgt srcOut tgtOut f mate e) else 0)
      + (if tgt e = v then (if tgtOut e then 1 - slift_x Q src tgt srcOut tgtOut f mate e
          else slift_x Q src tgt srcOut tgtOut f mate e) else 0) := by
  have h1 := hadj (.inl e)
  by_cases h : srcOut e = tgtOut e
  · unfold slift_x
    rw [dif_pos h, dif_pos h]
    rcases hm : mate (.inl e) with e' | q' | c
    · rw [hm] at h1; exact absurd h1 (slift_adj_PP Q _ _ _ _ _ _ _)
    · rw [hm] at h1
      have hq := slift_adj_PQ Q _ _ _ _ _ _ _ h1
      obtain rfl : q' = ⟨e, h⟩ := Subtype.ext hq
      have h2 : mate (.inr (.inl ⟨e, h⟩)) = .inl e := by rw [← hm, hinv]
      rw [h2]
      simp only [slift_g, h.symm]
      split_ifs <;> simp
    · rw [hm] at h1
      rcases slift_adj_PC Q _ _ _ _ _ _ _ h1 with hc | ⟨hne, _⟩
      swap
      · exact absurd h hne
      have h3 := hadj (.inr (.inl ⟨e, h⟩))
      rcases hm2 : mate (.inr (.inl ⟨e, h⟩)) with e' | q' | c'
      · rw [hm2] at h3
        have he := slift_adj_PQ Q _ _ _ _ _ _ _ h3.symm
        simp only at he
        subst he
        have := hinv (.inr (.inl ⟨e, h⟩))
        rw [hm2, hm] at this
        simp at this
      · rw [hm2] at h3; exact absurd h3 (slift_adj_QQ Q _ _ _ _ _ _ _)
      · rw [hm2] at h3
        have hc' := slift_adj_QC Q _ _ _ _ _ _ _ h3
        simp only at hc'
        simp only [slift_g, hc, hc', h.symm]
        split_ifs <;> simp_all
  · unfold slift_x
    rw [dif_neg h, dif_neg h]
    rcases hm : mate (.inl e) with e' | q' | c
    · rw [hm] at h1; exact absurd h1 (slift_adj_PP Q _ _ _ _ _ _ _)
    · rw [hm] at h1
      have hq := slift_adj_PQ Q _ _ _ _ _ _ _ h1
      exact absurd (hq ▸ q'.2) h
    · rw [hm] at h1
      simp only [slift_g]
      have ht : tgtOut e = !srcOut e := by
        revert h; cases srcOut e <;> cases tgtOut e <;> simp
      rw [ht]
      have hPC := slift_adj_PC Q _ _ _ _ _ _ _ h1
      clear hadj hinv h1 hm ht h
      rcases hPC with hc | ⟨_, hc⟩ <;> rw [hc] <;> cases srcOut e <;> grind

end

section
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
  (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)

theorem slift_sum_g (v : V) :
    ∑ n : slift_Node Q src tgt srcOut tgtOut f, slift_g Q src tgt srcOut tgtOut f v n
      = (slift_k Q src tgt srcOut tgtOut f v : ℤ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [slift_g, Finset.sum_const_zero, zero_add]
  rw [Fintype.sum_sigma, Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem slift_count
    (mate : slift_Node Q src tgt srcOut tgtOut f → slift_Node Q src tgt srcOut tgtOut f)
    (hadj : ∀ n, (slift_G Q src tgt srcOut tgtOut f).Adj n (mate n))
    (hinv : ∀ n, mate (mate n) = n) (v : V) :
    (slift_k Q src tgt srcOut tgtOut f v : ℤ) =
      ∑ e : E, (slift_g Q src tgt srcOut tgtOut f v (mate (.inl e))
        + (if h : srcOut e = tgtOut e then
            slift_g Q src tgt srcOut tgtOut f v (mate (.inr (.inl ⟨e, h⟩))) else 0)) := by
  have h2 : ∑ n, slift_g Q src tgt srcOut tgtOut f v (mate n)
      = ∑ n, slift_g Q src tgt srcOut tgtOut f v n :=
    Equiv.sum_comp (Function.Involutive.toPerm mate hinv) (slift_g Q src tgt srcOut tgtOut f v)
  have h3 : ∀ c, slift_g Q src tgt srcOut tgtOut f v (mate (.inr (.inr c))) = 0 := by
    intro c
    have := hadj (.inr (.inr c))
    rcases hm : mate (.inr (.inr c)) with e | q | c'
    · simp [slift_g]
    · simp [slift_g]
    · rw [hm] at this; exact absurd this (slift_adj_CC Q _ _ _ _ _ _ _)
  have hs := in1734_sum_subtype (fun e => srcOut e = tgtOut e)
    (fun q => slift_g Q src tgt srcOut tgtOut f v (mate (.inr (.inl q))))
  rw [← slift_sum_g, ← h2, Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.sum_add_distrib,
    hs]
  simp [h3]

end

theorem slift_extract {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hf : ∀ e, 1 ≤ f e ∧ f e < Q.val)
    (hflow : ∀ v, (Q.val : ℤ) ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (M : (slift_G Q src tgt srcOut tgtOut f).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ x : E → ℤ, (∀ e, x e = 0 ∨ x e = 1) ∧
      ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v =
        Q.val * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
  have hex : ∀ n, ∃ w, M.Adj n w ∧ ∀ y, M.Adj n y → y = w := fun n => hM.1 (hM.2 n)
  choose mate hm hu using hex
  have hinv : ∀ n, mate (mate n) = n := fun n => (hu (mate n) n (hm n).symm).symm
  have hadj : ∀ n, (slift_G Q src tgt srcOut tgtOut f).Adj n (mate n) := fun n => M.adj_sub (hm n)
  refine ⟨slift_x Q src tgt srcOut tgtOut f mate, slift_x_01 Q src tgt srcOut tgtOut f mate, ?_⟩
  intro v
  have hk := slift_k_spec Q src tgt srcOut tgtOut f hf hflow v
  have hc := slift_count Q src tgt srcOut tgtOut f mate hadj hinv v
  rw [Finset.sum_congr rfl (fun e _ => slift_edge Q src tgt srcOut tgtOut f mate hadj hinv e v)]
    at hc
  set x := slift_x Q src tgt srcOut tgtOut f mate
  have hA : ∑ e : E, ((if src e = v then (if srcOut e then Q.val - f e else f e) else 0)
        + (if tgt e = v then (if tgtOut e then Q.val - f e else f e) else 0))
      = Q.val * (∑ e : E, ((if src e = v then (if srcOut e then (1 : ℤ) else 0) else 0)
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
  have hmul := congrArg (fun z : ℤ => Q.val * z) hc
  linarith only [hmul, hk]
end

theorem prescribed_signed_flow_weighted_binary
    (q : ℤ) (hq : 0 < q)
    {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]
    (src tgt : E → V) (srcOut tgtOut : E → Bool) (f : E → ℤ)
    (hconn : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      q - 1 ≤ ∑ e ∈ bidirected_multigraph_edge_cut src tgt S, min (f e) (q - f e))
    (hf : ∀ e, 1 ≤ f e ∧ f e < q)
    (hflow : ∀ v, q ∣ bidirected_multigraph_net_flow src tgt srcOut tgtOut f v)
    (hbal : q ∣ bidirected_oriented_negative_sum srcOut tgtOut f) :
    ∃ x : E → ℤ,
      (∀ e, x e = 0 ∨ x e = 1) ∧
      ∀ v, bidirected_multigraph_net_flow src tgt srcOut tgtOut f v =
        q * bidirected_multigraph_net_flow src tgt srcOut tgtOut x v := by
  let Q : {z : ℤ // 0 < z} := ⟨q,hq⟩
  classical
  obtain ⟨M, hM⟩ := in1734_perfect_matching_of_fractional_odd_cut
    (slift_G Q src tgt srcOut tgtOut f) (slift_y Q src tgt srcOut tgtOut f)
    (slift_y_nonneg Q src tgt srcOut tgtOut f hf)
    (fun a b h => by by_contra h'; exact h h')
    (slift_y_colsum Q src tgt srcOut tgtOut f hf hflow)
    (fun C hC => slift_cut Q src tgt srcOut tgtOut f hconn hf hflow hbal C hC)
  exact slift_extract Q src tgt srcOut tgtOut f hf hflow M hM
