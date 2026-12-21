import AFTD.Prelude
import AFTD.Kb.Tcs.VertexWeightedBurningNumberAttained
import AFTD.Kb.Tcs.DirectedWeightedDistUniformShortWalk
import AFTD.Kb.Tcs.VertexWeightedBurningNumber
import AFTD.Kb.Tcs.DirectedWeightedDist
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# op_3811_cube_root_delay_counterexamples

Topic: graphs   Node: aad8297d1fa4

Provenance: original. Related work: arXiv:2612.24508, Question 5.2 (cube-root regime). Specialize the construction and terminal-pair obstruction of Section 3.2, Theorem 1.3, using exact integer parameters at the endpoint omitted from its power-law statement.

For every natural number q ≥ 2 there exist a finite vertex type V, a connected simple graph G on V and a positive integer W such that W = 2q + 1, the number n of vertices is q²W, W³ ≤ 7n, and the vertex-weighted burning number of G for constant delay W is strictly greater than the ceiling of the square root of nW.
-/

set_option maxHeartbeats 1000000
open SimpleGraph

namespace BurningColumns

abbrev Site (q : ℕ) := Fin (q*q) × Fin (2*q+1)

/-- A row of paths joined at their midpoints. -/
def graph (q : ℕ) : SimpleGraph (Site q) where
  Adj x y := (x.1 = y.1 ∧ (pathGraph (2*q+1)).Adj x.2 y.2) ∨
    (x.2.val = q ∧ y.2.val = q ∧ (pathGraph (q*q)).Adj x.1 y.1)
  symm := ⟨by
    rintro x y (⟨e,h⟩ | ⟨s,t,h⟩)
    · exact .inl ⟨e.symm,h.symm⟩
    · exact .inr ⟨t,s,h.symm⟩⟩
  loopless := ⟨by
    rintro x (⟨_,h⟩ | ⟨_,_,h⟩) <;> exact h.ne rfl⟩

theorem connected (q : ℕ) (hq : 2 ≤ q) : (graph q).Connected := by
  let mid : Fin (2*q+1) := ⟨q, by omega⟩
  let spine : pathGraph (q*q) →g graph q :=
    ⟨fun i => (i,mid), fun {_ _} h => .inr ⟨rfl,rfl,h⟩⟩
  let col (i : Fin (q*q)) : pathGraph (2*q+1) →g graph q :=
    ⟨fun j => (i,j), fun {_ _} h => .inl ⟨rfl,h⟩⟩
  have : Nonempty (Site q) := ⟨⟨⟨0, by positivity⟩,mid⟩⟩
  constructor
  rintro ⟨i,u⟩ ⟨j,v⟩
  exact ((pathGraph_preconnected _ u mid).map (col i)).trans
    (((pathGraph_preconnected _ i j).map spine).trans
      ((pathGraph_preconnected _ mid v).map (col j)))

/-- Every change of column costs a step in addition to reaching the midpoint. -/
theorem project {q : ℕ} {x y : Site q} (p : (graph q).Walk x y) :
    (x.2.val ≤ y.2.val + p.length ∧ y.2.val ≤ x.2.val + p.length) ∧
    (x.1 ≠ y.1 → q+1 ≤ y.2.val + p.length ∧ y.2.val+1 ≤ q + p.length) := by
  induction p with
  | nil => simp
  | @cons x z y e p ih =>
    rw [Walk.length_cons]
    rcases e with ⟨eq,step⟩ | ⟨s,t,_⟩
    · rw [pathGraph_adj] at step
      refine ⟨by omega, fun h => ?_⟩
      have := ih.2 (fun he => h (eq.trans he))
      omega
    · exact ⟨by omega, fun _ => by omega⟩

abbrev Label (q : ℕ) := Fin (q*q) × Fin 2 × Fin 2

/-- The second coordinate is a color. Equal colors are separated by at least 2q-1. -/
def mark {q : ℕ} (hq : 2 ≤ q) (t : Label q) : Site q :=
  (t.1, ⟨if t.2.2.val = 0 then t.2.1.val else 2*q-1 + t.2.1.val, by split <;> omega⟩)

theorem coord {q : ℕ} (hq : 2 ≤ q) (t : Label q) :
    (mark hq t).2.val = if t.2.2.val = 0 then t.2.1.val else 2*q-1+t.2.1.val := rfl

theorem locate {q : ℕ} (hq : 2 ≤ q) {x : Site q} {t : Label q}
    (p : (graph q).Walk x (mark hq t)) (hp : p.length < q) :
    x.1 = t.1 ∧ x.2.val ≤ (mark hq t).2.val + p.length ∧
      (mark hq t).2.val ≤ x.2.val + p.length := by
  refine ⟨?_,(project p).1⟩
  by_contra h
  have := (project p).2 h
  rw [coord] at this
  split at this <;> omega

theorem same {q : ℕ} (hq : 2 ≤ q) {x : Site q} {s t : Label q}
    (p : (graph q).Walk x (mark hq s)) (r : (graph q).Walk x (mark hq t))
    (hp : p.length < q) (hr : r.length < q)
    (hc : s.2.1 = t.2.1 ∨ (p.length = 0 ∧ r.length = 0)) : s = t := by
  obtain ⟨hs,a,b⟩ := locate hq p hp
  obtain ⟨ht,c,d⟩ := locate hq r hr
  rw [coord] at a b c d
  refine Prod.ext (hs.symm.trans ht) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;>
    by_cases es : s.2.2.val = 0 <;> by_cases et : t.2.2.val = 0 <;>
    simp [es, et] at a b c d <;> rcases hc with hcol | hzero <;> omega

end BurningColumns

namespace BurningColumns

/-- Give each ignition one slot, and an extra slot only if it can transmit. -/
def slot {B L : ℕ} (i : Fin B) (c : Fin 2) : Fin B ⊕ Fin L :=
  if h : i.val < L ∧ c.val = 1 then Sum.inr ⟨i.val,h.1⟩ else Sum.inl i

theorem slot_eq {B L : ℕ} {i j : Fin B} {c d : Fin 2}
    (e : slot (L:=L) i c = slot j d) : i = j ∧ (c = d ∨ L ≤ i.val) := by
  unfold slot at e
  split_ifs at e <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
    Fin.mk.injEq] at e <;> omega

theorem shortage (q : ℕ) (hq : 2 ≤ q) :
    let W : ℕ+ := ⟨2*q+1,by omega⟩
    q * W.val < vertex_weighted_burning_number (graph q) (fun _ => W) := by
  intro W
  let B := vertex_weighted_burning_number (graph q) (fun _ => W)
  let L := q * W.val - W.val
  obtain ⟨x,hx⟩ := vertex_weighted_burning_number_attained (graph q) (fun _ => W)
  change ∀ y, ∃ i : Fin B, directed_weighted_dist (graph q) (fun _ => W) (x i) y ≤
    (B - 1 - i.val : ℕ∞) at hx
  by_contra! hb
  change B ≤ q * W.val at hb
  choose idx hit using fun t : Label q => hx (mark hq t)
  choose p cost using fun t : Label q => directed_weighted_dist_uniform_short_walk (graph q) W (hit t)
  have small (t : Label q) : (p t).length < q := by
    by_contra! big
    have h := Nat.mul_le_mul_right W.val big
    have := cost t
    have := W.pos
    have : 0 < q * W.val := Nat.mul_pos (by omega) W.pos
    omega
  have late (t : Label q) (hl : L ≤ (idx t).val) : (p t).length = 0 := by
    by_contra h
    have h' := Nat.mul_le_mul_right W.val (show 1 ≤ (p t).length by omega)
    rw [one_mul] at h'
    have := cost t
    have := W.pos
    unfold L at hl
    omega
  let f : Label q → Fin B ⊕ Fin L := fun t => slot (idx t) t.2.1
  have inj : Function.Injective f := by
    intro s t e
    obtain ⟨eq, hc⟩ := slot_eq e
    have ex : x (idx t) = x (idx s) := congrArg x eq.symm
    have lift : ∀ y (r : (graph q).Walk y (mark hq t)), y = x (idx s) →
        r.length < q → (s.2.1 = t.2.1 ∨ ((p s).length = 0 ∧ r.length = 0)) → s = t := by
      rintro _ r rfl hr h
      exact same hq (p s) r (small s) hr h
    apply lift _ (p t) ex (small t)
    exact hc.imp_right (fun h => ⟨late s h, late t (eq ▸ h)⟩)
  have card := Fintype.card_le_of_injective f inj
  simp only [Label, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum] at card
  have bound := card.trans (Nat.add_le_add hb (le_refl L))
  change q*q * (2*2) ≤ q*(2*q+1) + (q*(2*q+1)-(2*q+1)) at bound
  have mul : q * (2*q+1) = 2*(q*q)+q := by ring
  rw [mul] at bound
  have : q ≤ q*q := by nlinarith
  omega

end BurningColumns

theorem op_3811_cube_root_delay_counterexamples (q : ℕ) (hq : 2 ≤ q) :
    ∃ (V : Type) (_inst : Fintype V) (G : SimpleGraph V) (W : ℕ+),
      G.Connected ∧ W.val = 2*q + 1 ∧ Fintype.card V = q^2 * W.val ∧
      W.val^3 ≤ 7 * Fintype.card V ∧
      Nat.ceil (Real.sqrt (Fintype.card V * (W : ℕ))) <
        vertex_weighted_burning_number G (fun _ => W) := by
  let W : ℕ+ := ⟨2*q+1,by omega⟩
  have size : Fintype.card (BurningColumns.Site q) = q^2 * W.val := by
    simp [BurningColumns.Site, W, sq]
  refine ⟨BurningColumns.Site q, inferInstance, BurningColumns.graph q, W,
    BurningColumns.connected q hq, rfl, size, ?_, ?_⟩
  · rw [size]
    have h : W.val ^ 2 ≤ 7 * q ^ 2 := by
      dsimp [W]
      nlinarith
    nlinarith [Nat.mul_le_mul_right W.val h]
  · rw [size]
    have he : ((q^2 * W.val : ℕ) : ℝ) * W.val = ((q * W.val : ℕ) : ℝ)^2 := by
      push_cast
      ring
    rw [he, Real.sqrt_sq (by positivity), Nat.ceil_natCast]
    exact BurningColumns.shortage q hq
