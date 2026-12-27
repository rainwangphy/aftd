import AFTD.Prelude
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# simplicial_boundary_boundary

Topic: combinatorics   Node: e297726226fd

Provenance: helper lemma. step towards hypercube_rips_top_parity_basis

For any finite linearly ordered vertex set V, commutative ring K, simplicial chain c, and face τ, the boundary of the simplicial boundary is zero: ∂(∂(c))(τ) = 0.
-/

namespace RipsGate
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {K : Type*} [CommRing K]

def sgn (K : Type*) [CommRing K] (v : V) (s : Finset V) : K :=
  (-1 : K) ^ (s.filter (· < v)).card

def cut (v : V) (c : Finset V → K) (s : Finset V) : K :=
  if v ∉ s then sgn K v s * c (insert v s) else 0

theorem signSq (v : V) (s : Finset V) : sgn K v s * sgn K v s = 1 := by
  unfold sgn
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private theorem signInc (v w : V) (s : Finset V) (hw : w ∉ s) :
    sgn K v (insert w s) = if w < v then -sgn K v s else sgn K v s := by
  unfold sgn
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hw (mem_filter.mp h).1), pow_succ, mul_neg_one]
  · rfl

private theorem cut_comm (v w : V) (c : Finset V → K) (s : Finset V) :
    cut v (cut w c) s = -cut w (cut v c) s := by
  by_cases hv : v ∈ s
  · simp [cut,hv]
  by_cases hw : w ∈ s
  · simp [cut,hw]
  rcases lt_trichotomy v w with h|rfl|h
  · simp [cut,hv,hw,h.ne,Ne.symm h.ne,signInc _ _ _ hv, signInc _ _ _ hw,h,not_lt.mpr h.le,
      insert_comm v w]; ring
  · simp [cut]
  · simp [cut,hv,hw,h.ne,Ne.symm h.ne,signInc _ _ _ hv, signInc _ _ _ hw,h,not_lt.mpr h.le,
      insert_comm v w]; ring

theorem bd_cut (v : V) (c : Finset V → K) (s : Finset V) :
    simplicial_boundary (cut v c) s = -cut v (simplicial_boundary c) s := by
  change (∑ w, cut w (cut v c) s) = _
  simp_rw [cut_comm _ v c s, Finset.sum_neg_distrib]
  unfold cut
  split
  next h => simp only [simplicial_boundary,sgn, Finset.mul_sum]
  next _ => simp

private theorem twice (c : Finset V → K) (s : Finset V) :
    simplicial_boundary (simplicial_boundary c) s = 0 := by
  let f (p : V × V) := cut p.1 (cut p.2 c) s
  have h : simplicial_boundary (simplicial_boundary c) s = ∑ p : V × V, f p := by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro v _
    change cut v (simplicial_boundary c) s = ∑ w, cut v (cut w c) s
    unfold cut
    split
    next h => simp only [simplicial_boundary,sgn, Finset.mul_sum]
    next _ => simp
  rw [h]
  exact Finset.sum_involution (fun p _ => p.swap)
    (fun p _ => by simp [f, cut_comm p.1 p.2 c s])
    (fun p _ hp he => by
      obtain ⟨x,y⟩ := p
      have : x = y := (congrArg Prod.snd he)
      subst y
      simp [f,cut] at hp)
    (fun p _ => mem_univ _) (fun p _ => Prod.swap_swap p)

end RipsGate

open scoped Classical in
/-- The composition of the simplicial boundary operator with itself is identically zero: ∂² = 0. -/
theorem simplicial_boundary_boundary {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V]
    {K : Type*} [CommRing K] (c : Finset V → K) (τ : Finset V) :
    simplicial_boundary (simplicial_boundary c) τ = 0 := RipsGate.twice c τ
