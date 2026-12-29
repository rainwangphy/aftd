import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergStep
import AFTD.Kb.Tcs.OrderTypeHomogeneousNoAlternation
import AFTD.Kb.Tcs.OrderTypeHomogeneousEvenCycle
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_endpoint_reduction

Topic: combinatorics   Node: 0738560cd4de

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the insertion criterion on separated assignments.

In dimension 2D start with a strictly separated set of grants and retain a sublist. For every discarded grant assume that D+1 retained grants of its color follow it cyclically with a strict failure in between successive ones for every weak separation on the full list. Then every weak separation on the sublist retains nonnegativity on all discarded grants.
-/

open scoped Fin.CommRing
set_option maxHeartbeats 3000000

private theorem alternating_tverberg_reduction_swings {d n m : ℕ}
    (P : Fin n → Prop) (u v : Fin m → Fin n) (Z : Finset (Fin m))
    (hu : ∀ b ∈ Z, ¬ P (u b)) (hv : ∀ b ∈ Z, P (v b))
    (hle : ∀ b, u b ≤ v b) (hsep : ∀ b c, b < c → v b < u c)
    (hvar : ¬ ∃ f : Fin (d+2) ↪o Fin n, ∀ j, P (f j) ↔ j.val % 2 = 1) :
    Z.card ≤ (d+1)/2 := by
  by_contra! hZ
  let q : Fin (d+2) → Fin Z.card := fun j => ⟨j.val / 2, by omega⟩
  let b (j : Fin (d+2)) := Z.orderEmbOfFin rfl (q j)
  have hmem (j : Fin (d+2)) : b j ∈ Z := Z.orderEmbOfFin_mem rfl (q j)
  let f (j : Fin (d+2)) := if j.val % 2 = 1 then v (b j) else u (b j)
  have hs : StrictMono f := by
    intro j k hjk
    have hvjk : j.val < k.val := hjk
    by_cases hq : j.val / 2 = k.val / 2
    · have hb : b j = b k := congrArg (Z.orderEmbOfFin rfl) (show q j = q k from Fin.ext hq)
      have hlt : u (b k) < v (b k) :=
        lt_of_le_of_ne (hle _) fun he => hu _ (hmem k) (he.symm ▸ hv _ (hmem k))
      simp only [f, if_neg (show j.val % 2 ≠ 1 by omega),
        if_pos (show k.val % 2 = 1 by omega), hb]
      exact hlt
    · have hbk : b j < b k :=
        (Z.orderEmbOfFin rfl).strictMono (show q j < q k from Fin.lt_def.mpr (by dsimp [q]; omega))
      have hleft : f j ≤ v (b j) := by unfold f; split <;> first | exact hle _ | exact le_rfl
      have hright : u (b k) ≤ f k := by unfold f; split <;> first | exact hle _ | exact le_rfl
      exact lt_of_le_of_lt hleft (lt_of_lt_of_le (hsep _ _ hbk) hright)
  apply hvar
  refine ⟨OrderEmbedding.ofStrictMono f hs, fun j => ?_⟩
  change P (f j) ↔ j.val % 2 = 1
  by_cases h : j.val % 2 = 1
  · simp only [f, if_pos h, h, iff_true]
    exact hv _ (hmem j)
  · simp only [f, if_neg h, h, iff_false]
    exact hu _ (hmem j)

/-- In dimension 2D start with a strictly separated set of grants and retain a sublist. For every discarded grant assume that D+1 retained grants of its color follow it cyclically with a strict failure in between successive ones for every weak separation on the full list. Then every weak separation on the sublist retains nonnegativity on all discarded grants. -/
theorem alternating_tverberg_endpoint_reduction {D m r : ℕ} [NeZero m]
    (p : Fin m → Fin (2*D) → ℝ) (hp : is_order_type_homogeneous (2*D) m p)
    (P Q : Fin m → Fin r → Prop) (sub : ∀ j i, Q j i → P j i)
    (L : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (a : Fin r → ℝ)
    (ht : ∀ x, ∑ i, (L i x - a i) < 0)
    (hs : ∀ j i, P j i → a i < L i (p j))
    (blocks : ∀ j i, P j i → ¬ Q j i → ∃ v : Fin (D+1) → Fin m,
      (∀ k, Q (v k + j) i) ∧
      ∀ (G : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (c : Fin r → ℝ),
      (∀ x, ∑ l, (G l x - c l) < 0) → (∀ h l, P h l → c l ≤ G l (p h)) →
      ∀ k l, k < l → ∃ t, v k < t ∧ t < v l ∧ G i (p (t+j)) < c i)
    (F : Fin r → (Fin (2*D) → ℝ) →L[ℝ] ℝ) (b : Fin r → ℝ)
    (hf : ∀ x, ∑ i, (F i x - b i) < 0)
    (hq : ∀ j i, Q j i → b i ≤ F i (p j)) :
    ∀ j i, P j i → b i ≤ F i (p j) := by
  classical
  by_contra! he
  obtain ⟨x,u,hxu,hbad⟩ := he
  let S := Finset.univ.filter (fun z : Fin m × Fin r => P z.1 z.2)
  let w (z : Fin m × Fin r) := L z.2 (p z.1) - a z.2
  let g (z : Fin m × Fin r) := F z.2 (p z.1) - b z.2 - w z
  have pos (z) (hz : z ∈ S) : 0 < w z := sub_pos.mpr (hs _ _ (Finset.mem_filter.mp hz).2)
  have xu : (x,u) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxu⟩
  have bad : g (x,u) < 0 := sub_neg.mpr ((sub_neg.mpr hbad).trans (pos _ xu))
  obtain ⟨t,pt,ok,⟨j,i⟩,mem,_,zero⟩ := alternating_tverberg_step S w g
    (fun z hz => (pos z hz).le) (fun z hz e => ((pos z hz).ne' e).elim) ⟨_,xu,bad⟩
  have lt : t < 1 := by
    have ew := ok _ xu
    have le : t*g (x,u) > g (x,u) := by
      have h : w (x,u) + g (x,u) < 0 := by change w (x,u) + (F u (p x) - b u - w (x,u)) < 0; linarith
      linarith
    exact lt_of_not_ge fun h => le.not_ge (by simpa using mul_le_mul_of_nonpos_right h bad.le)
  let G (l) := (1-t) • L l + t • F l
  let c (l) := (1-t) * a l + t * b l
  have ev (l z) : G l z - c l = (1-t)*(L l z - a l) + t*(F l z - b l) := by
    simp [G,c]
    ring
  have on (h l) : G l (p h) - c l = w (h,l) + t*g (h,l) := by
    rw [ev]; simp only [w,g]; ring
  have good (h l) (e : P h l) : c l ≤ G l (p h) := by
    rw [← sub_nonneg,on]
    exact ok _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩)
  have total z : ∑ l, (G l z - c l) < 0 := by
    simp_rw [ev]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_neg (mul_neg_of_pos_of_neg (sub_pos.mpr lt) (ht z))
      (mul_neg_of_pos_of_neg pt (hf z))
  have strict (h l) (e : Q h l) : c l < G l (p h) := by
    rw [← sub_pos,ev]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr lt) (sub_pos.mpr (hs h l (sub _ _ e))))
      (mul_nonneg pt.le (sub_nonneg.mpr (hq h l e)))
  have hit : G i (p j) = c i := sub_eq_zero.mp ((on j i).trans zero)
  obtain ⟨v,hv,hblock⟩ := blocks j i (Finset.mem_filter.mp mem).2
    (fun e => (strict j i e).ne hit.symm)
  have inter (l : Fin (D+1)) : ∃ t : Fin m, t ≤ v l ∧ G i (p (t+j)) ≤ c i ∧
      (∀ k : Fin (D+1), k < l → v k < t) := by
    by_cases h : l.val = 0
    · refine ⟨0,Fin.zero_le _,by simpa using hit.le,fun k hk => ?_⟩
      have := Fin.lt_def.mp hk; omega
    let k : Fin (D+1) := ⟨l.val-1,by omega⟩
    obtain ⟨t,hk,hl,hneg⟩ := hblock G c total good k l (Fin.lt_def.mpr (by dsimp [k]; omega))
    refine ⟨t,hl.le,hneg.le,?_⟩
    intro q hq'
    have hqk : q ≤ k := Fin.le_def.mpr (by have := Fin.lt_def.mp hq'; dsimp [k]; omega)
    rcases lt_or_eq_of_le hqk with h|rfl
    · obtain ⟨_,h1,h2,_⟩ := hblock G c total good q k h
      exact (h1.trans h2).trans hk
    · exact hk
  choose u' hu' hn' sep using inter
  have hom : is_order_type_homogeneous (2*D) m (fun k => p (k+j)) := by
    have hm := NeZero.pos m
    cases m with
    | zero => omega
    | succ m => exact order_type_homogeneous_even_cycle (show Even (2*D) from ⟨D,two_mul _⟩) _ hp j
  have bound := alternating_tverberg_reduction_swings (d := 2*D)
    (fun k => c i < G i (p (k+j))) u' v Finset.univ (fun l _ => (hn' l).not_gt)
    (fun l _ => strict _ _ (hv l)) hu' (fun k l h => sep l k h)
    (order_type_homogeneous_no_alternation _ hom (G i) (c i))
  rw [Finset.card_univ,Fintype.card_fin] at bound
  omega
