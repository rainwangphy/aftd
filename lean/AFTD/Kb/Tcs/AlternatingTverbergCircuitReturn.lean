import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergCircuitPair
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_circuit_return

Topic: combinatorics   Node: be18f4f9581a

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Ordered circuit restriction motivated by experiments 91020 and 91043.

On an ordered choice of d+2 homogeneous rows, suppose no test is negative at adjacent samples and in each column successive sampled negatives have at most two roots between them in the full list. If each test has d root rows and their total is negative on every row, some column is negative at two samples exactly three steps apart.
-/

set_option maxHeartbeats 3000000

/-- On an ordered choice of d+2 homogeneous rows, suppose no test is negative at adjacent samples and in each column successive sampled negatives have at most two roots between them in the full list. If each test has d root rows and their total is negative on every row, some column is negative at two samples exactly three steps apart. -/
theorem alternating_tverberg_circuit_return {d m r : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (F : Fin r → (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (R : Fin r → Finset (Fin m)) (hR : ∀ i, (R i).card = d)
    (fz : ∀ i k, k ∈ R i → F i (Matrix.vecCons 1 (p k)) = 0)
    (neg : ∀ k, ∑ i, F i (Matrix.vecCons 1 (p k)) < 0)
    (f : Fin (d+2) ↪o Fin m)
    (apart : ∀ i a b, a < b →
      F i (Matrix.vecCons 1 (p (f a))) < 0 → F i (Matrix.vecCons 1 (p (f b))) < 0 →
      a.val + 1 < b.val)
    (trace : ∀ i a b, a < b →
      F i (Matrix.vecCons 1 (p (f a))) < 0 → F i (Matrix.vecCons 1 (p (f b))) < 0 →
      (∀ c, a < c → c < b → 0 ≤ F i (Matrix.vecCons 1 (p (f c)))) →
      ((R i).filter (fun t => f a < t ∧ t < f b)).card ≤ 2) :
    ∃ (i : Fin r) (a b : Fin (d+2)), b.val = a.val + 3 ∧ F i (Matrix.vecCons 1 (p (f a))) < 0 ∧
      F i (Matrix.vecCons 1 (p (f b))) < 0 := by
  classical
  obtain ⟨i,a,b,ha,hb,na,nb,hit⟩ := alternating_tverberg_circuit_pair p hp F R hR fz neg f
  by_contra none
  let G (x : Fin (d+2)) := F i (Matrix.vecCons 1 (p (f x)))
  let H (x y : Fin (d+2)) := (R i).filter (fun t => f x < t ∧ t < f y)
  have bound (n : ℕ) (x y : Fin (d+2)) (e : y.val - x.val = n)
      (xy : x < y) (nx : G x < 0) (ny : G y < 0) :
      (H x y).card ≤ n ∧ (n % 2 = 1 → (H x y).card + 2 ≤ n) := by
    induction n using Nat.strong_induction_on generalizing x y with
    | h n ih =>
      by_cases mid : ∃ z, x < z ∧ z < y ∧ G z < 0
      · obtain ⟨z,hx,hy,hz⟩ := mid
        have xl := Fin.lt_def.mp hx
        have yl := Fin.lt_def.mp hy
        obtain ⟨l,lo⟩ := ih (z.val-x.val) (by omega) x z rfl hx nx hz
        obtain ⟨r,ro⟩ := ih (y.val-z.val) (by omega) z y rfl hy hz ny
        have sub : H x y ⊆ H x z ∪ H z y := by
          intro t ht
          obtain ⟨mem,left,right⟩ := Finset.mem_filter.mp ht
          rcases lt_trichotomy t (f z) with h|h|h
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨mem,left,h⟩)
          · rw [h] at mem
            exact False.elim (hz.ne (fz i (f z) mem))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem,h,right⟩)
        have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
        have en : n = z.val-x.val + (y.val-z.val) := by omega
        constructor
        · omega
        · rw [en,Nat.add_mod]
          intro h
          rcases (show (z.val-x.val)%2 = 1 ∨ (y.val-z.val)%2 = 1 by omega) with h|h
          · have := lo h
            omega
          · have := ro h
            omega
      · have le : (H x y).card ≤ 2 := trace i x y xy nx ny (by
          intro c l r
          exact le_of_not_gt fun h => mid ⟨c,l,r,h⟩)
        have gap := apart i x y xy nx ny
        have avoid : y.val ≠ x.val+3 := fun h => none ⟨i,x,y,h,nx,ny⟩
        omega
  rcases lt_or_gt_of_ne (show a ≠ b by intro h; subst b; omega) with h|h
  · rw [min_eq_left (Fin.lt_def.mp h).le,max_eq_right (Fin.lt_def.mp h).le,min_eq_left (f.monotone h.le),
      max_eq_right (f.monotone h.le)] at hit
    have le := (bound _ a b rfl h na nb).2 (by have := Fin.lt_def.mp h; omega)
    change (H a b).card = _ at hit
    have := Fin.lt_def.mp h
    omega
  · rw [min_eq_right (Fin.lt_def.mp h).le,max_eq_left (Fin.lt_def.mp h).le,min_eq_right (f.monotone h.le),
      max_eq_left (f.monotone h.le)] at hit
    have le := (bound _ b a rfl h nb na).2 (by have := Fin.lt_def.mp h; omega)
    change (H b a).card = _ at hit
    have := Fin.lt_def.mp h
    omega
