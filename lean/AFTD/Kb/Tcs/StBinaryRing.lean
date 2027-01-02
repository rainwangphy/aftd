import AFTD.Prelude
import AFTD.Kb.Tcs.StBinaryChoice
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# st_binary_ring

Topic: graphs   Node: ecedf17230fc

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md. Compare arXiv:0903.4405 and arXiv:1607.04233 for the general relation between interlacement and circuit partitions. Experiment 103743.

On a spine numbered after a fixed initial cut, mark k positions, each with a specified orientation. Assign binary colors c to the positions of the spine and u to k+1 cyclic labels. Start with c(0) = u(0). Changes along c are allowed only across a marked position, with those two colors prescribed by the orientation of the corresponding consecutive label pair. If the signed inversion matrix is nonsingular, both colorings are constant.
-/

open STBinary

private theorem st_prefix_steps {ι : Type*} [Fintype ι]
    (s : ι → ℕ) (d : ι → ZMod 2)
    (inj : Function.Injective s) (c : ℕ → ZMod 2)
    (ev : ∀ i, d i = c (s i + 1) + c (s i))
    (outside : ∀ t, (∀ i, s i ≠ t) → c (t+1) = c t) (t : ℕ) :
    c t = c 0 + ∑ i, if s i < t then d i else 0 := by
  classical
  induction t with
  | zero => simp
  | succ t ih =>
    have part (i : ι) : (if s i < t + 1 then d i else 0) =
        (if s i < t then d i else 0) + (if s i = t then d i else 0) := by
      split_ifs <;> first | omega | simp
    simp_rw [part]
    rw [Finset.sum_add_distrib, ← add_assoc, ← ih]
    by_cases h : ∃ i, s i = t
    · obtain ⟨i,rfl⟩ := h
      simp only [inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [ev]
      exact (show ∀ a b : ZMod 2, b = a + (b+a) by decide) _ _
    · push Not at h
      simp [h,outside t h]

theorem st_binary_ring {k : ℕ}
    (p : Fin k → Bool → ℕ) (x : Fin k → Bool)
    (inj : Function.Injective (fun i => p i (x i)))
    (det : (invMatrix p x).det ≠ 0)
    (c u : ℕ → ZMod 2) (front : c 0 = u 0)
    (outside : ∀ t, (∀ i, p i (x i) ≠ t) → c (t+1) = c t)
    (last : ∀ t, k ≤ t → u (t+1) = u t)
    (pairs : ∀ i, c (p i (x i)) = (if x i then u (i.val+1) else u i.val) ∧
      c (p i (x i)+1) = (if x i then u i.val else u (i.val+1))) :
    (∀ t, c t = c 0) ∧ (∀ t, u t = u 0) := by
  let s := fun i => p i (x i)
  let d := fun i : Fin k => u (i.val+1) + u i.val
  have pc (t : ℕ) : c t = c 0 + ∑ i, if s i < t then d i else 0 := by
    refine st_prefix_steps s d inj c ?_ outside t
    intro i
    simp only [s,d,(pairs i).1,(pairs i).2]
    split <;> first | rfl | exact add_comm _ _
  have pu (t : ℕ) : u t = u 0 + ∑ i : Fin k, if i.val < t then d i else 0 := by
    refine st_prefix_steps Fin.val d Fin.val_injective u (fun _ => rfl) ?_ t
    intro j hj
    refine last j (le_of_not_gt fun h => ?_)
    exact hj ⟨j,h⟩ rfl
  have twice : ∀ a : ZMod 2, a + a = 0 := by decide
  have ker : (invMatrix p x).mulVec d = 0 := by
    funext i
    have entry (j : Fin k) : invMatrix p x i j * d j =
        ((if s j < s i then d j else 0) + (if j.val < i.val then d j else 0)) +
          (if j = i then (if x i then d i else 0) else 0) := by
      rcases lt_trichotomy j i with h|h|h
      · have hn := inj.ne h.ne
        change s j ≠ s i at hn
        have hv : j.val < i.val := h
        rcases lt_or_gt_of_ne hn with a|a
        · simp [invMatrix,invEntry,show p j (x j) < p i (x i) from a,
            h,h.ne.symm,h.ne,hv,h.not_gt,s,twice,
            show ¬ p i (x i) < p j (x j) from a.not_gt]
        · simp [invMatrix,invEntry,h,h.ne.symm,h.ne,hv,h.not_gt,s,
            show p i (x i) < p j (x j) from a,
            show ¬ p j (x j) < p i (x i) from a.not_gt]
      · subst j
        cases hx : x i <;> simp [invMatrix, invEntry, hx]
      · have hv : ¬ j.val < i.val := h.not_gt
        simp [invMatrix,invEntry,s,h,h.ne,h.ne.symm,hv,h.not_gt]
    change (∑ j, invMatrix p x i j * d j) = 0
    simp_rw [entry]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have left : c (s i) = u i.val + (if x i then d i else 0) := by
      simp only [s,(pairs i).1,d]
      split
      · exact (show ∀ a b : ZMod 2, b = a + (b+a) by decide) _ _
      · simp
    rw [pc (s i),front,pu i.val] at left
    exact (show ∀ a b e f : ZMod 2, a+b = a+e+f → b+e+f=0 by decide) _ _ _ _ left
  have dz : d = 0 := Matrix.eq_zero_of_mulVec_eq_zero det ker
  exact ⟨fun t => by simpa [dz] using pc t, fun t => by simpa [dz] using pu t⟩
