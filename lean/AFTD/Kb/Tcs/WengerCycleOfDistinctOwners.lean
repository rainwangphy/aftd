import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.SimpleGraphCycleOfInjectiveSequence

/-!
# wenger_cycle_of_distinct_owners

Topic: graphs   Node: 94d3e1a68c7f

Provenance: helper lemma. OP-4398, arXiv:2612.38329, (1), (7). Cycle construction via matching labels. Walk assembly adapted from OP-3475.

For a field F, dimension n and k at least two, a closed sequence of k steps along moment directions has a simple cycle of length 2k in the incidence graph if its starting labels are distinct and their translates along the chosen directions to the corresponding levels are distinct.
-/

theorem wenger_cycle_of_distinct_owners {F : Type*} [Field F] {n k : ℕ} (hk : 2 ≤ k)
    (x : ℕ → Fin (n+1) → F) (t : ℕ → F) (hclose : x k = x 0)
    (hx : Set.InjOn x (Set.Iio k))
    (ht : Set.InjOn (fun i (j : Fin (n+1)) => x i j + (t i - x i 0) * t i ^ j.val) (Set.Iio k))
    (hs : ∀ i < k, ∀ j : Fin (n+1), x (i+1) j = x i j + (x (i+1) 0 - x i 0) * t i ^ j.val) :
    ∃ (v : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (p : (wengerGraph n F).Walk v v),
      p.IsCycle ∧ p.length = 2*k := by
  let y (i : ℕ) : Fin (n+1) → F :=
    Fin.cons (α := fun _ => F) (t i) (fun j => t i * x i j.castSucc - x i j.succ)
  have y0 (i : ℕ) : y i 0 = t i := by simp [y]
  have ys (i : ℕ) (j : Fin n) : y i j.succ = t i * x i j.castSucc - x i j.succ := by simp [y]
  have hy : Set.InjOn y (Set.Iio k) := by
    intro a ha b hb hab
    have e : t a = t b := (y0 a).symm.trans ((congrFun hab 0).trans (y0 b))
    apply ht ha hb
    funext j
    induction j using Fin.induction with
    | zero => simp [e]
    | succ j ih =>
      have h' := congrFun hab j.succ
      rw [ys,ys,e] at h'
      simp only [e, Fin.val_succ, Fin.val_castSucc, pow_succ] at ih ⊢
      linear_combination t b * ih - h'
  let f : ℕ → (Fin (n+1) → F) ⊕ (Fin (n+1) → F) :=
    fun i => if i % 2 = 0 then Sum.inr (x (i/2)) else Sum.inl (y (i/2))
  refine ⟨f 0, simple_graph_cycle_of_injective_sequence _ f (2*k) (by omega) ?_ ?_ ?_⟩
  · intro i hi
    by_cases ei : i%2 = 0
    · simp only [f, if_pos ei, if_neg (show (i+1)%2 ≠ 0 by omega),
        show (i+1)/2 = i/2 by omega]
      intro j
      rw [ys,y0]
      ring
    · simp only [f, if_neg ei, if_pos (show (i+1)%2 = 0 by omega),
        show (i+1)/2 = i/2 + 1 by omega]
      intro j
      rw [ys,y0,hs _ (by omega) j.succ,hs _ (by omega) j.castSucc,
        Fin.val_castSucc,Fin.val_succ,pow_succ]
      ring
  · simp [f,hclose]
  · intro i hi j hj hij
    change i < 2*k at hi
    change j < 2*k at hj
    simp only [f] at hij
    split at hij <;> split at hij <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq] at hij
    · have e := hx (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega
    · have e := hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega
