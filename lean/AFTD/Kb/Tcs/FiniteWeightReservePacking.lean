import AFTD.Prelude

/-!
# finite_weight_reserve_packing

Topic: graphs   Node: c21f41270d89

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Greedy assignment to input primes with room for rounding.

Let S and J be finite sets of naturals, with nonnegative real weights w on S and nonnegative real capacities c on J. For each r in S, suppose the total weight of smaller elements of S is strictly less than the sum over p in J of the positive parts of c(p)−w(r). Then some map a on naturals takes S into J with total weight sent to each p in J at most c(p).
-/

theorem finite_weight_reserve_packing (S J : Finset ℕ) (w c : ℕ → ℝ)
    (hw : ∀ r ∈ S, 0 ≤ w r) (hc : ∀ p ∈ J, 0 ≤ c p)
    (reserve : ∀ r ∈ S, (∑ t ∈ S.filter (fun t => t < r), w t) <
      ∑ p ∈ J, max (c p - w r) 0) :
    ∃ a : ℕ → ℕ, (∀ r ∈ S, a r ∈ J) ∧
      ∀ p ∈ J, (∑ r ∈ S.filter (fun r => a r = p), w r) ≤ c p := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨id,by simp,by simpa using hc⟩
  | insert r S hs ih =>
    have hr : r ∉ S := fun h => (hs _ h).false
    have sub : S ⊆ insert r S := Finset.subset_insert _ _
    have res (t : ℕ) (ht : t ∈ S) :
        (∑ k ∈ S.filter (fun k => k < t), w k) < ∑ p ∈ J, max (c p - w t) 0 := by
      have h := reserve t (sub ht)
      simpa only [Finset.filter_insert,if_neg (hs _ ht).not_gt] using h
    obtain ⟨a,ha,cap⟩ := ih (fun t ht => hw _ (sub ht)) res
    let load (p : ℕ) := ∑ k ∈ S.filter (fun t => a t = p), w k
    have place : ∃ p ∈ J, w r + load p ≤ c p := by
      by_contra! h
      have lr (p : ℕ) (hp : p ∈ J) : max (c p - w r) 0 ≤ load p := by
        exact max_le (by linarith [h _ hp])
          (Finset.sum_nonneg fun t ht => hw _ (sub (Finset.mem_filter.mp ht).1))
      have eq : (insert r S).filter (fun t => t < r) = S := by
        rw [Finset.filter_insert,if_neg (lt_irrefl r),Finset.filter_eq_self.mpr hs]
      have hres := reserve r (Finset.mem_insert_self _ _)
      rw [eq] at hres
      apply hres.not_ge
      refine le_trans (Finset.sum_le_sum lr) ?_
      exact le_of_eq (Finset.sum_fiberwise_of_maps_to ha w)
    obtain ⟨p,hp,hfit⟩ := place
    let b := Function.update a r p
    have hb (t : ℕ) (ht : t ∈ S) : b t = a t :=
      Function.update_of_ne (hs _ ht).ne _ _
    refine ⟨b,?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simpa [b] using hp
      rw [hb t ht]
      exact ha _ ht
    intro q hq
    have eq : S.filter (fun t => b t = q) = S.filter (fun t => a t = q) :=
      Finset.filter_congr fun t ht => by rw [hb t ht]
    rw [Finset.filter_insert,eq,show b r = p by simp [b]]
    split
    next h =>
      subst q
      rw [Finset.sum_insert (fun h => hr (Finset.mem_filter.mp h).1)]
      exact hfit
    exact cap q hq
