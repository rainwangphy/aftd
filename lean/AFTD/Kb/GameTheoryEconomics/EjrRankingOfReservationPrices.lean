import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrDiscountedCompletion
import AFTD.Kb.GameTheoryEconomics.EjrRealizeReservedGroups
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_ranking_of_reservation_prices

Topic: social_choice   Node: 5edcfbe6f21a

Provenance: original. Related work: OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Propositions 7 and 8 for single-size charging and the adjacent-size guarantee, and arXiv:2612.35194 pp. 2–3 for the open ranking question. The contribution here is a single fixed payment across many deadlines after crediting promised approvals.

Let A be any approval profile on n voters and m candidates, P a predicate on the natural numbers, S a sequence of voter sets indexed by natural numbers starting at zero, d a nondecreasing function from natural numbers to natural numbers, and p a nonnegative rational price for each voter. For every natural k ≤ m with P(k) suppose that the sum of prices plus d(k) is strictly less than k+1. For every such k, every natural r ≥ 1 and every r-cohesive group G at k, suppose there is a nonempty subset F of G such that for each voter i in F there exists a function u from natural numbers to natural numbers with u(0) ≤ p(i) times the size of F, u(d(k)) ≥ r and the following condition. For each natural v < d(k), either u(v+1) ≤ u(v), or i belongs to S(v), u(v+1) ≤ u(v)+1 and u(v+1) is at most the number of candidates approved by everyone in S(v). Then there exists a permutation of Fin m giving each candidate its zero-based rank such that, for every k ≤ m with P(k), the set of candidates of rank less than k satisfies EJR at size k.
-/

open Finset
set_option maxHeartbeats 1800000 in

theorem ejr_ranking_of_reservation_prices {n m : ℕ}
    (A : Fin n → Finset (Fin m)) (P : ℕ → Prop)
    (S : ℕ → Finset (Fin n)) (d : ℕ → ℕ) (mon : Monotone d)
    (p : Fin n → ℚ) (pos : ∀ i, 0 ≤ p i)
    (budget : ∀ k, k ≤ m → P k → (∑ i, p i) + d k < (k : ℚ) + 1)
    (fund : ∀ k, k ≤ m → P k → ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
      ∃ F ⊆ G, F.Nonempty ∧ ∀ i ∈ F, ∃ u : ℕ → ℕ,
        (u 0 : ℚ) ≤ p i * F.card ∧ r ≤ u (d k) ∧
        ∀ v < d k, u (v+1) ≤ u v ∨ (i ∈ S v ∧ u (v+1) ≤ u v + 1 ∧
          u (v+1) ≤ (Finset.univ.filter fun c => ∀ w ∈ S v, c ∈ A w).card)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  classical
  let path (k r : ℕ) (i : Fin n) (b : ℕ) := ∃ u : ℕ → ℕ,
    u 0 ≤ r-b ∧ r ≤ u (d k) ∧ ∀ v < d k, u (v+1) ≤ u v ∨ (i ∈ S v ∧ u (v+1) ≤ u v + 1 ∧
      u (v+1) ≤ (univ.filter fun c => ∀ w ∈ S v, c ∈ A w).card)
  let bonus (k r : ℕ) (i : Fin n) := Nat.findGreatest (path k r i) r
  have realize (k r : ℕ) (i : Fin n) : path k r i (bonus k r i) :=
    Nat.findGreatest_spec (P := path k r i) (Nat.zero_le r)
      ⟨fun _ => r,by simp,le_rfl,fun _ _ => Or.inl le_rfl⟩
  let needs (k r : ℕ) (F : Finset (Fin n)) := F.Nonempty ∧
    r ≤ (univ.filter fun c => ∀ i ∈ F, c ∈ A i).card ∧
    ∀ i ∈ F, (r : ℚ) ≤ (bonus k r i : ℚ) + p i * F.card
  obtain ⟨W,small,service⟩ := ejr_discounted_completion A needs bonus p pos
    (fun _ _ _ h => ⟨h.1,h.2.1⟩) (fun _ _ _ h => h.2.2)
  obtain ⟨V,vm,step⟩ := ejr_realize_reserved_groups A W S
  let U (k : ℕ) := (V (d k)).filter fun c => ∃ j ≤ k, j ≤ m ∧ P j ∧ c ∈ V (d j)
  have um : Monotone U := by
    intro j k jk c hc
    obtain ⟨h,l,lj,lm,pl,cl⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨vm (mon jk) h,l,lj.trans jk,lm,pl,cl⟩
  have eq (k : ℕ) (km : k ≤ m) (pk : P k) : U k = V (d k) :=
    Subset.antisymm (filter_subset _ _) fun c h => mem_filter.mpr ⟨h,k,le_rfl,km,pk,h⟩
  have cap (k : ℕ) (km : k ≤ m) (pk : P k) : (V (d k)).card ≤ k := by
    have lt : (W.card : ℚ) + d k < (k : ℚ) + 1 :=
      lt_of_le_of_lt (add_le_add small (le_refl _)) (budget k km pk)
    have : W.card + d k < k + 1 := by exact_mod_cast lt
    exact (step (d k)).1.trans (Nat.le_of_lt_succ this)
  have cost (k : ℕ) (km : k ≤ m) : (U k).card ≤ k := by
    let D := (range (k+1)).filter P
    by_cases ne : D.Nonempty
    · let l := D.max' ne
      have lp : l ∈ D := max'_mem D ne
      have lk := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp lp).1)
      have sub : U k ⊆ V (d l) := by
        intro c hc
        obtain ⟨_,j,jk,_,pj,cj⟩ := mem_filter.mp hc
        exact vm (mon (le_max' D j (mem_filter.mpr
          ⟨mem_range.mpr (Nat.lt_succ_of_le jk),pj⟩))) cj
      exact (card_le_card sub).trans ((cap l (lk.trans km) (mem_filter.mp lp).2).trans lk)
    have empty : U k = ∅ := by
      apply eq_empty_of_forall_notMem
      intro c hc
      obtain ⟨_,j,jk,_,pj,_⟩ := mem_filter.mp hc
      exact ne ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le jk),pj⟩⟩
    simp [empty]
  apply ejr_ranking_from_cores A P U um cost
  intro k km pk r hr G gc
  obtain ⟨F,fg,ne,price⟩ := fund k km pk r hr G gc
  have common : r ≤ (univ.filter fun c => ∀ i ∈ F, c ∈ A i).card := by
    apply gc.2.trans
    apply card_le_card
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,fun i fi => (mem_filter.mp hc).2 i (fg fi)⟩
  have paid (i : Fin n) (fi : i ∈ F) : (r : ℚ) ≤ (bonus k r i : ℚ) + p i * F.card := by
    obtain ⟨u,init,last,valid⟩ := price i fi
    by_cases h : u 0 ≤ r
    · have high : r - u 0 ≤ bonus k r i :=
        Nat.le_findGreatest (P := path k r i) (Nat.sub_le ..) ⟨u,by omega,last,valid⟩
      have up : (r : ℚ) ≤ (bonus k r i : ℚ) + u 0 := by
        exact_mod_cast (show r ≤ bonus k r i + u 0 by omega)
      exact up.trans (add_le_add (le_refl _) init)
    have big : (r : ℚ) ≤ u 0 := by exact_mod_cast (le_of_not_ge h)
    exact (big.trans init).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
  obtain ⟨i,fi,rep⟩ := service k r F ⟨ne,common,paid⟩
  obtain ⟨u,init,last,valid⟩ := realize k r i
  refine ⟨i,fg fi,?_⟩
  rw [eq k km pk]
  exact last.trans ((step (d k)).2 i u (init.trans (by omega)) valid)
