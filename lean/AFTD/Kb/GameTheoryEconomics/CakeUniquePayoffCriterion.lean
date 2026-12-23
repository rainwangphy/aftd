import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeRationalIndependenceCriterion
import AFTD.Kb.GameTheoryEconomics.CakeCountableOrderAutomorphismCriterion
import AFTD.Kb.GameTheoryEconomics.HasBoundedEnvyFreeIntervalProtocol
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# cake_unique_payoff_criterion

Topic: fair_division   Node: 52d2b37158e0

Provenance: original. Related work: OP-4191. Consequence of cake_rational_independence_criterion. The condition excludes any two distinct allocations of rational shares on a common finite grid with the same total shares per cell and the same vector of own payoffs.

Fix a positive integer n. A deterministic bounded-query protocol on real nonatomic probability cakes giving a complete envy-free division into at most two intervals per agent for all legal replies exists if and only if the following holds. Consider any countable linearly ordered field K and any n order automorphisms E_i of K fixing zero and one, with E_0 the identity. Impose this condition on the family. For every natural m and sequence t from the naturals into K with t(0)=0, t(m+1)=1 and t(j)<t(j+1) for j at most m, consider rational changes a(i,j) for each agent i and natural index j. If their sum over agents is zero for each j at most m, and for each i the sum of a(i,j) times E_i(t(j+1)) minus a(i,j) times E_i(t(j)) for j from 0 through m is zero, then all changes for j at most m vanish. Then there exist a natural number m, a sequence t from the naturals to K weakly increasing from t(0)=0 to t(m)=1, and owners o from Fin m to Fin n with at most two indices per owner. For all i,j the sum of E_i(t(l+1)) minus E_i(t(l)) over indices l owned by j is at most the corresponding sum over indices owned by i.
-/

namespace CakePay
noncomputable section
open Finset
variable {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {E : Fin n → K ≃o K}

lemma cancel (h : ∀ P : Finset K, P.Nonempty → (∀ z ∈ P, 0 < z ∧ z < 1) →
        ∃ y ∈ P, ∃ c : Fin n, ∀ i ≠ c, E i y ∉
          Submodule.span ℚ (insert 1 (E i '' (↑(P.erase y) : Set K)))) (t : ℕ → K) (P : Finset ℕ)
    (a : Fin n → ℕ → ℚ) (b : Fin n → ℚ)
    (inj : Set.InjOn t (↑P : Set ℕ))
    (inter : ∀ j ∈ P, 0 < t j ∧ t j < 1) (cons : ∀ j ∈ P, ∑ i, a i j = 0)
    (eq : ∀ i, ∑ j ∈ P, a i j • E i (t j) = b i • (1:K)) :
    ∀ i, b i = 0 ∧ ∀ j ∈ P, a i j = 0 := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|ne
    · intro i
      have z := eq i
      simp only [sum_empty,Rat.smul_def,mul_one] at z
      exact ⟨Rat.cast_injective (α:=K) (by simpa only [Rat.cast_zero] using z.symm),by simp⟩
    obtain ⟨_,hy,c,hc⟩ := h (P.image t) (ne.image _) (by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact inter j hj)
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    have non (i) (hi : i ≠ c) : a i k = 0 := by
      by_contra an
      apply hc i hi
      let V := Submodule.span ℚ (insert 1 (E i '' (↑((P.image t).erase (t k)) : Set K)))
      have old : ∑ j ∈ P.erase k, a i j • E i (t j) ∈ V := by
        apply V.sum_mem
        intro j hj
        obtain ⟨jk,pj⟩ := mem_erase.mp hj
        have hne : t j ≠ t k := fun e => jk (inj pj hk e)
        exact V.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _
          (Set.mem_image_of_mem _ (mem_erase.mpr ⟨hne,mem_image_of_mem _ pj⟩))))
      have u : b i • (1:K) ∈ V := V.smul_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      apply (V.smul_mem_iff an).mp
      rw [← eq i,← sum_erase_add _ _ hk] at u
      exact (V.add_mem_iff_right old).mp u
    have vanish (i) : a i k = 0 := by
      by_cases z : i=c
      · subst i
        rw [← cons k hk]
        exact (sum_eq_single c (fun j _ hj => non j hj) (by simp)).symm
      exact non i z
    have prev := ih (P.erase k) (erase_ssubset hk)
      (inj.mono (erase_subset _ _)) (fun j hj => inter j (mem_of_mem_erase hj))
      (fun j hj => cons j (mem_of_mem_erase hj)) (by
        intro i
        have q := eq i
        rwa [← sum_erase_add _ _ hk,vanish,zero_smul,add_zero] at q)
    refine fun i => ⟨(prev i).1,fun j hj => ?_⟩
    by_cases e : j=k
    · rw [e,vanish]
    exact (prev i).2 j (mem_erase.mpr ⟨e,hj⟩)

lemma parts (a : ℕ → ℚ) (v : ℕ → K) (z : v 0 = 0) (m : ℕ) :
    ∑ j ∈ range (m+1), a j • (v (j+1) - v j) =
      a m • v (m+1) - ∑ j ∈ range m, (a (j+1) - a j) • v (j+1) := by
  induction m with
  | zero => simp [z]
  | succ m ih =>
    rw [sum_range_succ,ih,sum_range_succ,smul_sub,sub_smul]
    abel

end
end CakePay

theorem cake_unique_payoff_criterion {n : ℕ} (hn : 0 < n) :
    has_bounded_envy_free_interval_protocol n 2 ↔
    ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Countable K],
      ∀ E : Fin n → K ≃o K, E ⟨0,hn⟩ = OrderIso.refl K →
      (∀ i, E i 0 = 0 ∧ E i 1 = 1) →
      (∀ (m : ℕ) (t : ℕ → K), t 0 = 0 → t (m+1) = 1 → (∀ j ≤ m, t j < t (j+1)) →
        ∀ a : Fin n → ℕ → ℚ, (∀ j ≤ m, ∑ i, a i j = 0) →
          (∀ i, ∑ j ∈ Finset.range (m+1), a i j • (E i (t (j+1)) - E i (t j)) = 0) →
          ∀ i, ∀ j ≤ m, a i j = 0) →
      ∃ (m : ℕ) (t : ℕ → K) (o : Fin m → Fin n), t 0 = 0 ∧ t m = 1 ∧
        (∀ l < m, t l ≤ t (l+1)) ∧
        (∀ i, (Finset.univ.filter fun l => o l = i).card ≤ 2) ∧
        ∀ i j, (∑ l : Fin m, if o l = j then E i (t (l.val+1)) - E i (t l.val) else 0) ≤
          ∑ l : Fin m, if o l = i then E i (t (l.val+1)) - E i (t l.val) else 0 := by
  constructor
  · intro h K _ _ _ _ E e f _
    exact (cake_countable_order_automorphism_criterion hn).mp h K E e f
  intro h
  apply (cake_rational_independence_criterion hn).mpr
  intro K _ _ _ _ E e f free
  apply h K E e f
  intro m t l r strict a cons val
  have lt (i j : ℕ) (ij : i < j) (jm : j ≤ m+1) : t i < t j := by
    induction j,ij using Nat.le_induction with
    | base => exact strict i (by omega)
    | succ j hj ih => exact (ih (by omega)).trans (strict j (by omega))
  have good := CakePay.cancel free (fun k => t (k+1)) (Finset.range m)
    (fun i j => a i (j+1) - a i j) (fun i => a i m) (by
      intro x hx y hy q
      have u := Finset.mem_range.mp hx
      have v := Finset.mem_range.mp hy
      rcases lt_trichotomy x y with w|w|w
      · exact ((lt (x+1) (y+1) (by omega) (by omega)).ne q).elim
      · exact w
      exact ((lt (y+1) (x+1) (by omega) (by omega)).ne q.symm).elim) (by
      intro j hj
      have w := Finset.mem_range.mp hj
      exact ⟨l.symm.trans_lt (lt _ _ (by omega) (by omega)),
        (lt _ _ (by omega) le_rfl).trans_eq r⟩) (by
      intro j hj
      have w := Finset.mem_range.mp hj
      rw [Finset.sum_sub_distrib,cons _ (by omega),cons _ (by omega),sub_self]) (by
      intro i
      have q := CakePay.parts (a i) (fun j => E i (t j)) (by rw [l,(f i).1]) m
      rw [val i,r,(f i).2] at q
      exact (sub_eq_zero.mp q.symm).symm)
  intro i j hj
  induction hj using Nat.decreasingInduction with
  | self => exact (good i).1
  | of_succ j h ih =>
    have p := sub_eq_zero.mp ((good i).2 j (Finset.mem_range.mpr h))
    exact p.symm.trans ih
