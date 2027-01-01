import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeableOfEnvyFree
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# binary_hit_consensus_first_surplus

Topic: fair_division   Node: 9422e527c1db

Provenance: original. Related work: OP-4563, IN-3550, related to arXiv:2610.14994. First obstruction to a consensus approach for binary hit valuations. Compare binary_additive_consensus_full_budget. Experiment 94103 motivated using a small number of blocks.

For every positive deletion budget c, let n exceed (c+1) squared and be at least the binomial coefficient choosing c+1 from (c+1) squared. On m=cn+1 goods there are n normalized monotone valuations, each equal to one on sets meeting a personal set of at most n goods and zero otherwise. There is an envy-free and envy-freeable allocation giving each agent value one. Yet in every partition into n slots, some agent strictly prefers a slot a to another slot b even after any deletion of at most c goods from a.
-/

set_option maxHeartbeats 1200000

open Finset in
/-- For every positive deletion budget c, let n exceed (c+1) squared and be at least the binomial coefficient choosing c+1 from (c+1) squared. On m=cn+1 goods there are n normalized monotone valuations, each equal to one on sets meeting a personal set of at most n goods and zero otherwise. There is an envy-free and envy-freeable allocation giving each agent value one. Yet in every partition into n slots, some agent strictly prefers a slot a to another slot b even after any deletion of at most c goods from a. -/
theorem binary_hit_consensus_first_surplus {c n m : ℕ}
    (hc : 0 < c) (hn : (c+1)^2 < n) (rows : ((c+1)^2).choose (c+1) ≤ n)
    (hm : m = c*n+1) :
    ∃ v : Fin n → Finset (Fin m) → ℝ,
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) ∧
      (∀ i, ∃ L : Finset (Fin m), L.card ≤ n ∧
        ∀ S : Finset (Fin m), v i S = if (S ∩ L).Nonempty then 1 else 0) ∧
      (∃ A : Fin m → Fin n, allocation_is_envy_freeable v A ∧
        (∀ i, v i (allocation_bundle A i) = 1) ∧
        ∀ i j, v i (allocation_bundle A j) ≤ v i (allocation_bundle A i)) ∧
      ∀ A : Fin m → Fin n, ∃ i a b, ∀ R ⊆ allocation_bundle A a, R.card ≤ c →
        v i (allocation_bundle A b) < v i (allocation_bundle A a \ R) := by
  classical
  let B := (c+1)^2
  let k := (n-1)/(c+1)
  have pos : 0 < n := by omega
  have capacity : m ≤ B*k := by
    have low : n ≤ (c+1) + (c+1)*k := by
      have eq := Nat.mod_add_div (n-1) (c+1)
      have small := Nat.mod_lt (n-1) (show 0 < c+1 by omega)
      unfold k
      omega
    unfold B
    nlinarith only [hm, hn, Nat.mul_le_mul_left (c+1) low]
  have cap : (c+1)*k + 1 ≤ n := by
    have h : (c+1)*k ≤ n-1 := Nat.mul_div_le _ _
    omega
  have size : c+1 ≤ B := by
    unfold B
    nlinarith
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin B × Fin k) by simpa using capacity)
  let block : Fin m → Fin B := fun g => (e g).1
  let P := powersetCard (c+1) (univ : Finset (Fin B))
  have pc : P.card = B.choose (c+1) := by
    unfold P
    rw [card_powersetCard,card_univ,Fintype.card_fin]
  have : Nonempty ↥P := by
    obtain ⟨S,hS⟩ := card_pos.mp (show 0 < P.card by rw [pc]; exact Nat.choose_pos size)
    exact ⟨⟨S,hS⟩⟩
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥P ≤ Fintype.card (Fin n) by
      rw [Fintype.card_coe, Fintype.card_fin, pc]
      exact rows)
  let K : Fin n → Finset (Fin B) := fun i => (Function.invFun index i).val
  have ks (i) : (K i).card = c+1 :=
    (mem_powersetCard.mp (Function.invFun index i).property).2
  have nm : n ≤ m := by
    have h := Nat.mul_le_mul_right n (show 1 ≤ c from hc)
    rw [one_mul] at h
    omega
  let p : Fin n ↪ Fin m := Fin.castLEEmb nm
  let D (i : Fin n) := univ.filter fun g => block g ∈ K i
  let L (i : Fin n) := insert (p i) (D i)
  have sparse (i) : (L i).card ≤ n := by
    have incl : (D i).image e ⊆ K i ×ˢ (univ : Finset (Fin k)) := by
      intro y hy
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      exact mem_product.mpr ⟨(mem_filter.mp hg).2,mem_univ _⟩
    have h := card_le_card incl
    rw [card_image_of_injective _ e.injective,card_product,ks,card_univ,Fintype.card_fin] at h
    exact (card_insert_le (p i) (D i)).trans ((Nat.add_le_add_right h 1).trans cap)
  let v (i : Fin n) (S : Finset (Fin m)) : ℝ := if (S ∩ L i).Nonempty then 1 else 0
  refine ⟨v,?_,fun i => ⟨L i,sparse i,fun _ => rfl⟩,?_,?_⟩
  · intro i
    have z : v i ∅ = 0 := by simp [v]
    refine ⟨z,le_of_eq z.symm,?_⟩
    intro S T sub
    by_cases h : (S ∩ L i).Nonempty
    · have h' := h.mono (inter_subset_inter sub (Subset.refl (L i)))
      simp [v,h,h']
    · simp only [v,if_neg h]
      split <;> norm_num
  · have : Nonempty (Fin n) := ⟨⟨0,pos⟩⟩
    let A : Fin m → Fin n := Function.invFun p
    have own (i) : v i (allocation_bundle A i) = 1 := by
      refine if_pos ⟨p i,mem_inter.mpr ⟨?_,mem_insert_self _ _⟩⟩
      exact mem_filter.mpr ⟨mem_univ _, Function.leftInverse_invFun p.injective i⟩
    have ef (i j) : v i (allocation_bundle A j) ≤ v i (allocation_bundle A i) := by
      rw [own]
      unfold v
      split <;> norm_num
    exact ⟨A,allocation_is_envy_freeable_of_envy_free _ _ ef,own,ef⟩
  intro A
  obtain ⟨a,_,large⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s:=univ) (f:=A) (n:=c) (fun g _ => mem_univ _)
    (by simp only [card_univ,Fintype.card_fin,hm]; rw [Nat.mul_comm n c]; omega)
  change c < (allocation_bundle A a).card at large
  obtain ⟨T,ta,tc⟩ := exists_subset_card_eq (show c+1 ≤ (allocation_bundle A a).card from large)
  obtain ⟨J,tj,jc⟩ := Finset.exists_superset_card_eq
    (show (T.image block).card ≤ c+1 from card_image_le.trans tc.le)
    (show c+1 ≤ Fintype.card (Fin B) by simpa using size)
  let r : ↥P := ⟨J,mem_powersetCard.mpr ⟨subset_univ _,jc⟩⟩
  let i := index r
  have ki : K i = J := by
    unfold K i
    rw [Function.leftInverse_invFun index.injective r]
  have tl : T ⊆ L i := by
    intro g hg
    refine mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))
    rw [ki]
    exact tj (mem_image_of_mem block hg)
  have missing : ∃ b : Fin n, b ∉ (L i).image A := by
    by_contra! h
    have incl : univ ⊆ insert a ((L i \ T).image A) := by
      intro b _
      obtain ⟨g,hg,rfl⟩ := mem_image.mp (h b)
      by_cases t : g ∈ T
      · exact mem_insert.mpr (.inl ((mem_filter.mp (ta t)).2))
      · exact mem_insert.mpr (.inr (mem_image_of_mem A (mem_sdiff.mpr ⟨hg,t⟩)))
    have bad := (card_le_card incl).trans (card_insert_le _ _)
    have hi : ((L i \ T).image A).card ≤ (L i).card - (c+1) := by
      rw [← tc,← card_sdiff_of_subset tl]
      exact card_image_le
    rw [card_univ,Fintype.card_fin] at bad
    have := sparse i
    omega
  obtain ⟨b,hb⟩ := missing
  have zero : v i (allocation_bundle A b) = 0 := by
    apply if_neg
    rintro ⟨g,hg⟩
    obtain ⟨ab,gl⟩ := mem_inter.mp hg
    exact hb (mem_image.mpr ⟨g,gl,(mem_filter.mp ab).2⟩)
  refine ⟨i,a,b,?_⟩
  intro R _ lim
  have need : ¬T ⊆ R := by
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨g,hg,ng⟩ := not_subset.mp need
  have hit : v i (allocation_bundle A a \ R) = 1 :=
    if_pos ⟨g,mem_inter.mpr ⟨mem_sdiff.mpr ⟨ta hg,ng⟩,tl hg⟩⟩
  rw [zero,hit]
  norm_num
