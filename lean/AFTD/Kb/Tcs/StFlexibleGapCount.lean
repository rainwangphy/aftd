import AFTD.Prelude
import AFTD.Kb.Tcs.StGapCount
import AFTD.Kb.Tcs.StCountSwap

/-!
# st_flexible_gap_count

Topic: graphs   Node: 50ae446a9b8b

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P and Q be symmetric relations on a finite type and K,B,T,L sets. At each k in K the number of P-neighbors in B is at most the number of Q-neighbors in T. Each member of B has two P-neighbors in K and each member of T at most two Q-neighbors there. At vertices of B intersect T outside L each Q-neighbor in K is also a P-neighbor. If T is no larger than B, every member of T has two Q-neighbors in K. For every A contained in K the P-edge count from B minus (T minus L) into A equals the Q-edge count from T minus (B minus L) into A.
-/

open STCount

theorem st_flexible_gap_count {V : Type*} [Fintype V]
    (P Q : V → V → Prop) (p : ∀ ⦃u v⦄, P u v → P v u) (q : ∀ ⦃u v⦄, Q u v → Q v u)
    (K B T L : Set V)
    (bound : ∀ k ∈ K, {a | a ∈ B ∧ P k a}.ncard ≤ {a | a ∈ T ∧ Q k a}.ncard)
    (old : ∀ b ∈ B, {k | k ∈ K ∧ P b k}.ncard = 2)
    (cap : ∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard ≤ 2)
    (keep : ∀ b ∈ B ∩ T, b ∉ L → ∀ a ∈ K, Q b a → P b a)
    (small : T.ncard ≤ B.ncard) :
    (∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard = 2) ∧
    (∀ A ⊆ K, STCount.total P (B \ (T \ L)) A = STCount.total Q (T \ (B \ L)) A) := by
  classical
  have hk : ∀ k ∈ K.toFinset, {a | a ∈ B ∧ P k a}.ncard ≤ {a | a ∈ T ∧ Q k a}.ncard :=
    fun k h => bound k (Set.mem_toFinset.mp h)
  have ht : ∀ b ∈ T.toFinset, {k | k ∈ K ∧ Q b k}.ncard ≤ 2 :=
    fun b h => cap b (Set.mem_toFinset.mp h)
  have lo : STCount.total P K B ≤ STCount.total Q K T := by
    rw [as_sum, as_sum]
    exact Finset.sum_le_sum hk
  have hi : STCount.total Q T K ≤ ∑ _b ∈ T.toFinset, (2 : ℕ) := by
    rw [as_sum]
    exact Finset.sum_le_sum ht
  have src : STCount.total P K B = B.ncard * 2 := by
    rw [st_count_swap P p K B, STCount.const P B K 2 old]
  have dst : (∑ _b ∈ T.toFinset, (2 : ℕ)) = T.ncard * 2 := by
    rw [Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card']
  have flip := st_count_swap Q q K T
  have fill : STCount.total Q T K = ∑ _b ∈ T.toFinset, (2 : ℕ) := by omega
  have equal : STCount.total P K B = STCount.total Q K T := by omega
  rw [as_sum] at fill
  rw [as_sum, as_sum] at equal
  have full : ∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard = 2 :=
    fun b hb => (Finset.sum_eq_sum_iff_of_le ht).mp fill b (Set.mem_toFinset.mpr hb)
  refine ⟨full, ?_⟩
  intro A AK
  have tot := STCount.by_subsets P Q A B T (fun a ha =>
    (Finset.sum_eq_sum_iff_of_le hk).mp equal a (Set.mem_toFinset.mpr (AK ha)))
  -- Only cancel common vertices outside L. Their two neighbors in K coincide.
  have same : STCount.total P (B ∩ (T \ L)) A = STCount.total Q (B ∩ (T \ L)) A := by
    apply STCount.by_subsets
    intro b hb
    have e : {a | a ∈ K ∧ Q b a} = {a | a ∈ K ∧ P b a} :=
      Set.eq_of_subset_of_ncard_le
        (fun a h => ⟨h.1, keep b ⟨hb.1,hb.2.1⟩ hb.2.2 a h.1 h.2⟩)
        (by rw [old b hb.1, full b hb.2.1])
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    by_cases ha : a ∈ A
    · simpa only [Set.mem_setOf_eq, ha, AK ha, true_and] using (Set.ext_iff.mp e a).symm
    · simp [ha]
  have part (D : V → V → Prop) (X Y : Set V) :
      STCount.total D X A = STCount.total D (X \ Y) A + STCount.total D (X ∩ Y) A := by
    rw [← STCount.add D _ _ _ (by exact Set.disjoint_sdiff_inter), Set.sdiff_union_inter]
  have inter : T ∩ (B \ L) = B ∩ (T \ L) :=
    Set.Subset.antisymm (fun _ h => ⟨h.2.1,h.1,h.2.2⟩) (fun _ h => ⟨h.2.1,h.1,h.2.2⟩)
  rw [st_count_swap P p A B, st_count_swap Q q A T,
    part P B (T \ L), part Q T (B \ L), inter, same] at tot
  exact Nat.add_right_cancel tot
