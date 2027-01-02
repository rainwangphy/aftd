import AFTD.Prelude
import AFTD.Kb.Tcs.StCountSwap

/-!
# st_gap_count

Topic: graphs   Node: 28107a58f4d1

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Consider two symmetric relations P,Q on a finite type and sets K,B,T. At each k in K the number of P-neighbors in B is at most the number of Q-neighbors in T. Each b in B has two P-neighbors in K, each t in T has at most two Q-neighbors in K, and on B intersect T the latter neighbors are contained in the former. If T is no larger than B, all vertices of T have two Q-neighbors in K, and for every A contained in K the number of P-edges from B minus T into A equals the number of Q-edges from T minus B into A.
-/

open STCount
open scoped Classical

namespace STCount

variable {V : Type*} [Fintype V]

lemma by_subsets (P Q : V → V → Prop) (A B C : Set V)
    (h : ∀ a ∈ A, {b | b ∈ B ∧ P a b}.ncard = {b | b ∈ C ∧ Q a b}.ncard) :
    STCount.total P A B = STCount.total Q A C := by
  rw [as_sum,as_sum]
  exact Finset.sum_congr rfl fun a ha => h a (Set.mem_toFinset.mp ha)

private lemma split (P : V → V → Prop) (B T A : Set V) :
    STCount.total P B A = STCount.total P (B \ T) A + STCount.total P (B ∩ T) A := by
  rw [← STCount.add P _ _ _ (by exact Set.disjoint_sdiff_inter), Set.sdiff_union_inter]

end STCount

theorem st_gap_count {V : Type*} [Fintype V]
    (P Q : V → V → Prop) (p : ∀ ⦃u v⦄, P u v → P v u) (q : ∀ ⦃u v⦄, Q u v → Q v u)
    (K B T : Set V)
    (bound : ∀ k ∈ K, {a | a ∈ B ∧ P k a}.ncard ≤ {a | a ∈ T ∧ Q k a}.ncard)
    (old : ∀ b ∈ B, {k | k ∈ K ∧ P b k}.ncard = 2)
    (cap : ∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard ≤ 2)
    (keep : ∀ b ∈ B ∩ T, ∀ a ∈ K, Q b a → P b a)
    (small : T.ncard ≤ B.ncard) :
    (∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard = 2) ∧
    (∀ A ⊆ K, STCount.total P (B \ T) A = STCount.total Q (T \ B) A) := by
  classical
  have lo : STCount.total P K B ≤ STCount.total Q K T := by
    rw [as_sum,as_sum]
    exact Finset.sum_le_sum fun a ha => bound a (Set.mem_toFinset.mp ha)
  have hi : STCount.total Q T K ≤ ∑ _a ∈ T.toFinset, (2 : ℕ) := by
    rw [as_sum]
    exact Finset.sum_le_sum fun a ha => cap a (Set.mem_toFinset.mp ha)
  have h1 : STCount.total P K B = B.ncard * 2 := by
    rw [st_count_swap P p K B,STCount.const P B K 2 old]
  have h2 : (∑ _a ∈ T.toFinset, (2 : ℕ)) = T.ncard * 2 := by
    rw [Finset.sum_const,smul_eq_mul,Set.ncard_eq_toFinset_card']
  have h3 := st_count_swap Q q K T
  have he : STCount.total Q T K = ∑ _a ∈ T.toFinset, (2 : ℕ) := by omega
  have h4 : STCount.total P K B = STCount.total Q K T := by omega
  have full : ∀ b ∈ T, {k | k ∈ K ∧ Q b k}.ncard = 2 := by
    rw [as_sum] at he
    have h : ∀ a ∈ T.toFinset, {k | k ∈ K ∧ Q a k}.ncard ≤ 2 :=
      fun a ha => cap a (Set.mem_toFinset.mp ha)
    exact fun b hb => (Finset.sum_eq_sum_iff_of_le h).mp he b (Set.mem_toFinset.mpr hb)
  refine ⟨full,?_⟩
  have tight : ∀ k ∈ K, {a | a ∈ B ∧ P k a}.ncard = {a | a ∈ T ∧ Q k a}.ncard := by
    rw [as_sum,as_sum] at h4
    have h : ∀ a ∈ K.toFinset, {b | b ∈ B ∧ P a b}.ncard ≤ {b | b ∈ T ∧ Q a b}.ncard :=
      fun a ha => bound a (Set.mem_toFinset.mp ha)
    exact fun k hk => (Finset.sum_eq_sum_iff_of_le h).mp h4 k (Set.mem_toFinset.mpr hk)
  intro A AK
  have tot := STCount.by_subsets P Q A B T (fun a ha => tight a (AK ha))
  rw [st_count_swap P p A B, st_count_swap Q q A T,STCount.split P B T,
    STCount.split Q T B,Set.inter_comm T B] at tot
  have same : STCount.total P (B ∩ T) A = STCount.total Q (B ∩ T) A := by
    apply STCount.by_subsets
    intro b hb
    have e : {a | a ∈ K ∧ Q b a} = {a | a ∈ K ∧ P b a} :=
      Set.eq_of_subset_of_ncard_le (fun a h => ⟨h.1,keep b hb a h.1 h.2⟩)
        (by rw [old b hb.1,full b hb.2])
    congr 1
    ext a
    simp only [Set.mem_setOf_eq]
    by_cases ha : a ∈ A
    · simpa only [Set.mem_setOf_eq,ha,AK ha,true_and] using (Set.ext_iff.mp e a).symm
    · simp [ha]
  rw [same] at tot
  exact Nat.add_right_cancel tot
