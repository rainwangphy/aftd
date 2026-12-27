import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainVcGrowth

/-!
# balanced_chain_vc_partition

Topic: combinatorics   Node: 828a719ea491

Provenance: helper lemma. OP-4444, bounded VC dimension route toward balanced_chain_quadratic. See the campaign blueprint and the interval construction in Theorem 12 of https://doi.org/10.4230/LIPIcs.CCC.2026.22.

Bounded VC dimension permits a partition into a bounded number of cells such that every member of the family has total minority count on the cells at most n/h, with a vacuous error constraint at h zero.
-/

open Finset

namespace ChainVCPacking

lemma parameters (r h : ℕ) :
    ∃ m K : ℕ, (m + 1)^r < K ∧ K^2 * h^m < (h+1)^m := by
  let q : ℝ := (h : ℝ) / ((h : ℝ) + 1)
  let C : ℕ := 2 * 2^r
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : q < 1 := by
    unfold q
    exact (div_lt_one (by positivity)).mpr (lt_add_one _)
  have L := (tendsto_pow_const_mul_const_pow_of_lt_one (r+r) hq0 hq1).const_mul
    ((C : ℝ)^2)
  obtain ⟨m, hm, he⟩ := ((Filter.eventually_ge_atTop (1 : ℕ)).and
    (L.eventually (gt_mem_nhds (show (C : ℝ)^2 * 0 < 1 by simp)))).exists
  refine ⟨m, C * m^r, ?_, ?_⟩
  · have le : (m+1)^r ≤ (2*m)^r := Nat.pow_le_pow_left (by omega) _
    rw [mul_pow] at le
    have hp : 0 < (m+1)^r := by positivity
    unfold C
    rw [Nat.mul_assoc]
    omega
  · change (C : ℝ)^2 * ((m : ℝ)^(r+r) * q^m) < 1 at he
    have eq : (C : ℝ)^2 * ((m : ℝ)^(r+r) * q^m) =
        (((C : ℝ) * (m : ℝ)^r)^2 * (h : ℝ)^m) / ((h : ℝ)+1)^m := by
      unfold q
      rw [pow_add, div_pow]
      ring
    rw [eq] at he
    have le := (div_lt_one (by positivity : 0 < ((h : ℝ)+1)^m)).mp he
    exact_mod_cast le

variable {n : ℕ}

def diff (S T : Finset (Fin n)) : Finset (Fin n) :=
  univ.filter (fun x => ¬ (x ∈ S ↔ x ∈ T))

lemma diff_comm (S T : Finset (Fin n)) : diff S T = diff T S := by
  ext x
  simp only [diff, mem_filter, mem_univ, true_and]
  tauto

def separated (h : ℕ) (C : Finset (Finset (Fin n))) : Prop :=
  ∀ S ∈ C, ∀ T ∈ C, S ≠ T → n < h * (diff S T).card

lemma net (h : ℕ) (F : Finset (Finset (Fin n))) :
    ∃ C ⊆ F, separated h C ∧ ∀ S ∈ F, ∃ T ∈ C, h * (diff S T).card ≤ n := by
  classical
  let pool := F.powerset.filter (separated h)
  have ne : pool.Nonempty := ⟨∅, by simp [pool, separated]⟩
  obtain ⟨C, hC, best⟩ := exists_max_image pool card ne
  obtain ⟨hc, hs⟩ := mem_filter.mp hC
  have sub := mem_powerset.mp hc
  refine ⟨C, sub, hs, ?_⟩
  intro S hS
  by_contra hbad
  have far : ∀ T ∈ C, n < h * (diff S T).card := fun T ht =>
    lt_of_not_ge (fun he => hbad ⟨T, ht, he⟩)
  have no : S ∉ C := by
    intro he
    have hz : diff S S = ∅ := by ext x; simp [diff]
    simpa [hz] using far S he
  have ok : insert S C ∈ pool := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hS sub), ?_⟩
    intro A ha B hb ab
    rcases mem_insert.mp ha with hAS|ha'
    · rcases mem_insert.mp hb with hBS|hb'
      · exact (ab (hAS.trans hBS.symm)).elim
      · rw [hAS]
        exact far B hb'
    · rcases mem_insert.mp hb with hBS|hb'
      · rw [hBS, diff_comm]
        exact far A ha'
      · exact hs A ha' B hb' ab
  have contra := best _ ok
  rw [card_insert_of_notMem no] at contra
  omega

lemma word_count (m : ℕ) (D : Finset (Fin n)) :
    (univ.filter (fun x : Fin m → Fin n => ∀ i, x i ∉ D)).card = (n-D.card)^m := by
  let e : {x : Fin m → Fin n // ∀ i, x i ∉ D} ≃ (Fin m → ↥(Dᶜ)) :=
    { toFun := fun x i => ⟨x.val i, mem_compl.mpr (x.property i)⟩
      invFun := fun x => ⟨fun i => (x i).val, fun i => mem_compl.mp (x i).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, card_compl, Fintype.card_fin]

set_option maxHeartbeats 800000 in
lemma sample {m h : ℕ} (hn : 0 < n) (C : Finset (Finset (Fin n)))
    (hs : separated h C) (hk : C.card^2 * h^m < (h+1)^m) :
    ∃ A : Finset (Fin n), A.card ≤ m ∧ (C.image (fun S => S ∩ A)).card = C.card := by
  classical
  let pairs := (C ×ˢ C).filter (fun p => p.1 ≠ p.2)
  let bad := fun p : Finset (Fin n) × Finset (Fin n) =>
    univ.filter (fun x : Fin m → Fin n => ∀ i, x i ∉ diff p.1 p.2)
  have bound : ∀ p ∈ pairs, (bad p).card * (h+1)^m ≤ (h*n)^m := by
    intro p hp
    obtain ⟨hp, hne⟩ := mem_filter.mp hp
    obtain ⟨hl, hr⟩ := mem_product.mp hp
    have hsep := hs p.1 hl p.2 hr hne
    have hd : (diff p.1 p.2).card ≤ n := by
      simpa using card_le_univ (diff p.1 p.2)
    have he := Nat.sub_add_cancel hd
    have hel := congrArg (fun a : ℕ => a*h) he
    have len : (n-(diff p.1 p.2).card)*(h+1) ≤ h*n := by
      rw [add_mul, Nat.mul_comm (diff p.1 p.2).card h, Nat.mul_comm n h] at hel
      rw [mul_add, mul_one]
      omega
    unfold bad
    rw [word_count, ← mul_pow]
    exact Nat.pow_le_pow_left len m
  have qbound : pairs.card ≤ C.card^2 := by
    calc
      _ ≤ (C ×ˢ C).card := card_filter_le _ _
      _ = _ := by rw [card_product, pow_two]
  have htotal : (pairs.biUnion bad).card * (h+1)^m < n^m * (h+1)^m := by
    calc
      _ ≤ (∑ p ∈ pairs, (bad p).card) * (h+1)^m :=
        Nat.mul_le_mul_right _ card_biUnion_le
      _ = ∑ p ∈ pairs, (bad p).card * (h+1)^m := by rw [Finset.sum_mul]
      _ ≤ ∑ _p ∈ pairs, (h*n)^m := sum_le_sum bound
      _ = pairs.card * (h*n)^m := by rw [sum_const, nsmul_eq_mul, Nat.cast_id]
      _ ≤ C.card^2 * (h*n)^m := Nat.mul_le_mul_right _ qbound
      _ = n^m * (C.card^2 * h^m) := by rw [mul_pow]; ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hk (pow_pos hn m)
  have hsmall : (pairs.biUnion bad).card < (univ : Finset (Fin m → Fin n)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_of_mul_lt_mul_right htotal
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card hsmall
  let A := univ.image x
  have cardA : A.card ≤ m := card_image_le.trans (by simp)
  refine ⟨A, cardA, card_image_of_injOn ?_⟩
  intro S hS T hT eq
  by_contra ne
  have pair : (S,T) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hS,hT⟩, ne⟩
  apply hx
  refine mem_biUnion.mpr ⟨(S,T), pair, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  intro i hi
  have hiA : x i ∈ A := mem_image_of_mem _ (mem_univ i)
  have ev : x i ∈ S ↔ x i ∈ T := by
    have eq' : S ∩ A = T ∩ A := eq
    have e : x i ∈ S ∩ A ↔ x i ∈ T ∩ A := by rw [eq']
    simpa only [mem_inter, hiA, and_true] using e
  exact (mem_filter.mp hi).2 ev

lemma packing {r h m K : ℕ} (F C : Finset (Finset (Fin n))) (hr : F.vcDim ≤ r)
    (hsub : C ⊆ F) (hs : separated h C) (hl : (m+1)^r < K)
    (hu : K^2 * h^m < (h+1)^m) : C.card ≤ K := by
  by_cases hn : 0 < n
  · by_contra hbad
    obtain ⟨D, hd, hcard⟩ := exists_subset_card_eq (show K ≤ C.card by omega)
    have hs' : separated h D := fun S hS T hT hne => hs S (hd hS) T (hd hT) hne
    obtain ⟨A, hA, eq⟩ := sample (m := m) hn D hs' (by rw [hcard]; exact hu)
    have img : D.image (fun S => S ∩ A) ⊆ F.image (fun S => S ∩ A) :=
      image_subset_image (hd.trans hsub)
    have ub : (D.image (fun S => S ∩ A)).card ≤ (m+1)^r := calc
      _ ≤ (F.image (fun S => S ∩ A)).card := card_le_card img
      _ ≤ (A.card+1)^r := balanced_chain_vc_growth F hr A
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
    omega
  · have one : C.card ≤ 1 := by
      apply card_le_one.mpr
      intro S _ T _
      ext i
      have := i.isLt
      omega
    omega

set_option maxHeartbeats 800000 in
lemma cells {h : ℕ} (F C : Finset (Finset (Fin n)))
    (near : ∀ S ∈ F, ∃ T ∈ C, h * (diff S T).card ≤ n) :
    ∃ P : Finset (Finset (Fin n)), P.card ≤ 2^C.card ∧ P.biUnion id = univ ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      ∀ S ∈ F, h * (∑ A ∈ P, min (A ∩ S).card (A \ S).card) ≤ n := by
  classical
  let pat := fun x : Fin n => C.filter (fun T => x ∈ T)
  let ids := univ.image pat
  let cell := fun J : Finset (Finset (Fin n)) => univ.filter (fun x => pat x = J)
  let P := ids.image cell
  have sub : ids ⊆ C.powerset := by
    intro J hJ
    obtain ⟨x, _, rfl⟩ := mem_image.mp hJ
    exact mem_powerset.mpr (filter_subset _ _)
  have size : P.card ≤ 2^C.card := by
    calc
      _ ≤ ids.card := card_image_le
      _ ≤ C.powerset.card := card_le_card sub
      _ = _ := card_powerset C
  have cover : P.biUnion id = univ := by
    apply eq_univ_of_forall
    intro x
    have hx : pat x ∈ ids := mem_image_of_mem _ (mem_univ x)
    exact mem_biUnion.mpr ⟨cell (pat x), mem_image_of_mem _ hx,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have sep : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B := by
    intro A ha B hb ne
    obtain ⟨J, _, rfl⟩ := mem_image.mp ha
    obtain ⟨K, _, rfl⟩ := mem_image.mp hb
    apply disjoint_left.mpr
    intro x hx hy
    have eq : J = K := (mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2
    exact ne (congrArg cell eq)
  refine ⟨P, size, cover, sep, ?_⟩
  intro S hS
  obtain ⟨T, ht, hclose⟩ := near S hS
  let D := diff S T
  have pw : (P : Set (Finset (Fin n))).PairwiseDisjoint (fun A => A ∩ D) := by
    intro A ha B hb ne
    exact (sep A ha B hb ne).mono inter_subset_left inter_subset_left
  have point : ∀ A ∈ P, min (A ∩ S).card (A \ S).card ≤ (A ∩ D).card := by
    intro A ha
    obtain ⟨J, _, rfl⟩ := mem_image.mp ha
    have test : ∀ x ∈ cell J, x ∈ T ↔ T ∈ J := by
      intro x hx
      have eq : pat x = J := (mem_filter.mp hx).2
      rw [← eq]
      simp [pat, ht]
    by_cases hc : T ∈ J
    · refine (min_le_right _ _).trans (card_le_card ?_)
      intro x hx
      obtain ⟨hx, hno⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, fun e =>
        hno (e.mpr ((test x hx).mpr hc))⟩⟩
    · refine (min_le_left _ _).trans (card_le_card ?_)
      intro x hx
      obtain ⟨hx, hy⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, fun e =>
        hc ((test x hx).mp (e.mp hy))⟩⟩
  have tot : (∑ A ∈ P, min (A ∩ S).card (A \ S).card) ≤ D.card := calc
    _ ≤ ∑ A ∈ P, (A ∩ D).card := sum_le_sum point
    _ = (P.biUnion (fun A => A ∩ D)).card := (card_biUnion pw).symm
    _ ≤ D.card := by
      apply card_le_card
      intro x hx
      obtain ⟨A, -, hx⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hx).2
  exact (Nat.mul_le_mul_left h tot).trans hclose

end ChainVCPacking

theorem balanced_chain_vc_partition (r h : ℕ) :
    ∃ M : ℕ, 0 < M ∧ ∀ (n : ℕ) (F : Finset (Finset (Fin n))), F.vcDim ≤ r →
    ∃ P : Finset (Finset (Fin n)), P.card ≤ M ∧ P.biUnion id = Finset.univ ∧
      (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
      ∀ S ∈ F, h * (∑ A ∈ P, min (A ∩ S).card (A \ S).card) ≤ n := by
  obtain ⟨m, K, hl, hu⟩ := ChainVCPacking.parameters r h
  refine ⟨2^K, by positivity, ?_⟩
  intro n F hr
  obtain ⟨C, hsub, hs, hnear⟩ := ChainVCPacking.net h F
  have le := ChainVCPacking.packing F C hr hsub hs hl hu
  obtain ⟨P, size, cover, sep, cost⟩ := ChainVCPacking.cells F C hnear
  exact ⟨P, size.trans (Nat.pow_le_pow_right (by decide : 0 < 2) le), cover, sep, cost⟩
