import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.HypercubeRipsSectionCard

/-!
# hypercube_rips_private_pair_facet

Topic: combinatorics   Node: 91a9eb177e05

Provenance: helper lemma. OP-4251, proposed here. Compare arXiv:2309.06222 Section 4 and Non-Example 7.4, arXiv:2611.20820 Theorem 1.3 and Section 5.7.

For n>r≥3, each pair of vertices of a section S at distance at most r lies in a 2^r-vertex face in S that is maximal even in the full cube at scale r and is contained in no other section. The pair may coincide.
-/

namespace CubePrivateFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {x y v : Fin n → Bool}

/-- Number of mismatches on one block of free coordinates. -/
private def mism (A : Finset (Fin n)) (x y : Fin n → Bool) :=
  (A.filter (fun j => x j ≠ y j)).card

private lemma mism_le (A : Finset (Fin n)) (x y : Fin n → Bool) :
    mism A x y ≤ A.card :=
  card_le_card (filter_subset _ _)

private lemma mism_congr (A : Finset (Fin n)) (x : Fin n → Bool)
    (h : ∀ j ∈ A, y j = v j) : mism A x y = mism A x v := by
  unfold mism
  congr 1
  exact filter_congr fun j hj => by rw [h j hj]

private lemma mism_split (hu : I = J ∪ K) (hd : Disjoint J K) (x y : Fin n → Bool) :
    mism I x y = mism J x y + mism K x y := by
  unfold mism
  rw [hu, filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

private lemma mism_dist (A : Finset (Fin n)) (x y : Fin n → Bool) :
    mism A x y ≤ hammingDist x y ∧
      (mism A x y = hammingDist x y ↔ ∀ i ∉ A, x i = y i) := by
  let D (U : Finset (Fin n)) := U.filter fun j => x j ≠ y j
  have sub : D A ⊆ D univ := fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  change (D A).card ≤ (D univ).card ∧ ((D A).card = (D univ).card ↔ _)
  refine ⟨card_le_card sub, ?_, ?_⟩
  · intro h i hi
    by_contra hne
    have hm : i ∈ D A := (eq_of_subset_of_card_le sub h.ge).symm ▸
      (show i ∈ D univ from mem_filter.mpr ⟨mem_univ _,hne⟩)
    exact hi (mem_filter.mp hm).1
  · intro h
    refine congrArg Finset.card (Subset.antisymm sub ?_)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨by by_contra hn; exact hi' (h i hn), hi'⟩

private lemma parity_mism (A : Finset (Fin n)) (x y : Fin n → Bool) :
    Even (mism A x y) ↔
      decide (Even (A.filter (fun i => x i)).card) =
      decide (Even (A.filter (fun i => y i)).card) := by
  let X := A.filter fun i => x i = true
  let Y := A.filter fun i => y i = true
  have split : A.filter (fun i => x i ≠ y i) = (X \ Y) ∪ (Y \ X) := by
    ext i
    simp only [X, Y, mem_filter, mem_union, mem_sdiff]
    cases x i <;> cases y i <;> simp
  have hx : (X \ Y).card + (X ∩ Y).card = X.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter X Y), sdiff_union_inter]
  have hy : (Y \ X).card + (X ∩ Y).card = Y.card := by
    rw [inter_comm, ← card_union_of_disjoint (disjoint_sdiff_inter Y X), sdiff_union_inter]
  rw [decide_eq_decide, mism, split, card_union_of_disjoint disjoint_sdiff_sdiff]
  change Even ((X \ Y).card + (Y \ X).card) ↔ (Even X.card ↔ Even Y.card)
  simp only [Nat.even_iff]
  omega

private lemma mism_even_pair (hx : Even (mism I v x)) (hy : Even (mism I v y)) :
    Even (mism I x y) :=
  (parity_mism I x y).mpr (((parity_mism I v x).mp hx).symm.trans ((parity_mism I v y).mp hy))

private def toggle (B : Finset (Fin n)) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ B then !(v i) else v i

private lemma toggle_twice (A : Finset (Fin n)) (v : Fin n → Bool) :
    toggle A (toggle A v) = v := by
  funext i
  by_cases hi : i ∈ A <;> simp [toggle,hi]

private lemma toggle_off (h : J ⊆ I) (v : Fin n → Bool) :
    ∀ i ∉ I, toggle J v i = v i := by
  intro i hi
  simp [toggle, show i ∉ J from fun hj => hi (h hj)]

private lemma toggle_count (h : J ⊆ I) (v : Fin n → Bool) :
    mism I v (toggle J v) = J.card := by
  unfold mism
  congr 1
  ext i
  by_cases hi : i ∈ J
  · simp [toggle, hi, h hi]
  simp [toggle, hi]

private lemma toggle_parity (h : J ⊆ I) (v x : Fin n → Bool) :
    Even (mism I v (toggle J x)) ↔ (Even (mism I v x) ↔ Even J.card) := by
  rw [← toggle_count h x, parity_mism, parity_mism, parity_mism]
  generalize decide (Even (I.filter (fun i => v i)).card) = b
  generalize decide (Even (I.filter (fun i => x i)).card) = c
  generalize decide (Even (I.filter (fun i => toggle J x i)).card) = d
  cases b <;> cases c <;> cases d <;> decide

private lemma toggle_parity_sub (h : J ⊆ I) (v x : Fin n → Bool) :
    Even (mism J v (toggle I x)) ↔ (Even (mism J v x) ↔ Even J.card) := by
  have e : mism J v (toggle I x) = mism J v (toggle J x) := by
    apply mism_congr
    intro i hi
    simp [toggle, hi, h hi]
  rw [e]
  exact toggle_parity (Subset.refl _) _ _

/-- Normalize a section at the specified vertex. The parameter k is 0
for a full subcube and 1 for a parity class. -/
private def centered (I : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :=
  univ.filter fun x : Fin n → Bool =>
    (∀ i ∉ I, x i = v i) ∧ (k = 1 → Even (mism I v x))

private lemma centered_mem :
    x ∈ centered I v k ↔ (∀ i ∉ I, x i = v i) ∧ (k = 1 → Even (mism I v x)) := by
  simp only [centered,mem_filter,mem_univ,true_and]

private lemma normalize (S : Finset (Fin n → Bool)) (hs : is_hypercube_rips_section n r S)
    (v : Fin n → Bool) (hv : v ∈ S) :
    ∃ I : Finset (Fin n), ∃ k : ℕ, (k = 0 ∨ k = 1 ∧ Even r) ∧
      I.card = r + 1 + k ∧ S = centered I v k := by
  rcases hs with ⟨I,w,hI,rfl⟩ | ⟨he,I,w,p,hI,rfl⟩
  · refine ⟨I,0,Or.inl rfl,hI,?_⟩
    have hv' := (mem_filter.mp hv).2
    ext x
    simp only [centered_mem, mem_filter, mem_univ, true_and, Nat.zero_ne_one,
      false_implies, and_true]
    exact forall_congr' fun i => imp_congr_right fun hi => by rw [hv' i hi]
  · refine ⟨I,1,Or.inr ⟨rfl,he⟩,by omega,?_⟩
    obtain ⟨hv',hp⟩ := (mem_filter.mp hv).2
    ext x
    simp only [centered_mem, mem_filter, mem_univ, true_and, true_implies, parity_mism]
    exact and_congr (forall_congr' fun i => imp_congr_right fun hi => by rw [hv' i hi])
      (by rw [hp, eq_comm])

/-- Fix the parity on three of the free coordinates. -/
private def detector (I J : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :=
  (centered I v k).filter fun x => Even (mism J v x)

private lemma detector_mem (hu : I = J ∪ K) (hd : Disjoint J K) :
    x ∈ detector I J v k ↔ (∀ i ∉ I, x i = v i) ∧
      Even (mism J v x) ∧ (k = 1 → Even (mism K v x)) := by
  rw [detector, mem_filter, centered_mem, mism_split hu hd, Nat.even_add]
  tauto

end CubePrivateFacet

namespace CubePrivateFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {x y v : Fin n → Bool}

private lemma detector_card (hS : is_hypercube_rips_section n r (centered I v k))
    (hk : k = 0 ∨ k = 1 ∧ Even r) (hI : I.card = r + 1 + k)
    (hJ : J ⊆ I) (hc : J.card = 3) :
    (detector I J v k).card = 2 ^ r := by
  let P := fun x => Even (mism J v x)
  let S := centered I v k
  have hmem (x) (hx : x ∈ S) : toggle I x ∈ S := by
    obtain ⟨ho,he⟩ := centered_mem.mp hx
    apply centered_mem.mpr
    refine ⟨fun i hi => (toggle_off (Subset.refl _) x i hi).trans (ho i hi), ?_⟩
    intro h
    have even : Even I.card := by
      rw [hI,h]
      exact (hk.resolve_left (by omega)).2.add even_two
    rw [toggle_parity (Subset.refl _)]
    exact iff_of_true (he h) even
  have inv (x) : P (toggle I x) ↔ ¬P x := by
    unfold P
    rw [toggle_parity_sub hJ,hc]
    norm_num
  have eq : (S.filter P).card = (S.filter (fun x => ¬P x)).card := by
    refine card_bij (fun x _ => toggle I x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hmem x hs, fun h => (inv x).mp h hp⟩
    · intro x _ y _ e
      simpa only [toggle_twice] using congrArg (toggle I) e
    · intro y hy
      obtain ⟨hs,hp⟩ := mem_filter.mp hy
      exact ⟨toggle I y,mem_filter.mpr ⟨hmem y hs,(inv y).mpr hp⟩,toggle_twice I y⟩
  have sum := card_filter_add_card_filter_not (s := S) P
  have card : S.card = 2 ^ (r + 1) := hypercube_rips_section_card n r S hS
  rw [pow_succ] at card
  change (S.filter P).card = _
  omega

/-- A block either has no parity condition (k = 0), or has odd size
and fixed parity (k = 1). Its diameter is the size minus k. -/
private lemma block_diam (h : k = 0 ∨ k = 1 ∧ ¬Even I.card)
    (hx : k = 1 → Even (mism I v x)) (hy : k = 1 → Even (mism I v y)) :
    mism I x y + k ≤ I.card := by
  have hl := mism_le I x y
  rcases h with h|⟨h,hn⟩
  · omega
  have he := mism_even_pair (hx h) (hy h)
  exact by subst k; exact Nat.succ_le_of_lt (lt_of_le_of_ne hl (fun e => hn (e ▸ he)))

private lemma detector_face (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ ¬Even K.card)
    (hc : J.card + K.card = r + 1 + k) (v : Fin n → Bool) :
    detector I J v k ∈ cube_rips_faces n r := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  intro x hx y hy
  obtain ⟨hxo,hxj,hxk⟩ := (detector_mem hu hd).mp hx
  obtain ⟨hyo,hyj,hyk⟩ := (detector_mem hu hd).mp hy
  have h1 := block_diam (k:=1) (I:=J) (Or.inr ⟨rfl,by rw [hj]; norm_num⟩)
    (fun _ => hxj) (fun _ => hyj)
  have h2 := block_diam hk hxk hyk
  rw [← (mism_dist I x y).2.mpr (fun i hi => (hxo i hi).trans (hyo i hi).symm),
    mism_split hu hd]
  omega

/-- Complement a block, restoring one bit if the parity requires it.
The lower bound on distance is strict for points of the wrong parity. -/
private lemma block_far (h : k = 0 ∨ k = 1 ∧ ¬Even I.card) (v x : Fin n → Bool) :
    ∃ y : Fin n → Bool, (k = 1 → Even (mism I v y)) ∧
      I.card ≤ mism I x y + k ∧
      (I.card = mism I x y + k → k = 1 → Even (mism I v x)) := by
  rcases h with rfl|⟨rfl,ho⟩
  · exact ⟨toggle I x,by simp,by rw [toggle_count (Subset.refl _)]; omega,by simp⟩
  by_cases he : Even (mism I v x)
  · have hp : 0 < I.card := by
      by_contra! hle
      exact ho (by rw [show I.card = 0 by omega]; norm_num)
    obtain ⟨i,hi⟩ := card_pos.mp hp
    have he' : Even (I.erase i).card := by
      rw [card_erase_of_mem hi]
      rw [Nat.even_iff] at ho ⊢
      omega
    refine ⟨toggle (I.erase i) x, fun _ => ?_, ?_, fun _ _ => he⟩
    · rw [toggle_parity (erase_subset _ _)]
      exact iff_of_true he he'
    · rw [toggle_count (erase_subset _ _),card_erase_of_mem hi]
      omega
  · refine ⟨toggle I x,fun _ => ?_,?_,?_⟩
    · rw [toggle_parity (Subset.refl _)]
      exact iff_of_false he ho
    · rw [toggle_count (Subset.refl _)]
      omega
    rw [toggle_count (Subset.refl _)]
    omega

private lemma detector_maximal (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ ¬Even K.card)
    (hc : J.card + K.card = r + 1 + k) (v x : Fin n → Bool)
    (h : insert x (detector I J v k) ∈ cube_rips_faces n r) :
    x ∈ detector I J v k := by
  obtain ⟨a,ha,la,ea⟩ := block_far (k:=1) (I:=J)
    (Or.inr ⟨rfl,by rw [hj]; norm_num⟩) v x
  obtain ⟨b,hb,lb,eb⟩ := block_far hk v x
  let y : Fin n → Bool := fun i => if i ∈ J then a i else if i ∈ K then b i else v i
  have yj (i) (hi : i ∈ J) : y i = a i := by simp [y,hi]
  have yk (i) (hi : i ∈ K) : y i = b i := by
    simp [y,hi,show i ∉ J from fun hJ => disjoint_left.mp hd hJ hi]
  have yo (i) (hi : i ∉ I) : y i = v i := by
    rw [hu, mem_union,not_or] at hi
    simp [y,hi]
  have hy : y ∈ detector I J v k := by
    rw [detector_mem hu hd,mism_congr J v yj,mism_congr K v yk]
    exact ⟨yo,ha rfl,hb⟩
  have hupp : hammingDist x y ≤ r :=
    (mem_filter.mp h).2 x (mem_insert_self _ _) y (mem_insert_of_mem hy)
  have hl := (mism_dist I x y).1
  have he : mism I x y = mism J x a + mism K x b := by
    rw [mism_split hu hd,mism_congr J x yj,mism_congr K x yk]
  have outside := (mism_dist I x y).2.mp (by omega)
  exact (detector_mem hu hd).mpr ⟨fun i hi => (outside i hi).trans (yo i hi),
    ea (by omega) rfl,eb (by omega)⟩

end CubePrivateFacet

namespace CubePrivateFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {v : Fin n → Bool}

private lemma detector_base (I J : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :
    v ∈ detector I J v k := by
  simp [detector,centered_mem,mism]

private lemma detector_toggle (hu : I = J ∪ K) (hd : Disjoint J K)
    (v : Fin n → Bool) (B : Finset (Fin n))
    (h : (B ⊆ J ∧ Even B.card) ∨ (B ⊆ K ∧ (k = 1 → Even B.card))) :
    toggle B v ∈ detector I J v k := by
  have hBI : B ⊆ I := by
    rw [hu]
    rcases h with h|h
    · exact fun _ hi => mem_union.mpr (.inl (h.1 hi))
    exact fun _ hi => mem_union.mpr (.inr (h.1 hi))
  rw [detector_mem hu hd]
  refine ⟨toggle_off hBI v,?_⟩
  rcases h with ⟨hJ,hc⟩|⟨hK,hc⟩
  · have same : ∀ i ∈ K, toggle B v i = v i := by
      intro i hi
      simp [toggle, show i ∉ B from fun hb => disjoint_left.mp hd (hJ hb) hi]
    rw [toggle_count hJ, mism_congr K v same]
    simp [hc,mism]
  have same : ∀ i ∈ J, toggle B v i = v i := by
    intro i hi
    simp [toggle, show i ∉ B from fun hb => disjoint_left.mp hd hi (hK hb)]
  rw [toggle_count hK,mism_congr J v same]
  exact ⟨by simp [mism],hc⟩

private lemma detector_varies (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ 3 ≤ K.card)
    (v : Fin n → Bool) (i : Fin n) (hi : i ∈ I) :
    ∃ x ∈ detector I J v k, x i ≠ v i := by
  have hpair (A : Finset (Fin n)) (hia : i ∈ A) (hA : 1 < A.card) :
      ∃ B ⊆ A, i ∈ B ∧ Even B.card := by
    obtain ⟨j,hj,hne⟩ := exists_mem_ne hA i
    exact ⟨{j,i}, insert_subset hj (singleton_subset_iff.mpr hia), by simp,
      by rw [card_pair hne]; exact even_two⟩
  suffices ∃ B : Finset (Fin n), i ∈ B ∧ ((B ⊆ J ∧ Even B.card) ∨
      (B ⊆ K ∧ (k = 1 → Even B.card))) by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨_,detector_toggle hu hd v B h,by simp [toggle,hB]⟩
  rw [hu,mem_union] at hi
  rcases hi with hi|hi
  · obtain ⟨B,hB,hiB,he⟩ := hpair J hi (by omega)
    exact ⟨B,hiB,.inl ⟨hB,he⟩⟩
  rcases hk with rfl|⟨_,hK⟩
  · exact ⟨{i},by simp,.inr ⟨singleton_subset_iff.mpr hi,by simp⟩⟩
  obtain ⟨B,hB,hiB,he⟩ := hpair K hi (by omega)
  exact ⟨B,hiB,.inr ⟨hB,fun _ => he⟩⟩

/-- The varying coordinates identify the free set. A single-bit change
in the unrestricted second block rules out a larger parity section. -/
private lemma detector_private (hu : I = J ∪ K) (hd : Disjoint J K) (hj : J.card = 3)
    (hk : k = 0 ∨ k = 1 ∧ 3 ≤ K.card) (hne : 0 < K.card) (hc : I.card = r + 1 + k)
    (v : Fin n → Bool) (T : Finset (Fin n → Bool)) (ht : is_hypercube_rips_section n r T)
    (h : detector I J v k ⊆ T) : T = centered I v k := by
  obtain ⟨A,l,hl,ha,rfl⟩ := normalize T ht v (h (detector_base I J v k))
  have sub : I ⊆ A := by
    intro i hi
    obtain ⟨x,hx,hne⟩ := detector_varies hu hd hj hk v i hi
    by_contra hn
    exact hne ((centered_mem.mp (h hx)).1 i hn)
  have eq : k = l := by
    have hle := card_le_card sub
    by_contra he
    have hk0 : k = 0 := by omega
    have hl1 : l = 1 := by omega
    obtain ⟨i,hi⟩ := card_pos.mp hne
    have hiA : i ∈ A := sub (by rw [hu]; exact mem_union.mpr (.inr hi))
    have hx : toggle {i} v ∈ detector I J v k :=
      detector_toggle hu hd v _ (.inr ⟨singleton_subset_iff.mpr hi,by simp [hk0]⟩)
    have bad := (centered_mem.mp (h hx)).2 hl1
    rw [toggle_count (singleton_subset_iff.mpr hiA),card_singleton] at bad
    norm_num at bad
  rw [← eq,← eq_of_subset_of_card_le sub (by omega)]

/-- The two vertices agree somewhere. Choose two differences and one
agreement if possible, and three agreements otherwise. -/
private lemma select_three (I : Finset (Fin n)) (v w : Fin n → Bool)
    (hI : 4 ≤ I.card) (hdist : hammingDist v w < I.card) :
    ∃ J ⊆ I, J.card = 3 ∧ Even (mism J v w) := by
  let D := I.filter fun i => v i ≠ w i
  let C := I \ D
  have hD : D ⊆ I := filter_subset _ _
  have hC : C ⊆ I := sdiff_subset
  have hlt : D.card < I.card := lt_of_le_of_lt (mism_dist I v w).1 hdist
  have hcard : C.card = I.card - D.card := card_sdiff_of_subset hD
  have agree (i) (hi : i ∈ C) : v i = w i := by
    by_contra hn
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hC hi,hn⟩)
  by_cases h : 2 ≤ D.card
  · obtain ⟨B,hB,hb⟩ := exists_subset_card_eq h
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < C.card by omega)
    have hin : i ∉ B := fun hbi => (mem_sdiff.mp hi).2 (hB hbi)
    have hall : B.filter (fun i => v i ≠ w i) = B :=
      filter_eq_self.mpr fun _ hj => (mem_filter.mp (hB hj)).2
    refine ⟨insert i B,insert_subset (hC hi) (Subset.trans hB hD),?_,?_⟩
    · rw [card_insert_of_notMem hin,hb]
    rw [mism,filter_insert,if_neg (not_not.mpr (agree i hi)),hall,hb]
    exact even_two
  obtain ⟨J,hJ,hj⟩ := exists_subset_card_eq (show 3 ≤ C.card by omega)
  refine ⟨J,Subset.trans hJ hC,hj,?_⟩
  have hzero : J.filter (fun i => v i ≠ w i) = ∅ := by
    ext i
    simp only [mem_filter,notMem_empty,iff_false]
    exact fun h => h.2 (agree i (hJ h.1))
  rw [mism,hzero,card_empty]
  norm_num

end CubePrivateFacet

open CubePrivateFacet in
theorem hypercube_rips_private_pair_facet (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (S : Finset (Fin n → Bool)) (hS : is_hypercube_rips_section n r S)
    (v : Fin n → Bool) (hv : v ∈ S) (w : Fin n → Bool) (hw : w ∈ S)
    (hdist : hammingDist v w ≤ r) :
    ∃ F : Finset (Fin n → Bool), v ∈ F ∧ w ∈ F ∧ F ⊆ S ∧ F.card = 2 ^ r ∧
      F ∈ cube_rips_faces n r ∧ (∀ x, insert x F ∈ cube_rips_faces n r → x ∈ F) ∧
      (∀ T, is_hypercube_rips_section n r T → F ⊆ T → T = S) := by
  obtain ⟨I,k,hk,hI,rfl⟩ := normalize S hS v hv
  obtain ⟨J,hJ,hj,hwJ⟩ := select_three I v w (by omega) (by omega)
  let K := I \ J
  have hu : I = J ∪ K := (Finset.union_sdiff_of_subset hJ).symm
  have hd : Disjoint J K := Finset.disjoint_sdiff
  have hc : J.card + K.card = r + 1 + k :=
    (Finset.card_union_of_disjoint hd).symm.trans (hu.symm ▸ hI)
  have hK : k = 0 ∨ k = 1 ∧ ¬Even K.card ∧ 3 ≤ K.card := by
    rcases hk with h|⟨h,he⟩
    · exact .inl h
    rw [Nat.even_iff] at he ⊢
    omega
  have ho : k = 0 ∨ k = 1 ∧ ¬Even K.card := hK.imp_right fun h => ⟨h.1,h.2.1⟩
  have hs : k = 0 ∨ k = 1 ∧ 3 ≤ K.card := hK.imp_right fun h => ⟨h.1,h.2.2⟩
  exact ⟨detector I J v k,detector_base I J v k,Finset.mem_filter.mpr ⟨hw,hwJ⟩,
    Finset.filter_subset _ _,
    detector_card hS hk hI hJ hj,detector_face hu hd hj ho hc v,
    detector_maximal hu hd hj ho hc v,detector_private hu hd hj hs (by omega) hI v⟩
