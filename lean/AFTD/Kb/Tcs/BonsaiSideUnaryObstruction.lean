import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiHookLargeRecovery
import AFTD.Kb.Tcs.BonsaiHookMoment
import AFTD.Kb.Tcs.BonsaiFringeLeafTotal
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiDescendants
import AFTD.Kb.Tcs.BonsaiFringeCount
import AFTD.Kb.Tcs.BonsaiHookTwoSizes
import AFTD.Kb.Tcs.BonsaiFringePacking
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.BonsaiStrictHook

/-!
# bonsai_side_unary_obstruction

Topic: combinatorics   Node: 0886b9cbe565

Provenance: helper lemma. OP-3598, residual side ambiguity after comparing sizes three and n−3. Experiments 65688 and 65691.

Suppose two ancestor orders of order n at least ten have a largest proper descendant subtree of size n−3, unique on each side. Suppose they agree on all rows of sizes one and two after one relabeling and have equal counts of rows of size three. If the first has exactly one subtree of size n−4 and the hooks at n−4 and n−5 agree, then the two largest proper subtrees have the same number of leaves.
-/

namespace BonsaiFifth
open Finset
variable {n k m : ℕ} {A B : Fin n → Fin n → Prop}

private noncomputable abbrev D (A : Fin n → Fin n → Prop) := bonsai_descendants A
private noncomputable abbrev heads (A : Fin n → Fin n → Prop) (j : ℕ) :=
  univ.filter (fun x => (D A x).card = j)
private noncomputable abbrev leaves (A : Fin n → Fin n → Prop) (S : Finset (Fin n)) :=
  S.filter (fun x => (D A x).card = 1)

private theorem self (hA : is_bonsai_ancestor_order A) (x : Fin n) :
    x ∈ D A x := (bonsai_descendants_mem _ _ _).mpr (hA.1 _)

private theorem leaf (hA : is_bonsai_ancestor_order A) (z : Fin n) :
    0 < (leaves A (D A z)).card := by
  obtain ⟨x,hxz,hx⟩ := exists_min_image (D A z) (fun y => (D A y).card) ⟨z,self hA z⟩
  have hsing : D A x = {x} := by
    ext y
    rw [mem_singleton]
    constructor
    · intro hy
      apply bonsai_descendants_injective hA
      exact eq_of_subset_of_card_le
        (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hy))
        (hx y (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp hxz) hy))
    · rintro rfl; exact self hA _
  exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hxz,by rw [hsing,card_singleton]⟩⟩

private theorem leaf_bounds (hA : is_bonsai_ancestor_order A) (hk : 2 ≤ k) :
    bonsai_fringe_count A k ≤ bonsai_fringe_leaf_total A k ∧
    bonsai_fringe_leaf_total A k + bonsai_fringe_count A k ≤ k * bonsai_fringe_count A k := by
  let U := heads A k
  let c (x : Fin n) := (leaves A (D A x)).card
  change (U.card ≤ ∑ x ∈ U, c x) ∧ _
  constructor
  · simpa using (sum_le_sum (s:=U) (f:=fun _ => 1) (g:=c) fun x _ => leaf hA x)
  · change (∑ x ∈ U, c x) + U.card ≤ k * U.card
    have h : (∑ x ∈ U, (c x + 1)) ≤ ∑ _ ∈ U, k := by
      refine sum_le_sum ?_
      intro x hx
      have he : (D A x).card = k := (mem_filter.mp hx).2
      have hne : x ∉ leaves A (D A x) := by simp [leaves,he,show k ≠ 1 by omega]
      have hs : insert x (leaves A (D A x)) ⊆ D A x :=
        insert_subset (self hA x) (filter_subset _ _)
      have := card_le_card hs
      rw [card_insert_of_notMem hne,he] at this
      exact this
    simpa [sum_add_distrib,mul_comm] using h

private theorem proper (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    (x : Fin n) : (D A x).card < n ↔ x ≠ r := by
  have hu : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  constructor
  · rintro hx rfl; rw [hu,card_univ,Fintype.card_fin] at hx; omega
  · intro hx
    have hne : D A x ≠ D A r := fun h => hx (bonsai_descendants_injective hA h)
    rw [hu] at hne
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,hne⟩)

private theorem excludes (hA : is_bonsai_ancestor_order A) {r : Fin n} (hr : ∀ v, A r v)
    {x : Fin n} (hx : (D A x).card < n) : r ∉ D A x :=
  fun h => (proper hA hr _).mp hx (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp h) (hr _))

private theorem pack (hA : is_bonsai_ancestor_order A)
    (hn : n = k + m + 1) (hk : 2 ≤ k) {z : Fin n} (hz : (D A z).card = m+1)
    {j : ℕ} (hj : k ≤ j) (hjm : j ≤ m) : j * bonsai_fringe_count A j ≤ m := by
  let U := heads A j
  have mem (x : Fin n) (hx : x ∈ U) : (D A x).card = j := (mem_filter.mp hx).2
  have hd : (U : Set (Fin n)).PairwiseDisjoint (D A) := by
    intro x hx y hy hxy
    by_contra h
    have hc := (mem x hx).trans (mem y hy).symm
    apply hxy
    apply bonsai_descendants_injective hA
    rcases bonsai_descendants_comparable hA h with h|h
    · exact eq_of_subset_of_card_le h hc.ge
    · exact (eq_of_subset_of_card_le h hc.le).symm
  have sub : U.biUnion (D A) ⊆ (D A z).erase z := by
    intro t ht
    obtain ⟨x,hx,hxt⟩ := mem_biUnion.mp ht
    have cx := mem x hx
    have lt : (D A x).card < (D A z).card := by omega
    have hne : z ∉ D A x := fun h => (not_le.mpr lt)
      (card_le_card (bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)))
    refine mem_erase.mpr ⟨fun he => hne (he ▸ hxt),?_⟩
    have hit : ¬ Disjoint (D A x) (D A z) := by
      intro h
      obtain ⟨r,hr⟩ := hA.2.2.2.1
      have nr : r ∉ D A x ∪ D A z := by
        rw [mem_union]
        exact not_or.mpr ⟨excludes hA hr (by omega),excludes hA hr (by omega)⟩
      have ub := card_le_univ (insert r (D A x ∪ D A z))
      rw [card_insert_of_notMem nr,card_union_of_disjoint h,Fintype.card_fin] at ub
      omega
    rcases bonsai_descendants_comparable hA hit with h|h
    · exact h hxt
    · exact False.elim (not_le.mpr lt (card_le_card h))
  have b := card_le_card sub
  rw [card_biUnion hd, sum_congr rfl mem,sum_const,smul_eq_mul,mul_comm,
    card_erase_of_mem (self hA z),hz] at b
  exact b

private noncomputable abbrev twos (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  V.filter (fun x => (D A x).card = 2)
private noncomputable def missing (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  univ.filter (fun x => D A x ⊆ V)
private noncomputable abbrev hits (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :=
  (heads A 2).filter (fun x => D A x ⊆ V)

private theorem nested (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : y ∈ D A x) : D A y ⊆ D A x :=
  bonsai_descendants_nested hA ((bonsai_descendants_mem _ _ _).mp h)

private theorem one (hA : is_bonsai_ancestor_order A) {x : Fin n} (h : (D A x).card = 1) :
    D A x = {x} :=
  (eq_of_subset_of_card_le (singleton_subset_iff.mpr (self hA x))
    (by rw [h,card_singleton])).symm

private theorem miss_le (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n)) :
    missing A V ⊆ V :=
  fun x hx => (mem_filter.mp hx).2 (self hA x)

private theorem comp (hA : is_bonsai_ancestor_order A) {x y : Fin n}
    (h : ¬ Disjoint (D A x) (D A y)) : D A x ⊆ D A y ∨ D A y ⊆ D A x :=
  bonsai_descendants_comparable hA h

private theorem small_miss (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)}
    (h : V.card ≤ 2) :
    (missing A V).card = (leaves A V).card + (hits A V).card := by
  have dis : Disjoint (leaves A V) (hits A V) := by
    rw [disjoint_left]
    intro x hx hy
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp (mem_filter.mp hy).1).2
    omega
  rw [← card_union_of_disjoint dis]
  congr 1
  ext x
  simp only [missing,hits,heads,leaves,mem_filter,mem_union,mem_univ,true_and]
  constructor
  · intro hs
    have hle := card_le_card hs
    have hp := card_pos.mpr ⟨x,self hA x⟩
    by_cases h1 : (D A x).card = 1
    · exact Or.inl ⟨hs (self hA x),h1⟩
    · exact Or.inr ⟨by omega,hs⟩
  · rintro (⟨h1,h2⟩ | ⟨_,h2⟩)
    · rw [one hA h2]; simpa using h1
    · exact h2

private theorem hits_sum (hA : is_bonsai_ancestor_order A) (V : Finset (Fin n)) :
    (∑ P ∈ V.powersetCard 2, ((hits A P).card:ℚ)) = (hits A V).card := by
  have point (P) (hp : P ∈ V.powersetCard 2) : ((hits A P).card:ℚ) =
      ∑ x ∈ heads A 2, if D A x = P then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    refine filter_congr ?_
    intro x hx
    exact ⟨fun h => eq_of_subset_of_card_le h (by rw [(mem_powersetCard.mp hp).2,
      (mem_filter.mp hx).2]),fun h => h.subset⟩
  rw [sum_congr rfl point,sum_comm]
  have row (x) (hx : x ∈ heads A 2) :
      (∑ P ∈ V.powersetCard 2, if D A x = P then (1:ℚ) else 0) =
        if D A x ⊆ V then 1 else 0 := by simp [(mem_filter.mp hx).2]
  rw [sum_congr rfl row,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

private theorem leaf_sum (A : Fin n → Fin n → Prop) {V : Finset (Fin n)}
    (h : V.card = m+2) :
    (∑ P ∈ V.powersetCard 2, ((leaves A P).card:ℚ)) =
      ((leaves A V).card:ℚ)*(m+1) := by
  have point (P) (hp : P ∈ V.powersetCard 2) : ((leaves A P).card:ℚ) =
      ∑ x ∈ leaves A V, if ({x}:Finset _) ⊆ P then (1:ℚ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    congr 2
    ext x
    simp only [leaves,mem_filter,singleton_subset_iff]
    exact ⟨fun z => ⟨⟨(mem_powersetCard.mp hp).1 z.1,z.2⟩,z.1⟩,
      fun z => ⟨z.2,z.1.2⟩⟩
  rw [sum_congr rfl point,sum_comm]
  have row (x) (hx : x ∈ leaves A V) :
      (∑ P ∈ V.powersetCard 2, if ({x}:Finset _) ⊆ P then (1:ℚ) else 0) =
        (m:ℚ)+1 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,card_filter_powersetCard_subset _ _ _
      (singleton_subset_iff.mpr (mem_filter.mp hx).1) (by simp),card_singleton,h]
    simp
  rw [sum_congr rfl row,sum_const,nsmul_eq_mul]

private def tri (s : ℚ) := s*(s-1)/2

private theorem pair_sum (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)}
    (h : V.card = m+2) (f : Finset (Fin n) → ℚ) (a b c : ℚ)
    (hf : ∀ P ∈ V.powersetCard 2, f P =
      if (missing A P).card = 0 then a else if (missing A P).card = 1 then b else c) :
    (∑ P ∈ V.powersetCard 2, f P) =
      tri (m+2)*a + ((leaves A V).card:ℚ)*(m+1)*(b-a) +
      ((hits A V).card:ℚ)*(c-b) + tri ((leaves A V).card:ℚ)*(c-2*b+a) := by
  have point (P) (hp : P ∈ V.powersetCard 2) : f P =
      a + ((leaves A P).card:ℚ)*(b-a) + ((hits A P).card:ℚ)*(c-b) +
        (if P ⊆ leaves A V then c-2*b+a else 0) := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    have both : P ⊆ leaves A V ↔ (leaves A P).card = 2 := by
      have sub : leaves A P ⊆ P := filter_subset _ _
      constructor
      · intro t
        have : leaves A P = P := Subset.antisymm sub fun x hx =>
          mem_filter.mpr ⟨hx,(mem_filter.mp (t hx)).2⟩
        rw [this,hc]
      · intro t
        have z := eq_of_subset_of_card_le sub (by omega)
        intro x hx
        exact mem_filter.mpr ⟨hs hx,(mem_filter.mp (show x ∈ leaves A P by rwa [z])).2⟩
    have eq := small_miss hA hc.le
    have le := card_le_card (miss_le hA P)
    have pos : 0 < (hits A P).card → 0 < (leaves A P).card := by
      intro g
      obtain ⟨x,hx⟩ := card_pos.mp g
      exact lt_of_lt_of_le (leaf hA x) (card_le_card
        (filter_subset_filter _ (mem_filter.mp hx).2))
    rw [hf P hp,eq,if_congr both rfl rfl]
    have d : (leaves A P).card ≤ 2 := by omega
    have e : (hits A P).card ≤ 1 := by omega
    interval_cases (leaves A P).card <;> interval_cases (hits A P).card <;>
      first | omega | (norm_num <;> ring)
  have he : (V.powersetCard 2).filter (fun P => P ⊆ leaves A V) =
      (leaves A V).powersetCard 2 := by
    ext P
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨z.1.trans (filter_subset _ _),z.2⟩,z.1⟩⟩
  rw [sum_congr rfl point,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    ← sum_mul,← sum_mul,leaf_sum A h,hits_sum hA,← sum_filter,he,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,card_powersetCard,card_powersetCard,h,Nat.cast_choose_two,
    Nat.cast_choose_two]
  push_cast
  rfl

private theorem over_pairs (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)}
    (h : V.card = m+2) (f : Finset (Fin n) → ℚ) (a b c : ℚ)
    (hf : ∀ S ⊆ V, S.card = m → f S =
      if (missing A (V \ S)).card = 0 then a else if (missing A (V \ S)).card = 1 then b else c) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m, if S ⊆ V then f S else 0) =
      tri (m+2)*a + ((leaves A V).card:ℚ)*(m+1)*(b-a) +
      ((hits A V).card:ℚ)*(c-b) + tri ((leaves A V).card:ℚ)*(c-2*b+a) := by
  rw [← sum_filter]
  have he : ((univ : Finset (Fin n)).powersetCard m).filter (fun S => S ⊆ V) =
      V.powersetCard m := by ext S; simp [and_comm]
  rw [he]
  have inv (S) (hs : S ⊆ V) : V \ (V \ S) = S := by
    ext x
    simp only [mem_sdiff]
    constructor
    · intro z; exact by_contra fun g => z.2 ⟨z.1,g⟩
    · intro z; exact ⟨hs z,fun y => y.2 z⟩
  have sub (P) (hp : P ∈ V.powersetCard 2) : V \ P ∈ V.powersetCard m := by
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
    exact mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset hs,h,hc]; omega⟩
  rw [← pair_sum hA h (fun P => f (V \ P)) a b c (by
    intro P hp
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp (sub P hp)
    rw [hf _ hs hc,inv P (mem_powersetCard.mp hp).1])]
  symm
  refine sum_bij (fun P _ => V \ P) sub ?_ ?_ (fun _ _ => rfl)
  · intro P hp Q hq e
    rw [← inv P (mem_powersetCard.mp hp).1,← inv Q (mem_powersetCard.mp hq).1,e]
  · intro S hS
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hS
    exact ⟨V \ S,mem_powersetCard.mpr ⟨sdiff_subset,by
      rw [card_sdiff_of_subset hs,h,hc]; omega⟩,inv S hs⟩

private theorem sum_erase (m : ℕ) (A : Fin n → Fin n → Prop) (V : Finset (Fin n))
    (hV : V.card = m+1) (f : Finset (Fin n) → ℚ) (a b : ℚ)
    (h : ∀ y ∈ V, f (V.erase y) =
      a + (if (bonsai_descendants A y).card = 1 then b else 0)) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m, if S ⊆ V then f S else 0) =
      ((m:ℚ)+1)*a + ((leaves A V).card:ℚ)*b := by
  rw [← sum_filter]
  have he : ((univ : Finset (Fin n)).powersetCard m).filter (fun S => S ⊆ V) =
      V.powersetCard m := by ext S; simp [and_comm]
  rw [he]
  have hsum : (∑ y ∈ V, f (V.erase y)) = ∑ S ∈ V.powersetCard m, f S := by
    refine sum_bij (fun y _ => V.erase y) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      exact mem_powersetCard.mpr ⟨erase_subset _ _,by rw [card_erase_of_mem hy,hV]; omega⟩
    · intro x hx y _ heq
      exact (erase_inj V hx).mp heq
    · intro S hS
      obtain ⟨hs,hm⟩ := mem_powersetCard.mp hS
      obtain ⟨y,hy,hi⟩ := exists_eq_insert_iff.mpr ⟨hs,by omega⟩
      exact ⟨y,by rw [← hi]; simp,by rw [← hi,erase_insert hy]⟩
  rw [← hsum,sum_congr rfl h,sum_add_distrib,← sum_filter,sum_const,sum_const,hV]
  simp [leaves]


private def scale (m : ℕ) : ℚ := (m:ℚ)*(m+1)*(m+2)*(m+3)
private noncomputable def base (A : Fin n → Fin n → Prop) (k : ℕ) (S : Finset (Fin n)) :=
  univ.filter (fun x => ¬ ((D A x).card < k ∧ D A x ⊆ Sᶜ))
private noncomputable def value (A : Fin n → Fin n → Prop) (k m : ℕ) (S : Finset (Fin n)) :=
  scale m / (base A k S).card
private noncomputable def total (A : Fin n → Fin n → Prop) (k m : ℕ) :=
  ∑ S ∈ (univ : Finset (Fin n)).powersetCard m, value A k m S

private theorem common {B : Fin n → Fin n → Prop}
    (m : ℕ) (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (D A x).card < 3 ∨ (D B (e x)).card < 3 →
        ∀ y, A x y ↔ B (e x) (e y)) :
    bonsai_fringe_count A 1 = bonsai_fringe_count B 1 ∧
    bonsai_fringe_count A 2 = bonsai_fringe_count B 2 ∧ total A 3 m = total B 3 m := by
  have aux (x : Fin n) :
      (D A x).map e.toEmbedding = D B (e x) ∨
      (3 ≤ (D A x).card ∧ 3 ≤ (D B (e x)).card) := by
    by_cases hh : 3 ≤ (D A x).card ∧ 3 ≤ (D B (e x)).card
    · exact Or.inr hh
    left
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e.toEmbedding z ∈ _ ↔ _
    rw [mem_map',bonsai_descendants_mem,bonsai_descendants_mem]
    exact hsmall x (by omega) z
  have count (i : ℕ) (hi : i ≤ 2) : bonsai_fringe_count A i = bonsai_fringe_count B i := by
    apply card_equiv e
    intro x
    change x ∈ heads A i ↔ e x ∈ heads B i
    simp only [heads,mem_filter,mem_univ,true_and]
    rcases aux x with h|h
    · rw [← h,card_map]
    · omega
  refine ⟨count 1 (by decide),count 2 (by decide),?_⟩
  unfold total value
  have hF : (univ : Finset (Fin n)).powersetCard m =
      (univ.powersetCard m).map (mapEmbedding e.toEmbedding).toEmbedding := by
    rw [← powersetCard_map,map_univ_equiv]
  conv_rhs => rw [hF,sum_map]
  apply sum_congr rfl
  intro S _
  have hc : (S.map e.toEmbedding)ᶜ = Sᶜ.map e.toEmbedding := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    change e.toEmbedding z ∈ _ ↔ e.toEmbedding z ∈ _
    rw [mem_compl,mem_map',mem_map',mem_compl]
  have ca : (base A 3 S).card = (base B 3 (S.map e.toEmbedding)).card := by
    apply card_equiv e
    intro x
    simp only [base,mem_filter,mem_univ,true_and,hc]
    rcases aux x with h|h
    · rw [← h,card_map,map_subset_map]
    · simp [not_lt_of_ge h.1,not_lt_of_ge h.2]
  rw [ca]
  rfl

private theorem leaf_partition (A : Fin n → Fin n → Prop) (V : Finset (Fin n)) :
    (leaves A Vᶜ).card + (leaves A V).card = bonsai_fringe_count A 1 := by
  unfold leaves
  rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
    disjoint_compl_left),← filter_union,union_comm,union_compl]
  rfl

private theorem two_partition (hA : is_bonsai_ancestor_order A) {x : Fin n}
    (hx : 3 ≤ (D A x).card) :
    (hits A (D A x)ᶜ).card + (hits A (D A x)).card = bonsai_fringe_count A 2 := by
  have he : hits A (D A x)ᶜ ∪ hits A (D A x) = heads A 2 := by
    ext y
    simp only [hits,mem_union,mem_filter]
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hy
      have cy : (D A y).card = 2 := hy.2
      by_cases d : Disjoint (D A y) (D A x)
      · exact Or.inl ⟨hy,subset_compl_iff_disjoint_right.mpr d⟩
      rcases comp hA d with s|s
      · exact Or.inr ⟨hy,s⟩
      · have := card_le_card s; omega
  have hd : Disjoint (hits A (D A x)ᶜ) (hits A (D A x)) := by
    rw [disjoint_left]
    intro y hy hy'
    exact mem_compl.mp ((mem_filter.mp hy).2 (self hA y)) ((mem_filter.mp hy').2 (self hA y))
  rw [← card_union_of_disjoint hd,he]
  rfl

private theorem peel (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)} {x : Fin n}
    (hx : x ∈ V) (cx : 3 ≤ (D A x).card)
    (h : ∀ y ∈ V, y ≠ x → D A y ⊆ V.erase x)
    (hv : V.card = 3) : (leaves A V).card + (hits A V).card = 2 := by
  have cs : (V.erase x).card = 2 := by rw [card_erase_of_mem hx,hv]
  have eq : missing A (V.erase x) = V.erase x := by
    apply Subset.antisymm (miss_le hA _)
    intro y hy
    exact mem_filter.mpr ⟨mem_univ _,h y (mem_erase.mp hy).2 (mem_erase.mp hy).1⟩
  have el : leaves A (V.erase x) = leaves A V := by
    ext y
    simp only [leaves,mem_filter,mem_erase]
    constructor
    · exact fun z => ⟨z.1.2,z.2⟩
    · intro z
      refine ⟨⟨?_,z.1⟩,z.2⟩
      rintro rfl
      omega
  have et : hits A (V.erase x) = hits A V := by
    ext y
    simp only [hits,mem_filter]
    constructor
    · exact fun z => ⟨z.1,z.2.trans (erase_subset _ _)⟩
    · intro z
      have cy : (D A y).card = 2 := z.1.2
      exact ⟨z.1,h _ (z.2 (self hA y)) (by rintro rfl; omega)⟩
  rw [← el,← et,← small_miss hA cs.le,eq,cs]

private theorem jump (hA : is_bonsai_ancestor_order A) (hn : n = m+5)
    (hk : 3 ≤ k) :
    total A (k+1) m - total A k m =
      ∑ x ∈ heads A k, ∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
        if S ⊆ (D A x)ᶜ then value A (k+1) m S - value A k m S else 0 := by
  unfold total
  rw [sum_comm (s:=heads A k),← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro S hS
  have cc : (Sᶜ).card = 5 := by
    rw [card_compl,Fintype.card_fin,(mem_powersetCard.mp hS).2]; omega
  have eq (x : Fin n) : S ⊆ (D A x)ᶜ ↔ D A x ⊆ Sᶜ := by
    rw [subset_compl_iff_disjoint_left,subset_compl_iff_disjoint_right]
  by_cases h : ∃ x ∈ heads A k, S ⊆ (D A x)ᶜ
  · obtain ⟨x,hx,hxs⟩ := h
    rw [sum_eq_single_of_mem x hx,if_pos hxs]
    intro y hy hne
    apply if_neg
    intro hys
    have cx : (D A x).card = k := (mem_filter.mp hx).2
    have cy : (D A y).card = k := (mem_filter.mp hy).2
    have dis : Disjoint (D A y) (D A x) := by
      by_contra hh
      apply hne
      apply bonsai_descendants_injective hA
      rcases comp hA hh with hh|hh
      · exact eq_of_subset_of_card_le hh (show (D A x).card ≤ (D A y).card by omega)
      · exact (eq_of_subset_of_card_le hh (by omega)).symm
    have := card_le_card (union_subset ((eq _).mp hys) ((eq _).mp hxs))
    rw [card_union_of_disjoint dis] at this
    omega
  · push Not at h
    have e : base A (k+1) S = base A k S := by
      ext x
      simp only [base,mem_filter,mem_univ,true_and]
      by_cases hs : D A x ⊆ Sᶜ
      · have hne : (D A x).card ≠ k :=
          fun he => h x (mem_filter.mpr ⟨mem_univ _,he⟩) ((eq x).mpr hs)
        simp only [hs,and_true]
        omega
      · simp [hs]
    unfold value
    rw [e,sub_self,sum_eq_zero (fun x hx => if_neg (h x hx))]

private theorem jump_den (hA : is_bonsai_ancestor_order A) (hn : n = m+5)
    (hk : 3 ≤ k) {x : Fin n} (cx : (D A x).card = k)
    {S : Finset (Fin n)} (hs : S ⊆ (D A x)ᶜ) (hc : S.card = m) :
    (base A (k+1) S).card + (missing A ((D A x)ᶜ \ S)).card + k = n ∧
    (base A k S).card = (base A (k+1) S).card + 1 := by
  let V := (D A x)ᶜ
  let T := V \ S
  have t : T.card ≤ 2 := by
    unfold T V
    rw [card_sdiff_of_subset hs,card_compl,Fintype.card_fin,cx,hc]; omega
  have ds : D A x ⊆ Sᶜ := subset_compl_iff_disjoint_right.mpr
    (subset_compl_iff_disjoint_left.mp hs)
  have ts : T ⊆ Sᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  have small (y : Fin n) (hy : y ∈ missing A T) : (D A y).card < k ∧ D A y ⊆ Sᶜ := by
    have h := (mem_filter.mp hy).2
    have := card_le_card h
    exact ⟨by omega,h.trans ts⟩
  have sub (y : Fin n) (hy : (D A y).card < k+1) (hys : D A y ⊆ Sᶜ) :
      y ∈ D A x ∪ missing A T := by
    by_cases d : Disjoint (D A y) (D A x)
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      exact fun z hz => mem_sdiff.mpr ⟨subset_compl_iff_disjoint_right.mpr d hz,mem_compl.mp (hys hz)⟩
    · apply mem_union_left
      rcases comp hA d with s|s
      · exact s (self hA y)
      · rw [eq_of_subset_of_card_le s (by omega)]; exact self hA y
  have v (y : Fin n) (hy : y ∈ D A x) : (D A y).card < k+1 ∧ D A y ⊆ Sᶜ := by
    have h := nested hA hy
    have := card_le_card h
    exact ⟨by omega,h.trans ds⟩
  have b : (base A (k+1) S)ᶜ = D A x ∪ missing A T := by
    ext y
    simp only [mem_compl,base,mem_filter,mem_univ,true_and,not_not]
    constructor
    · exact fun z => sub _ z.1 z.2
    · intro z
      rcases mem_union.mp z with h|h
      · exact v y h
      · obtain ⟨a,c⟩ := small y h
        exact ⟨by omega,c⟩
  have dis : Disjoint (D A x) (missing A T) :=
    Disjoint.mono_right ((miss_le hA T).trans sdiff_subset) disjoint_compl_right
  have ni : x ∉ base A (k+1) S := mem_compl.mp (by rw [b]; exact mem_union_left _ (self hA x))
  have c : base A k S = insert x (base A (k+1) S) := by
    ext y
    simp only [mem_insert,base,mem_filter,mem_univ,true_and]
    constructor
    · intro h
      by_cases hh : (D A y).card < k+1 ∧ D A y ⊆ Sᶜ
      · left
        have ne : ¬ (D A y).card < k := fun g => h ⟨g,hh.2⟩
        rcases mem_union.mp (sub y hh.1 hh.2) with hit|hit
        · exact bonsai_descendants_injective hA (eq_of_subset_of_card_le (nested hA hit) (show (D A x).card ≤ (D A y).card by omega))
        · exact False.elim (ne (small _ hit).1)
      · exact Or.inr hh
    · rintro (rfl|z) ⟨u,w⟩
      · omega
      · exact z ⟨by omega,w⟩
  constructor
  · have cc := congrArg Finset.card b
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint dis,cx] at cc
    have cl := card_le_univ (base A (k+1) S)
    rw [Fintype.card_fin] at cl
    change (base A (k+1) S).card + (missing A T).card + k = n
    omega
  · rw [c,card_insert_of_notMem ni]

private theorem miss_single (hA : is_bonsai_ancestor_order A) {V : Finset (Fin n)} {y : Fin n}
    (hy : y ∈ V) :
    (missing A (V \ V.erase y)).card = if (D A y).card = 1 then 1 else 0 := by
  have eq : V \ V.erase y = {y} := by
    ext z
    by_cases h : z = y
    · subst z; simp [hy]
    · simp [h]
  rw [eq]
  have t : missing A {y} ⊆ {y} := miss_le hA _
  split_ifs with he
  · have h : missing A {y} = {y} :=
      Subset.antisymm t (singleton_subset_iff.mpr
        (mem_filter.mpr ⟨mem_univ _,(one hA he).subset⟩))
    rw [h,card_singleton]
  · apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro x hx
    have e := mem_singleton.mp (t hx)
    subst x
    have hh := card_le_card (mem_filter.mp hx).2
    rw [card_singleton] at hh
    have := card_pos.mpr ⟨y,self hA y⟩
    omega

private theorem affine (A : Fin n → Fin n → Prop) (k : ℕ)
    (f : Fin n → ℚ) (a b : ℚ)
    (h : ∀ x ∈ heads A k, f x = a + ((leaves A (D A x)).card:ℚ)*b) :
    (∑ x ∈ heads A k, f x) = (bonsai_fringe_count A k:ℚ)*a +
      (bonsai_fringe_leaf_total A k:ℚ)*b := by
  rw [sum_congr rfl h,sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,
    bonsai_fringe_leaf_total,Nat.cast_sum]
  rfl

private def tiny (m l d s : ℚ) :=
  tri (m+2)*(m*(m+1)) + (l-s)*(m+1)*(2*m) + (d-2+s)*(2*(m+3)) +
    tri (l-s)*6

private theorem third (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m) :
    total A 4 m - total A 3 m =
      let f := tiny m (bonsai_fringe_count A 1) (bonsai_fringe_count A 2)
      (bonsai_fringe_count A 3:ℚ)*(2*f 1 - f 2) +
        (bonsai_fringe_leaf_total A 3:ℚ)*(f 2 - f 1) := by
  let f := tiny m (bonsai_fringe_count A 1) (bonsai_fringe_count A 2)
  rw [jump hA hn (k:=3) (by decide)]
  apply affine
  intro x hx
  let V := (D A x)ᶜ
  have cx : (D A x).card = 3 := (mem_filter.mp hx).2
  have cv : V.card = m+2 := by unfold V; rw [card_compl,Fintype.card_fin,cx]; omega
  have pk : (leaves A (D A x)).card + (hits A (D A x)).card = 2 := by
    refine peel hA (self hA x) cx.ge ?_ cx
    intro y hy hne
    have sub := nested hA hy
    intro z hz
    refine mem_erase.mpr ⟨?_,sub hz⟩
    rintro rfl
    exact hne (hA.2.1 _ _ ((bonsai_descendants_mem _ _ _).mp hz)
      ((bonsai_descendants_mem _ _ _).mp hy))
  have l : ((leaves A V).card:ℚ) =
      bonsai_fringe_count A 1 - ((leaves A (D A x)).card:ℚ) :=
    eq_sub_of_add_eq (by exact_mod_cast leaf_partition A (D A x))
  have d : ((hits A V).card:ℚ) =
      (bonsai_fringe_count A 2:ℚ)-2+((leaves A (D A x)).card:ℚ) := by
    have ht := two_partition hA cx.ge
    have g : (hits A V).card + 2 = bonsai_fringe_count A 2 + (leaves A (D A x)).card :=
      by unfold V; omega
    have h : ((hits A V).card:ℚ) + 2 = (bonsai_fringe_count A 2:ℚ) + (leaves A (D A x)).card :=
      by exact_mod_cast g
    linarith
  have hv : ∀ S ⊆ V, S.card = m →
      value A 4 m S - value A 3 m S =
      if (missing A (V \ S)).card = 0 then (m:ℚ)*(m+1)
      else if (missing A (V \ S)).card = 1 then (m:ℚ)*(m+3) else ((m:ℚ)+2)*(m+3) := by
    intro S hs hc
    have hh := jump_den hA hn (by decide) cx hs hc
    change (base A 4 S).card + (missing A (V \ S)).card + 3 = n ∧
      (base A 3 S).card = (base A 4 S).card + 1 at hh
    have hl := card_le_card (miss_le hA (V \ S))
    rw [card_sdiff_of_subset hs,hc,cv] at hl
    have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold value scale
    rw [hh.2]
    split_ifs
    · rw [show (base A 4 S).card = m+2 by omega]
      push_cast
      field_simp
      <;> ring
    · rw [show (base A 4 S).card = m+1 by omega]
      push_cast
      field_simp
      <;> ring
    · rw [show (base A 4 S).card = m by omega]
      push_cast
      field_simp
      <;> ring
  rw [over_pairs hA cv _ _ _ _ hv,l,d]
  have hl := leaf hA x
  rcases (show (leaves A (D A x)).card = 1 ∨ (leaves A (D A x)).card = 2 by omega) with h|h <;>
    rw [h] <;> unfold tiny <;> push_cast <;> ring

private theorem fourth (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m) :
    total A 5 m - total A 4 m =
      (bonsai_fringe_count A 4:ℚ)*(((m:ℚ)+1)*(m*(m+3)) + bonsai_fringe_count A 1*(2*(m+3))) +
        (bonsai_fringe_leaf_total A 4:ℚ)*(-2*(m+3)) := by
  rw [jump hA hn (k:=4) (by decide)]
  apply affine
  intro x hx
  let V := (D A x)ᶜ
  have cx : (D A x).card = 4 := (mem_filter.mp hx).2
  have cv : V.card = m+1 := by unfold V; rw [card_compl,Fintype.card_fin,cx]; omega
  have l : ((leaves A V).card:ℚ) =
      bonsai_fringe_count A 1 - ((leaves A (D A x)).card:ℚ) :=
    eq_sub_of_add_eq (by exact_mod_cast leaf_partition A (D A x))
  have hv : ∀ y ∈ V, value A 5 m (V.erase y) - value A 4 m (V.erase y) =
      (m:ℚ)*(m+3) + if (D A y).card = 1 then 2*((m:ℚ)+3) else 0 := by
    intro y hy
    have hc : (V.erase y).card = m := by rw [card_erase_of_mem hy,cv]; omega
    have hh := jump_den hA hn (by decide) cx (erase_subset y V) hc
    change (base A 5 (V.erase y)).card + (missing A (V \ V.erase y)).card + 4 = n ∧
      (base A 4 (V.erase y)).card = (base A 5 (V.erase y)).card + 1 at hh
    rw [miss_single hA hy] at hh
    have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
    unfold value scale
    rw [hh.2]
    split_ifs with h
    · rw [if_pos h] at hh
      rw [show (base A 5 (V.erase y)).card = m by omega]
      push_cast
      field_simp
      <;> ring
    · rw [if_neg h] at hh
      rw [show (base A 5 (V.erase y)).card = m+1 by omega]
      push_cast
      field_simp
      <;> ring
  rw [sum_erase m A V cv (fun S => value A 5 m S - value A 4 m S) _ _ hv,l]
  ring

private theorem crowd (hA : is_bonsai_ancestor_order A) (hn : n = m+5)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    {r p q : Fin n} (hr : ∀ x, A r x) (hp : heads A (m+2) = {p}) (hq : heads A (m+1) = {q})
    (f : Fin n → Prop) [DecidablePred f] (hfr : f r)
    (hfm : ∀ x, f x → m < (D A x).card) :
    ((univ.filter f).card:ℚ) = 1 + (if f p then 1 else 0) + (if f q then 1 else 0) := by
  have cp : (D A p).card = m+2 := (mem_filter.mp (show p ∈ heads A (m+2) by rw [hp]; simp)).2
  have cq : (D A q).card = m+1 := (mem_filter.mp (show q ∈ heads A (m+1) by rw [hq]; simp)).2
  have pr : p ≠ r := (proper hA hr _).mp (by omega)
  have qr : q ≠ r := (proper hA hr _).mp (by omega)
  have pq : p ≠ q := by rintro rfl; omega
  have hf : univ.filter f = ({r,p,q} : Finset _).filter f := by
    ext x
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h
      refine ⟨?_,h⟩
      by_cases ne : x = r
      · simp [ne]
      have hi := hmax x ((proper hA hr x).mpr ne)
      have lo := hfm x h
      have h2 : x ∈ heads A (m+2) ∨ x ∈ heads A (m+1) := by
        simp only [heads,mem_filter,mem_univ,true_and]
        omega
      rw [hp,hq] at h2
      exact mem_insert_of_mem (by simpa using h2)
    · exact And.right
  rw [hf]
  by_cases a : f p <;> by_cases b : f q <;>
    simp [filter_insert,filter_singleton,hfr,a,b,Ne.symm pr,Ne.symm qr,pq] <;> norm_num

private theorem outside_row (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    {r p : Fin n} (hr : ∀ x, A r x) (cp : (D A p).card = m+2)
    {y : Fin n} (hy : y ∈ (D A p)ᶜ) (ne : y ≠ r) :
    D A y ⊆ (D A p)ᶜ.erase r := by
  have cy := (proper hA hr _).mpr ne
  have d : Disjoint (D A y) (D A p) := by
    by_contra z
    rcases comp hA z with h|h
    · exact mem_compl.mp hy (h (self hA y))
    · have eq := eq_of_subset_of_card_le h (by rw [cp]; exact hmax y cy)
      exact mem_compl.mp hy (by rw [eq]; exact self hA _)
  exact fun x hx => mem_erase.mpr ⟨fun he => excludes hA hr cy (he ▸ hx),
    subset_compl_iff_disjoint_right.mpr d hx⟩

private theorem upper_den (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    {p : Fin n} (cp : (D A p).card = m+2)
    {S : Finset (Fin n)} (hs : S ⊆ D A p) (hc : S.card = m) :
    (base A 5 S).card + (missing A (D A p \ S)).card = m+3 := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have rp : r ∉ D A p := excludes hA hr (by omega)
  have rr : (D A r).card = n := by
    have g : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
    rw [g,card_univ,Fintype.card_fin]
  let V := D A p \ S
  have c : V.card = 2 := by unfold V; rw [card_sdiff_of_subset hs,cp,hc]; omega
  have o : ((D A p)ᶜ.erase r).card = 2 := by
    rw [card_erase_of_mem (mem_compl.mpr rp),card_compl,Fintype.card_fin,cp]; omega
  have b : insert r (D A p) = base A 5 S ∪ missing A V := by
    ext y
    simp only [mem_insert,mem_union,base,missing,mem_filter,mem_univ,true_and]
    constructor
    · rintro (rfl|h)
      · left; omega
      · by_cases hys : D A y ⊆ Sᶜ
        · right
          exact fun z hz => mem_sdiff.mpr ⟨nested hA h hz,mem_compl.mp (hys hz)⟩
        · simp [hys]
    · rintro (h|h)
      · by_contra z
        obtain ⟨ne,ny⟩ := not_or.mp z
        have hy := outside_row hA hn hm hmax hr cp (mem_compl.mpr ny) ne
        have := card_le_card hy
        exact h ⟨by omega,fun t ht => mem_compl.mpr (fun g =>
          mem_compl.mp (mem_erase.mp (hy ht)).2 (hs g))⟩
      · exact Or.inr (mem_sdiff.mp (h (self hA y))).1
  have d : Disjoint (base A 5 S) (missing A V) := by
    rw [disjoint_left]
    intro y hy h
    have hit := (mem_filter.mp h).2
    have := card_le_card hit
    exact (mem_filter.mp hy).2 ⟨by omega,fun t ht => mem_compl.mpr (mem_sdiff.mp (hit ht)).2⟩
  change (base A 5 S).card + (missing A V).card = m+3
  rw [← card_union_of_disjoint d,← b,card_insert_of_notMem rp,cp]

private theorem unary (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m)
    {p q : Fin n} (cp : (D A p).card = m+2) (cq : (D A q).card = m+1) :
    D A p = insert p (D A q) ∧ p ∉ D A q ∧ leaves A (D A q) = leaves A (D A p) := by
  have sub : D A q ⊆ D A p := by
    have hd : ¬ Disjoint (D A q) (D A p) := by
      intro hd
      have := card_le_univ (D A q ∪ D A p)
      rw [card_union_of_disjoint hd,Fintype.card_fin] at this
      omega
    rcases comp hA hd with h|h
    · exact h
    · have := card_le_card h; omega
  have np : p ∉ D A q := by
    intro h
    have := card_le_card (nested hA h)
    omega
  have eq := eq_of_subset_of_card_le (insert_subset (self hA p) sub)
    (by rw [card_insert_of_notMem np,cq,cp])
  refine ⟨eq.symm,np,?_⟩
  unfold leaves
  rw [← eq,filter_insert,if_neg (show (D A p).card ≠ 1 by omega)]

private theorem double_missing (hA : is_bonsai_ancestor_order A)
    {p : Fin n} (cp : (D A p).card = m+2) {V S : Finset (Fin n)}
    (eq : D A p = insert p V) (hs : S ⊆ V) (hc : S.card = m) (hm : 5 ≤ m) :
    missing A (D A p \ S) = missing A (V \ S) := by
  have sub : V ⊆ D A p := by rw [eq]; exact subset_insert _ _
  have c : (D A p \ S).card = 2 := by rw [card_sdiff_of_subset (hs.trans sub),cp,hc]; omega
  ext y
  simp only [missing,mem_filter,mem_univ,true_and]
  constructor
  · intro hh
    intro z hz
    obtain ⟨h,ne⟩ := mem_sdiff.mp (hh hz)
    rw [eq,mem_insert] at h
    rcases h with h|h
    · subst z
      have := card_le_card ((nested hA hz).trans hh)
      omega
    · exact mem_sdiff.mpr ⟨h,ne⟩
  · exact fun h z hz => mem_sdiff.mpr ⟨sub (mem_sdiff.mp (h hz)).1,(mem_sdiff.mp (h hz)).2⟩

private def giant (m l d s : ℚ) :=
  tri (m+2)*(m*(m+1)*(m+2)) + s*(m+1)*(m*(m+1)) +
    (d-2+l-s)*(m*(m+3)) + tri s*(2*m) +
    (m+1)*(m*(m+1)*(m+2)) + s*(m*(m+1))

private theorem giant_sum (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    {p q : Fin n} (cp : (D A p).card = m+2) (cq : (D A q).card = m+1) :
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      if S ⊆ D A p then value A 5 m S else 0) +
    (∑ S ∈ (univ : Finset (Fin n)).powersetCard m,
      if S ⊆ D A q then value A 5 m S else 0) =
    giant m (bonsai_fringe_count A 1) (bonsai_fringe_count A 2) (leaves A (D A p)).card := by
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have rr : (D A r).card = n := by
    have g : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
    rw [g,card_univ,Fintype.card_fin]
  have rp := mem_compl.mpr (excludes (x:=p) hA hr (by omega))
  have e := peel hA rp (by omega) (fun _ hy ne => outside_row hA hn hm hmax hr cp hy ne)
    (by rw [card_compl,Fintype.card_fin,cp]; omega)
  have hs := leaf_partition A (D A p)
  have ht := two_partition hA (x:=p) (by omega)
  have h : ((hits A (D A p)).card:ℚ) =
      (bonsai_fringe_count A 2:ℚ)-2+bonsai_fringe_count A 1-(leaves A (D A p)).card := by
    have g : (hits A (D A p)).card + 2 + (leaves A (D A p)).card =
        bonsai_fringe_count A 2 + bonsai_fringe_count A 1 := by omega
    have t : ((hits A (D A p)).card:ℚ) + 2 + (leaves A (D A p)).card =
        (bonsai_fringe_count A 2:ℚ) + bonsai_fringe_count A 1 := by exact_mod_cast g
    linarith
  have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have hv : ∀ S ⊆ D A p, S.card = m →
      value A 5 m S =
      if (missing A (D A p \ S)).card = 0 then (m:ℚ)*(m+1)*(m+2)
      else if (missing A (D A p \ S)).card = 1 then (m:ℚ)*(m+1)*(m+3)
      else (m:ℚ)*(m+2)*(m+3) := by
    intro S s hc
    have hh := upper_den hA hn hm hmax cp s hc
    have hl := card_le_card (miss_le hA (D A p \ S))
    rw [card_sdiff_of_subset s,hc,cp] at hl
    unfold value scale
    split_ifs
    · rw [show (base A 5 S).card = m+3 by omega]
      push_cast
      field_simp
    · rw [show (base A 5 S).card = m+2 by omega]
      push_cast
      field_simp
    · rw [show (base A 5 S).card = m+1 by omega]
      push_cast
      field_simp
  obtain ⟨eq,np,le⟩ := unary hA hn hm cp cq
  have sub : D A q ⊆ D A p := by rw [eq]; exact subset_insert _ _
  have hw : ∀ y ∈ D A q, value A 5 m ((D A q).erase y) =
      (m:ℚ)*(m+1)*(m+2) + if (D A y).card = 1 then (m:ℚ)*(m+1) else 0 := by
    intro y hy
    have hc : ((D A q).erase y).card = m := by rw [card_erase_of_mem hy,cq]; omega
    rw [hv _ ((erase_subset _ _).trans sub) hc,
        double_missing hA cp eq (erase_subset _ _) hc hm,miss_single hA hy]
    by_cases h1 : (D A y).card = 1 <;> simp [h1] <;> ring
  rw [over_pairs hA cp _ _ _ _ hv,sum_erase m A (D A q) cq _ _ _ hw,le,h]
  unfold giant
  ring

private theorem strict_expansion (hA : is_bonsai_ancestor_order A) (hn : n = m+5)
    (hm : 5 ≤ m) (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    {p q : Fin n} (hp : heads A (m+2) = {p}) (hq : heads A (m+1) = {q}) :
    scale m * bonsai_strict_hook A m =
      total A 5 m + giant m (bonsai_fringe_count A 1) (bonsai_fringe_count A 2)
        (bonsai_fringe_leaf_total A (m+2)) := by
  classical
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cr : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
  have cp : (D A p).card = m+2 := (mem_filter.mp (show p ∈ heads A (m+2) by rw [hp]; simp)).2
  have cq : (D A q).card = m+1 := (mem_filter.mp (show q ∈ heads A (m+1) by rw [hq]; simp)).2
  have tips : bonsai_fringe_leaf_total A (m+2) = (leaves A (D A p)).card := by
    change (∑ x ∈ heads A (m+2), (leaves A (D A x)).card) = _
    rw [hp,sum_singleton]
  rw [tips,← giant_sum hA hn hm hmax cp cq]
  unfold bonsai_strict_hook total
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro S hS
  have hc := (mem_powersetCard.mp hS).2
  have cc : (Sᶜ).card = 5 := by rw [card_compl,Fintype.card_fin,hc]; omega
  have rS : S ⊂ D A r := by
    rw [cr]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,fun e => by
      rw [e,card_univ,Fintype.card_fin] at hc; omega⟩
  have num := crowd hA hn hmax hr hp hq (fun x => S ⊂ D A x) rS
    (fun x h => by rw [← hc]; exact card_lt_card h)
  have sp : S ⊂ D A p ↔ S ⊆ D A p :=
    ⟨fun h => h.1,fun h => Finset.ssubset_iff_subset_ne.mpr ⟨h,by intro e; rw [e] at hc; omega⟩⟩
  have sq : S ⊂ D A q ↔ S ⊆ D A q :=
    ⟨fun h => h.1,fun h => Finset.ssubset_iff_subset_ne.mpr ⟨h,by intro e; rw [e] at hc; omega⟩⟩
  rw [if_congr sp rfl rfl,if_congr sq rfl rfl] at num
  have den : (univ.filter (fun x => ¬ D A x ⊂ Sᶜ)) = base A 5 S := by
    ext y
    simp only [base,mem_filter,mem_univ,true_and]
    apply not_congr
    exact ⟨fun h => ⟨by rw [← cc]; exact card_lt_card h,h.1⟩,
      fun h => Finset.ssubset_iff_subset_ne.mpr ⟨h.2,fun e => by rw [e] at h; omega⟩⟩
  change scale m * (((univ.filter (fun x => S ⊂ D A x)).card:ℚ) /
    ((univ.filter (fun x => ¬ D A x ⊂ Sᶜ)).card:ℚ)) = _
  rw [den,num]
  unfold value
  split_ifs <;> ring

private noncomputable def terms (A : Fin n → Fin n → Prop) (m : ℕ) : ℚ :=
  let l : ℚ := bonsai_fringe_count A 1
  let d : ℚ := bonsai_fringe_count A 2
  let f := tiny m l d
  total A 3 m + (bonsai_fringe_count A 3:ℚ)*(2*f 1 - f 2) +
    (bonsai_fringe_leaf_total A 3:ℚ)*(f 2 - f 1) +
    (bonsai_fringe_count A 4:ℚ)*(((m:ℚ)+1)*(m*(m+3)) + l*(2*(m+3))) +
    (bonsai_fringe_leaf_total A 4:ℚ)*(-2*(m+3)) +
    giant m l d (bonsai_fringe_leaf_total A (m+2)) +
    (bonsai_fringe_count A 5:ℚ)*(m+2)*(m+3) +
    (bonsai_fringe_count A m:ℚ)*m*(m+1)*(m+2)

private theorem expanded (hA : is_bonsai_ancestor_order A) (hn : n = m+5) (hm : 5 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    (a : bonsai_fringe_count A (m+2) = 1) (u : bonsai_fringe_count A (m+1) = 1) :
    scale m * bonsai_hook_moment A m = terms A m := by
  obtain ⟨p,hp⟩ := card_eq_one.mp (show (heads A (m+2)).card = 1 from a)
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (heads A (m+1)).card = 1 from u)
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have cr : (D A r).card = n := by
    have g : D A r = univ := by ext; simp [D,bonsai_descendants_mem,hr]
    rw [g,card_univ,Fintype.card_fin]
  have cp : (D A p).card = m+2 := (mem_filter.mp (show p ∈ heads A (m+2) by rw [hp]; simp)).2
  have cq : (D A q).card = m+1 := (mem_filter.mp (show q ∈ heads A (m+1) by rw [hq]; simp)).2
  have ub : ((univ.filter (fun x => m < (bonsai_descendants A x).card)).card:ℚ) = 3 := by
    have h := crowd hA hn hmax hr hp hq (fun x => m < (D A x).card)
      (by omega) (fun _ t => t)
    rw [h,if_pos (by omega),if_pos (by omega)]
    norm_num
  have mq : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have fs : scale m * ((bonsai_fringe_count A 5:ℚ) / ((m:ℚ)*(m+1))) =
      (bonsai_fringe_count A 5:ℚ)*(m+2)*(m+3) := by unfold scale; field_simp
  have fg : scale m * ((bonsai_fringe_count A m:ℚ) / ((m:ℚ)+3)) =
      (bonsai_fringe_count A m:ℚ)*m*(m+1)*(m+2) := by unfold scale; field_simp
  rw [bonsai_hook_two_sizes hA (by omega) (by omega) (by omega),ub,
      show n-m = 5 by omega,mul_add,mul_add,fs,fg,strict_expansion hA hn hm hmax hp hq]
  have th := third hA hn hm
  dsimp only at th
  have fo := fourth hA hn hm
  rw [show total A 5 m = _ from (sub_eq_iff_eq_add.mp fo),
    show total A 4 m = _ from (sub_eq_iff_eq_add.mp th)]
  unfold terms
  ring

private theorem compare (hn : n = m+5)
    (ht : terms A m = terms B m) (hr : total A 3 m = total B 3 m)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hd : bonsai_fringe_count A 2 = bonsai_fringe_count B 2)
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (h3 : bonsai_fringe_leaf_total A 3 + 1 = bonsai_fringe_leaf_total B 3)
    (h4 : bonsai_fringe_count A 4 + 1 = bonsai_fringe_count B 4)
    (hp : bonsai_fringe_leaf_total A (m+2) + 1 = bonsai_fringe_count A 1)
    (hq : bonsai_fringe_leaf_total B (m+2) + 2 = bonsai_fringe_count B 1) :
    ((m:ℤ)*((m:ℤ)+1)*(m+2))*((bonsai_fringe_count A m:ℤ)-bonsai_fringe_count B m) +
    ((m:ℤ)+2)*(m+3)*((bonsai_fringe_count A 5:ℤ)-bonsai_fringe_count B 5) -
    2*((m:ℤ)+3)*((bonsai_fringe_leaf_total A 4:ℤ)-bonsai_fringe_leaf_total B 4) =
      8*(m:ℤ)+18 := by
  have p : (bonsai_fringe_leaf_total A (m+2):ℚ) = (bonsai_fringe_count A 1:ℚ)-1 :=
    eq_sub_of_add_eq (by exact_mod_cast hp)
  have q : (bonsai_fringe_leaf_total B (m+2):ℚ) = (bonsai_fringe_count B 1:ℚ)-2 :=
    eq_sub_of_add_eq (by exact_mod_cast hq)
  unfold terms at ht
  dsimp only at ht
  rw [p,q,hr,hl,hd,hc,← h3,← h4] at ht
  unfold giant tiny tri at ht
  push_cast at ht
  apply Int.cast_injective (α:=ℚ)
  push_cast
  linear_combination ht

private theorem arithmetic {m r a b : ℤ} (hm : 5 ≤ m)
    (ha : -m ≤ 5*a ∧ 5*a ≤ m) (hb : -m-2 ≤ 2*b ∧ 2*b ≤ m-6)
    (h : (m*(m+1)*(m+2))*r + (m+2)*(m+3)*a - 2*(m+3)*b = 8*m+18) : False := by
  have hp : 0 ≤ (m+2)*(m+3) := by
    have : 0 < m := by omega
    positivity
  have hp' : 0 ≤ m+3 := by omega
  have hp'' : 0 ≤ m*(m+1)*(m+2) := by
    have : 0 < m := by omega
    positivity
  have x := mul_le_mul_of_nonneg_left ha.1 hp
  have y := mul_le_mul_of_nonneg_left ha.2 hp
  have u := mul_le_mul_of_nonneg_left hb.1 hp'
  have v := mul_le_mul_of_nonneg_left hb.2 hp'
  have z : 0 ≤ (m-5)*(m-5) := mul_self_nonneg _
  have w : 0 ≤ (m-5)*((m-5)*(m-5)) := mul_nonneg (by omega) z
  have t : r = 0 := by
    rcases lt_trichotomy r 0 with g|g|g
    · have := mul_le_mul_of_nonneg_left (show r ≤ -1 by omega) hp''
      linarith
    · exact g
    · have := mul_le_mul_of_nonneg_left (show 1 ≤ r by omega) hp''
      linarith
  rw [t,mul_zero] at h
  have e : (m+3) ∣ (6:ℤ) :=
    ⟨8-((m+2)*a-2*b),by linarith⟩
  have := Int.le_of_dvd (by decide : (0:ℤ) < 6) e
  omega

private theorem large (hA : is_bonsai_ancestor_order A)
    (hn : n = k + m + 1) (hk : 2 ≤ k) (hm : k+1 ≤ m)
    (hmax : ∀ x, (D A x).card < n → (D A x).card ≤ m+1)
    (hb : bonsai_fringe_count A (m+1) ≠ 0) :
    bonsai_fringe_count A (m+1) = 1 ∧
    k * bonsai_fringe_count A k ≤ m ∧ (k+1) * bonsai_fringe_count A (k+1) ≤ m ∧
    bonsai_fringe_leaf_total A (m+1) < bonsai_fringe_count A 1 ∧
    bonsai_fringe_count A 1 + 1 ≤ bonsai_fringe_leaf_total A (m+1) + k := by
  have hc : bonsai_fringe_count A (m+1) = 1 := by
    have h := bonsai_fringe_packing hA (k:=m+1) (by omega)
    by_contra hh
    have := Nat.mul_le_mul_left (m+1) (show 2 ≤ bonsai_fringe_count A (m+1) by omega)
    omega
  obtain ⟨z,hz⟩ := card_eq_one.mp (show (heads A (m+1)).card = 1 from hc)
  have cz : (D A z).card = m+1 :=
    (mem_filter.mp (show z ∈ heads A (m+1) by rw [hz]; simp)).2
  refine ⟨hc,pack hA hn hk cz le_rfl (by omega),pack hA hn hk cz (by omega) hm,?_⟩
  have cl : bonsai_fringe_leaf_total A (m+1) = (leaves A (D A z)).card := by
    change (∑ x ∈ heads A (m+1), (leaves A (D A x)).card) = _
    rw [hz,sum_singleton]
  let V := (D A z)ᶜ
  have cv : V.card = k := by unfold V; rw [card_compl,Fintype.card_fin,cz]; omega
  have sum : (leaves A (D A z)).card + (leaves A V).card = bonsai_fringe_count A 1 := by
    unfold leaves V
    rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (filter_subset _ _)
      disjoint_compl_right),← filter_union,union_compl]
    rfl
  obtain ⟨r,hr⟩ := hA.2.2.2.1
  have rv : r ∈ V := mem_compl.mpr (excludes hA hr (by omega))
  have hi : (leaves A V).card < k := by
    have nr : r ∉ leaves A V := fun h => (proper hA hr r).mp
      (by rw [(mem_filter.mp h).2]; omega) rfl
    have b := card_le_card (insert_subset rv (filter_subset (fun x => (D A x).card = 1) V))
    rw [card_insert_of_notMem nr,cv] at b
    exact b
  have lo : 0 < (leaves A V).card := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (V.erase r).card by
      rw [card_erase_of_mem rv,cv]; omega)
    obtain ⟨xr,xv⟩ := mem_erase.mp hx
    have sep : Disjoint (D A x) (D A z) := by
      by_contra h
      rcases bonsai_descendants_comparable hA h with sub|sub
      · exact mem_compl.mp xv (sub (self hA x))
      · have eq : D A z = D A x :=
          eq_of_subset_of_card_le sub (by rw [cz]; exact hmax _ ((proper hA hr x).mpr xr))
        exact mem_compl.mp xv (by rw [eq]; exact self hA _)
    obtain ⟨y,hy⟩ := card_pos.mp (leaf hA x)
    obtain ⟨hy,cy⟩ := mem_filter.mp hy
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_compl.mpr (disjoint_left.mp sep hy),cy⟩⟩
  omega



private theorem resolve (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hn : n = m+5) (hm : 5 ≤ m)
    (ma : ∀ x, (D A x).card < n → (D A x).card ≤ m+2)
    (mb : ∀ x, (D B x).card < n → (D B x).card ≤ m+2)
    (a : bonsai_fringe_count A (m+2) = 1) (b : bonsai_fringe_count B (m+2) = 1)
    (u : bonsai_fringe_count A (m+1) = 1) (v : bonsai_fringe_count B (m+1) = 1)
    (ht : bonsai_hook_moment A m = bonsai_hook_moment B m)
    (hr : total A 3 m = total B 3 m)
    (hl : bonsai_fringe_count A 1 = bonsai_fringe_count B 1)
    (hd : bonsai_fringe_count A 2 = bonsai_fringe_count B 2)
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (h3 : bonsai_fringe_leaf_total A 3 + 1 = bonsai_fringe_leaf_total B 3)
    (h4 : bonsai_fringe_count A 4 + 1 = bonsai_fringe_count B 4)
    (h : bonsai_fringe_leaf_total A (m+2) = bonsai_fringe_leaf_total B (m+2) + 1) : False := by
  have he : terms A m = terms B m := by
    rw [← expanded hA hn hm ma a u,← expanded hB hn hm mb b v,ht]
  obtain ⟨_,_,_,la,_⟩ := large (m:=m+1) (k:=3) hA (by omega) (by decide) (by omega) ma
    (by rw [a]; decide)
  obtain ⟨_,_,_,_,lb⟩ := large (m:=m+1) (k:=3) hB (by omega) (by decide) (by omega) mb
    (by rw [b]; decide)
  rw [show m+1+1=m+2 by omega] at la lb
  have e := compare hn he hr hl hd hc h3 h4 (by omega) (by omega)
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (heads A (m+1)).card = 1 from u)
  obtain ⟨y,hy⟩ := card_eq_one.mp (show (heads B (m+1)).card = 1 from v)
  have cx : (D A x).card = m+1 := (mem_filter.mp (show x ∈ heads A (m+1) by rw [hx]; simp)).2
  have cy : (D B y).card = m+1 := (mem_filter.mp (show y ∈ heads B (m+1) by rw [hy]; simp)).2
  have pa := pack hA (k:=4) (by omega) (by decide) cx (j:=4) le_rfl (by omega)
  have pb := pack hB (k:=4) (by omega) (by decide) cy (j:=4) le_rfl (by omega)
  have qa := pack hA (k:=4) (by omega) (by decide) cx (j:=5) (by decide) hm
  have qb := pack hB (k:=4) (by omega) (by decide) cy (j:=5) (by decide) hm
  have aa := leaf_bounds hA (k:=4) (by decide)
  have bb := leaf_bounds hB (k:=4) (by decide)
  exact arithmetic (by omega) (by omega) (by omega) e

end BonsaiFifth

theorem bonsai_side_unary_obstruction {n : ℕ} (hn : 10 ≤ n) {A B : Fin n → Fin n → Prop}
    (hA : is_bonsai_ancestor_order A) (hB : is_bonsai_ancestor_order B)
    (hmaxA : ∀ x, (bonsai_descendants A x).card < n → (bonsai_descendants A x).card ≤ n-3)
    (hmaxB : ∀ x, (bonsai_descendants B x).card < n → (bonsai_descendants B x).card ≤ n-3)
    (e : Equiv.Perm (Fin n))
    (hsmall : ∀ x, (bonsai_descendants A x).card < 3 ∨ (bonsai_descendants B (e x)).card < 3 →
      ∀ y, A x y ↔ B (e x) (e y))
    (hc : bonsai_fringe_count A 3 = bonsai_fringe_count B 3)
    (ha : bonsai_fringe_count A (n-3) = 1) (hb : bonsai_fringe_count B (n-3) = 1)
    (hu : bonsai_fringe_count A (n-4) = 1)
    (he : bonsai_hook_moment A (n-4) = bonsai_hook_moment B (n-4))
    (hf : bonsai_hook_moment A (n-5) = bonsai_hook_moment B (n-5)) :
    bonsai_fringe_leaf_total A (n-3) = bonsai_fringe_leaf_total B (n-3) := by
  let m := n-5
  have h : n = m+5 := by unfold m; omega
  have hm : 5 ≤ m := by omega
  rw [show n-3 = m+2 by omega] at hmaxA hmaxB ha hb ⊢
  rw [show n-4 = m+1 by omega] at hu he
  change bonsai_hook_moment A m = bonsai_hook_moment B m at hf
  obtain ⟨hc',_,hh⟩ := bonsai_hook_large_recovery hA hB (m:=m+1) (k:=3)
    (by omega) (by decide) (by omega) hmaxA hmaxB e hsmall hc (ha.trans hb.symm) he
  have hv := hc'.symm.trans hu
  obtain ⟨h1,h2,h3⟩ := hh rfl
  rw [show m+1+1=m+2 by omega] at h2 h3
  rw [ha] at h3
  rw [abs_le] at h3
  obtain ⟨hl,hd,hr⟩ := BonsaiFifth.common m e hsmall
  rcases lt_trichotomy (bonsai_fringe_leaf_total A (m+2))
    (bonsai_fringe_leaf_total B (m+2)) with z|z|z
  · exact False.elim (BonsaiFifth.resolve hB hA h hm hmaxB hmaxA hb ha hv hu hf.symm
      hr.symm hl.symm hd.symm hc.symm (by omega) (by omega) (by omega))
  · exact z
  · exact False.elim (BonsaiFifth.resolve hA hB h hm hmaxA hmaxB ha hb hu hv hf
      hr hl hd hc (by omega) (by omega) (by omega))
