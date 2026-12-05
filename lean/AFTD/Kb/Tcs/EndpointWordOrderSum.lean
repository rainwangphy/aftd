import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointPeelWordMass
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# endpoint_word_order_sum

Topic: graphs   Node: e6a5c74073a5

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

For a nonempty path, summing any statistic of the endpoint removal order over all two-way coin histories counts every admissible removal order twice. The last position can be read from either end.
-/

open Finset

theorem endpoint_peel_compare {n : ℕ} (S : Finset ℕ) {i j : Fin n} (h : i < j) :
    endpoint_peel_order n S i < endpoint_peel_order n S j ↔ i.val ∈ S := by
  let L (k : ℕ) := range k ∩ S
  let R (k : ℕ) := range k \ S
  have hL : L i.val ⊆ L j.val := by
    intro a ha
    exact mem_inter.mpr ⟨range_mono h.le (mem_inter.mp ha).1,(mem_inter.mp ha).2⟩
  have hR : R i.val ⊆ R j.val := by
    intro a ha
    exact mem_sdiff.mpr ⟨range_mono h.le (mem_sdiff.mp ha).1,(mem_sdiff.mp ha).2⟩
  have lj := card_le_card hL
  have rj := card_le_card hR
  have totj : (R j.val).card + (L j.val).card = j.val := by
    simpa [R,L] using card_sdiff_add_card_inter (range j.val) S
  have toti : (R i.val).card + (L i.val).card = i.val := by
    simpa [R,L] using card_sdiff_add_card_inter (range i.val) S
  have lhs (hi : i.val ∈ S) : (L i.val).card < (L j.val).card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hL,?_⟩)
    intro H
    have hh : i.val ∈ L j.val := by simp [L,hi,show i.val < j.val from h]
    rw [←H] at hh
    simpa [L] using hh
  have rhs (hi : i.val ∉ S) : (R i.val).card < (R j.val).card := by
    apply card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hR,?_⟩)
    intro H
    have hh : i.val ∈ R j.val := by simp [R,hi,show i.val < j.val from h]
    rw [←H] at hh
    simpa [R] using hh
  change (if i.val ∈ S then (L i.val).card else n-1-(R i.val).card) <
    (if j.val ∈ S then (L j.val).card else n-1-(R j.val).card) ↔ _
  have hj := j.isLt
  by_cases hi : i.val ∈ S <;> by_cases hk : j.val ∈ S <;> simp [hi,hk]
  · exact lhs hi
  · have := lhs hi; omega
  · have := rhs hi; omega
  · have := rhs hi; omega

theorem peel_perm_eq_of_comparisons {n : ℕ} (g h : Equiv.Perm (Fin n))
    (hh : ∀ i j, i < j → (g i < g j ↔ h i < h j)) : g = h := by
  have all (i j : Fin n) : g i < g j ↔ h i < h j := by
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hh i j hij
    · simp
    · have h1 := hh j i hji
      have h2 : g i ≠ g j := g.injective.ne hji.ne.symm
      have h3 : h i ≠ h j := h.injective.ne hji.ne.symm
      constructor
      · intro hl
        exact lt_of_le_of_ne (not_lt.mp (fun bad => hl.not_gt (h1.mpr bad))) h3
      · intro hl
        exact lt_of_le_of_ne (not_lt.mp (fun bad => hl.not_gt (h1.mp bad))) h2
  have H : StrictMono (fun x => h (g.symm x)) := by
    intro x y hxy
    exact (all _ _).mp (by simpa using hxy)
  apply Equiv.ext
  intro i
  have he := congrFun H.eq_id (g i)
  simpa using he.symm

noncomputable def path_peel_orders (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (range (n-1)).powerset.image (endpoint_peel_order n)

theorem path_peel_order_mem {n : ℕ} (p : Equiv.Perm (Fin n)) :
    p ∈ path_peel_orders n ↔ ∀ i j k, i < j → i < k → (p i < p j ↔ p i < p k) := by
  classical
  constructor
  · intro h
    obtain ⟨S,_,rfl⟩ := mem_image.mp h
    intro i j k hij hik
    rw [endpoint_peel_compare S hij,endpoint_peel_compare S hik]
  · intro H
    let S := (range (n-1)).filter fun i => ∃ a b : Fin n, a.val=i ∧ a<b ∧ p a<p b
    apply mem_image.mpr ⟨S,mem_powerset.mpr (filter_subset _ _),?_⟩
    apply peel_perm_eq_of_comparisons
    intro i j hij
    rw [endpoint_peel_compare S hij]
    constructor
    · intro hi
      obtain ⟨a,b,ha,hab,hp⟩ := (mem_filter.mp hi).2
      have ha' : a=i := Fin.ext ha
      subst a
      exact (H i b j hab hij).mp hp
    · intro hp
      have hj := j.isLt
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),i,j,rfl,hij,hp⟩

theorem path_peel_order_unique_bits {n : ℕ} {S T : Finset ℕ}
    (hS : S ⊆ range (n-1)) (hT : T ⊆ range (n-1))
    (he : endpoint_peel_order n S = endpoint_peel_order n T) : S=T := by
  ext i
  by_cases hi : i<n-1
  · let k : Fin n := ⟨i, by omega⟩
    let l : Fin n := ⟨i+1,by omega⟩
    have hkl : k<l := by simp [k,l,Fin.lt_def]
    have ha := endpoint_peel_compare S hkl
    have hb := endpoint_peel_compare T hkl
    rw [he] at ha
    exact ha.symm.trans hb
  · exact iff_of_false (fun hh => hi (mem_range.mp (hS hh))) (fun hh => hi (mem_range.mp (hT hh)))

theorem endpoint_peel_ignore_last {n : ℕ} (S : Finset ℕ) :
    endpoint_peel_order (n+1) (insert n S) = endpoint_peel_order (n+1) S := by
  apply peel_perm_eq_of_comparisons
  intro i j hij
  rw [endpoint_peel_compare _ hij,endpoint_peel_compare _ hij,mem_insert]
  have hj := j.isLt
  have hi : i.val ≠ n := by omega
  simp [hi]

open Finset in
theorem endpoint_word_order_sum {n : ℕ} (hn : 0<n) (f : Equiv.Perm (Fin n) → ℝ) :
    ∑ S ∈ (range n).powerset, f (endpoint_peel_order n S) = 2 * ∑ e ∈ path_peel_orders n, f e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  unfold path_peel_orders
  change (∑ S ∈ (range (k+1)).powerset, f (endpoint_peel_order (k+1) S)) =
    2 * ∑ e ∈ (range k).powerset.image (endpoint_peel_order (k+1)), f e
  rw [sum_image]
  · rw [range_add_one,sum_powerset_insert notMem_range_self]
    simp_rw [endpoint_peel_ignore_last]
    ring
  · intro S hs T ht h
    exact path_peel_order_unique_bits (n := k+1) (mem_powerset.mp hs) (mem_powerset.mp ht) h
