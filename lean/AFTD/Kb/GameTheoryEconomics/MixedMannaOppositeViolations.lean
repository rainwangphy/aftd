import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_opposite_violations

Topic: fair_division   Node: 6278a4dfbe9c

Provenance: original. Related work: OP-13, arXiv:1807.10684, Theorem 2 for two agents. Opposite violations in adjacent allocations above a floor for the third agent were tested in 80713, 80721, 80747. The crossing argument works for arbitrary assignments.

Consider two complete assignments A and B of m items to three agents with additive real valuations. For each item a Boolean sign specifies that the values of both 0 and 1 are nonnegative if true and nonpositive if false. The third row is unrestricted. In A suppose 0 envies 1 even after deleting any one item from the two bundles. In B suppose 1 similarly envies 0 even after every one-item deletion. Then there is a complete assignment C giving 0 strictly more than in A, 1 strictly more than in B, and 2 at least the lesser of its two own utilities in A and B.
-/

namespace MannaSplit
open Finset

theorem crossing_prefix {m : ℕ} (r : Fin m → ℝ) (d : Finset (Fin m)) (E : ℝ)
    (hd : ∀ x ∈ d, r x < E) :
    ∃ H : ℝ → Finset (Fin m), Monotone H ∧ ∀ z : ℝ, H z ⊆ d ∧
      (z < ∑ x ∈ d, r x → z < ∑ x ∈ H z, r x) ∧
      ((∑ x ∈ H z, r x) = 0 ∨ (∑ x ∈ H z, r x) < z + E) := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, fun _ _ _ => Subset.rfl,
      fun _ => ⟨Subset.rfl, fun h => h, Or.inl (by simp)⟩⟩
  | @insert x d hx ih =>
    obtain ⟨H,hm,hH⟩ := ih (fun y hy => hd y (mem_insert_of_mem hy))
    let G := fun z : ℝ => if z < ∑ y ∈ d, r y then H z else insert x d
    refine ⟨G,?_,?_⟩
    · intro u v huv
      by_cases hv : v < ∑ y ∈ d, r y
      · have hu := lt_of_le_of_lt huv hv
        simp only [G, if_pos hu, if_pos hv]
        exact hm huv
      rw [show G v = insert x d by simp only [G, if_neg hv]]
      unfold G
      split
      · exact Subset.trans (hH u).1 (subset_insert x d)
      · exact Subset.rfl
    intro z
    by_cases hz : z < ∑ y ∈ d, r y
    · rw [show G z = H z by simp only [G, if_pos hz]]
      exact ⟨Subset.trans (hH z).1 (subset_insert x d),fun _ => (hH z).2.1 hz,(hH z).2.2⟩
    rw [show G z = insert x d by simp only [G, if_neg hz]]
    refine ⟨Subset.rfl,fun h => h,Or.inr ?_⟩
    rw [sum_insert hx]
    linarith only [le_of_not_gt hz,hd x (mem_insert_self x d)]

theorem filled_prefix {m : ℕ} (r : Fin m → ℝ) (e f : Finset (Fin m)) (E : ℝ)
    (hr : ∀ x, 0 ≤ r x) (hE : 0 < E)
    (he : ∀ x ∈ e, r x < E) (hf : ∀ x ∈ f, r x < E) :
    ∃ Q : ℝ → Finset (Fin m), Monotone Q ∧ ∀ z : ℝ, Q z ⊆ e ∧
      (0 ≤ z → z < (∑ x ∈ e, r x) + ∑ x ∈ f, r x →
        ∃ t ⊆ f, 0 < (∑ x ∈ Q z, r x) + (∑ x ∈ t, r x) - z ∧
          (∑ x ∈ Q z, r x) + (∑ x ∈ t, r x) - z < E) := by
  obtain ⟨H,hm,hH⟩ := crossing_prefix r e E he
  obtain ⟨T,_,hT⟩ := crossing_prefix r f E hf
  let Q := fun z : ℝ => H (z - ∑ x ∈ f, r x)
  refine ⟨Q,fun _ _ h => hm (sub_le_sub h le_rfl),?_⟩
  intro z
  obtain ⟨hs,hl,hu⟩ := hH (z - ∑ x ∈ f, r x)
  refine ⟨hs,?_⟩
  intro hz hlt
  have hc : z - (∑ x ∈ f, r x) < ∑ x ∈ Q z, r x := hl (by linarith only [hlt])
  have hd : z - (∑ x ∈ Q z, r x) < ∑ x ∈ f, r x := by linarith only [hc]
  obtain ⟨ht,htl,htu⟩ := hT (z - ∑ x ∈ Q z, r x)
  refine ⟨_,ht,by linarith only [htl hd],?_⟩
  rcases htu with h|h
  · have h0 : 0 ≤ ∑ x ∈ f, r x := sum_nonneg fun x _ => hr x
    change (∑ x ∈ Q z, r x) = 0 ∨ (∑ x ∈ Q z, r x) < z - (∑ x ∈ f, r x) + E at hu
    rcases hu with hu|hu
    · linarith only [h,hu,hz,hE]
    · linarith only [h,hu,h0]
  · linarith only [h]

theorem prefix_fixed {m : ℕ} (H : Finset (Fin m) → Finset (Fin m)) (hH : Monotone H) :
    ∃ p, p = H p := by
  classical
  let S := univ.filter fun p : Finset (Fin m) => p ⊆ H p
  have hs : (∅ : Finset (Fin m)) ∈ S := mem_filter.mpr ⟨mem_univ _,empty_subset _⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image S Finset.card ⟨_,hs⟩
  have h : p ⊆ H p := (mem_filter.mp hp).2
  have next_mem : H p ∈ S := mem_filter.mpr ⟨mem_univ _,hH h⟩
  exact ⟨p,eq_of_subset_of_card_le h (hm _ next_mem)⟩

theorem prefixes {m : ℕ} (r s : Fin m → ℝ) (hr : ∀ x, 0 ≤ r x) (hs : ∀ x, 0 ≤ s x)
    (a e f g : Finset (Fin m)) (E F : ℝ) (hE : 0 < E) (hF : 0 < F)
    (he : ∀ x ∈ e, r x < E) (hf : ∀ x ∈ f, r x < E)
    (ha : ∀ x ∈ a, s x < F) (hg : ∀ x ∈ g, s x < F)
    (h1 : (∑ x ∈ a, r x) < (∑ x ∈ e, r x) + ∑ x ∈ f, r x)
    (h2 : (∑ x ∈ e, s x) < (∑ x ∈ a, s x) + ∑ x ∈ g, s x) :
    ∃ p ⊆ a, ∃ q ⊆ e, ∃ t ⊆ f, ∃ u ⊆ g,
      (0 < (∑ x ∈ q, r x) + (∑ x ∈ t, r x) - ∑ x ∈ a \ p, r x) ∧
      ((∑ x ∈ q, r x) + (∑ x ∈ t, r x) - ∑ x ∈ a \ p, r x) < E ∧
      (0 < (∑ x ∈ p, s x) + (∑ x ∈ u, s x) - ∑ x ∈ e \ q, s x) ∧
      ((∑ x ∈ p, s x) + (∑ x ∈ u, s x) - ∑ x ∈ e \ q, s x) < F := by
  obtain ⟨Q,hQm,hQ⟩ := filled_prefix r e f E hr hE he hf
  obtain ⟨P,hPm,hP⟩ := filled_prefix s a g F hs hF ha hg
  let R := fun p : Finset (Fin m) => ∑ x ∈ a \ p, r x
  let S := fun q : Finset (Fin m) => ∑ x ∈ e \ q, s x
  have hR : Antitone R := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff_right _ h) (fun x _ _ => hr x)
  have hS : Antitone S := fun _ _ h =>
    sum_le_sum_of_subset_of_nonneg (sdiff_subset_sdiff_right _ h) (fun x _ _ => hs x)
  obtain ⟨p,hp⟩ := prefix_fixed (fun p => P (S (Q (R p))))
    (fun _ _ h => hPm (hS (hQm (hR h))))
  let q := Q (R p)
  change p = P (S q) at hp
  have hR0 : 0 ≤ R p := sum_nonneg fun x _ => hr x
  have hS0 : 0 ≤ S q := sum_nonneg fun x _ => hs x
  have hRa : R p ≤ ∑ x ∈ a, r x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => hr x)
  have hSe : S q ≤ ∑ x ∈ e, s x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => hs x)
  obtain ⟨t,ht,hlo,hhi⟩ := (hQ (R p)).2 hR0 (lt_of_le_of_lt hRa h1)
  obtain ⟨u,hu,hlo',hhi'⟩ := (hP (S q)).2 hS0 (lt_of_le_of_lt hSe h2)
  have hp' := (hP (S q)).1
  rw [← hp] at hp' hlo' hhi'
  exact ⟨p,hp',q,(hQ (R p)).1,t,ht,u,hu,hlo,hhi,hlo',hhi'⟩

end MannaSplit

namespace MannaSplit
open Finset MixedManna
variable {m : ℕ}
abbrev Assignment (m : ℕ) := Fin m → (Fin 3)

def side (σ : Fin m → Bool) (x : Fin m) (i j : (Fin 3)) := if σ x then i else j
def shared (σ : Fin m → Bool) (A B : Assignment m) (i j : (Fin 3)) :=
  univ.filter (fun x => A x = side σ x i j ∧ B x = side σ x i j)
def extra (σ : Fin m → Bool) (A B : Assignment m) (i j : (Fin 3)) :=
  univ.filter (fun x => A x = side σ x j i ∧ B x = 2)
def swapOn (A : Assignment m) (D : Finset (Fin m)) : Assignment m :=
  fun x => if x ∈ D then Equiv.swap (0:(Fin 3)) 1 (A x) else A x
def fails (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (i j : (Fin 3)) :=
  value v A i i < value v A i j ∧
    ∀ x ∈ allocation_bundle A i ∪ allocation_bundle A j,
      (∑ y ∈ (allocation_bundle A i).erase x, v i y) <
       ∑ y ∈ (allocation_bundle A j).erase x, v i y

theorem atom (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j)
    (sg : ∀ x, if σ x then 0 ≤ v i x else v i x ≤ 0)
    (h : fails v A i j) (x : Fin m) (hx : A x = side σ x j i) :
    |v i x| < value v A i j - value v A i i := by
  have hs := sg x
  have e : x ∈ allocation_bundle A i ∪ allocation_bundle A j := by
    cases H : σ x <;> simp [allocation_bundle,hx,side,H]
  have lt := h.2 x e
  rw [erase_value,erase_value,hx] at lt
  cases H : σ x
  · simp [side,H,ne] at hs lt
    rw [abs_of_nonpos hs]
    linarith only [lt]
  · simp [side,H,ne.symm] at hs lt
    rw [abs_of_nonneg hs]
    linarith only [lt]

theorem swing (v : (Fin 3) → Fin m → ℝ) (A : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (hi : Equiv.swap (0:(Fin 3)) 1 i = j)
    (D : Finset (Fin m)) :
    value v (swapOn A D) i i = value v A i i +
       ∑ x ∈ D, ((if A x = j then v i x else 0) - (if A x = i then v i x else 0)) := by
  have ed : D = univ.filter (fun x => x ∈ D) := by ext; simp
  simp only [value,allocation_bundle,sum_filter]
  conv_rhs => rhs; rw [ed, sum_filter]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : Equiv.swap (0:(Fin 3)) 1 (A x) = i ↔ A x = j := by
    rw [Equiv.swap_apply_eq_iff,hi]
  by_cases h : x ∈ D
  · simp [swapOn,h,eq]
  simp [swapOn,h]

theorem balance (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (hi : Equiv.swap (0:(Fin 3)) 1 i = j)
    (hj : Equiv.swap (0:(Fin 3)) 1 j = i) (nj : j ≠ 2) (ni : i ≠ 2)
    (sg : ∀ x, if σ x then 0 ≤ v i x else v i x ≤ 0)
    (p q t : Finset (Fin m)) (hq : q ⊆ shared σ A B j i) (ht : t ⊆ extra σ A B i j)
    (low : 0 < (∑ x ∈ q, |v i x|) + (∑ x ∈ t, |v i x|) -
      ∑ x ∈ shared σ A B i j \ p, |v i x|)
    (up : (∑ x ∈ q, |v i x|) + (∑ x ∈ t, |v i x|) -
      (∑ x ∈ shared σ A B i j \ p, |v i x|) < value v A i j - value v A i i) :
    let L := swapOn A ((q ∪ t) ∪ (shared σ A B i j \ p))
    (∀ k, k ≠ (2:(Fin 3)) → value v A i i < value v L i k) ∧
      value v L 2 2 = value v A 2 2 := by
  let N := shared σ A B i j \ p
  let D := q ∪ t ∪ N
  let L := swapOn A D
  let δ := fun x => (if A x = j then v i x else 0) - (if A x = i then v i x else 0)
  have dn (x) (h : x ∈ N) : A x = side σ x i j :=
    (mem_filter.mp (mem_sdiff.mp h).1).2.1
  have dq (x) (h : x ∈ q ∪ t) : A x = side σ x j i := by
    rcases mem_union.mp h with a|a
    · exact (mem_filter.mp (hq a)).2.1
    exact (mem_filter.mp (ht a)).2.1
  have dis : Disjoint (q ∪ t) N := by
    apply disjoint_left.mpr
    intro x h g
    have e := (dn x g).symm.trans (dq x h)
    cases H : σ x <;> simp [side,H,ne,ne.symm] at e
  have dt : Disjoint q t := by
    apply disjoint_left.mpr
    intro x h g
    have e := (mem_filter.mp (hq h)).2.2.symm.trans (mem_filter.mp (ht g)).2.2
    cases H : σ x <;> simp [side,H,nj,ni] at e
  have c1 : ∑ x ∈ q ∪ t, δ x = (∑ x ∈ q, |v i x|) + (∑ x ∈ t, |v i x|) := by
    rw [← sum_union dt]
    apply sum_congr rfl
    intro x hx
    have hs := sg x
    cases H : σ x
    · simp [H] at hs
      simp [δ,dq x hx,side,H,ne,abs_of_nonpos hs]
    · simp [H] at hs
      simp [δ,dq x hx,side,H,ne.symm,abs_of_nonneg hs]
  have c2 : ∑ x ∈ N, δ x = -(∑ x ∈ N, |v i x|) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro x hx
    have hs := sg x
    cases H : σ x
    · simp [H] at hs
      simp [δ,dn x hx,side,H,ne.symm,abs_of_nonpos hs]
    · simp [H] at hs
      simp [δ,dn x hx,side,H,ne,abs_of_nonneg hs]
  have hm : ∑ x ∈ D, δ x = (∑ x ∈ q, |v i x|) + (∑ x ∈ t, |v i x|) -
      ∑ x ∈ shared σ A B i j \ p, |v i x| := by
    unfold D
    rw [sum_union dis,c1,c2,sub_eq_add_neg]
  rw [← hm] at low up
  have h1 : value v L i i = value v A i i + ∑ x ∈ D, δ x := swing v A i j ne hi D
  have h2 : value v L i j = value v A i j - ∑ x ∈ D, δ x := by
    let w := fun (_ : (Fin 3)) => v i
    have z := swing w A j i ne.symm hj D
    change value v L i j = value v A i j + ∑ x ∈ D,
        ((if A x = i then v i x else 0) - (if A x = j then v i x else 0)) at z
    rw [sub_eq_add_neg,z,← sum_neg_distrib]
    simp [δ]
  refine ⟨?_,?_⟩
  · intro k hk
    change value v A i i < value v L i k
    have e : k = i ∨ k = j := by omega
    rcases e with rfl|rfl
    · linarith only [h1,low]
    linarith only [h2,up]
  · have e : allocation_bundle L 2 = allocation_bundle A 2 := by
      ext x
      simp only [allocation_bundle,mem_filter,mem_univ,true_and,L,swapOn]
      have ex : Equiv.swap (0:(Fin 3)) 1 (A x) = 2 ↔ A x = 2 := by
        generalize A x = y
        fin_cases y <;> decide
      split <;> simp [ex]
    change value v L 2 2 = _
    simp only [value,e]
end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}

def supply (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m) (i j : (Fin 3)) :=
  (∑ x ∈ shared σ A B i j, |v i x|) <
    (∑ x ∈ shared σ A B j i, |v i x|) + ∑ x ∈ extra σ A B i j, |v i x|
noncomputable def base (σ : Fin m → Bool) (A B : Assignment m) (r : Fin m → ℝ) :=
  ∑ x ∈ univ.filter (fun x => A x ≠ 2 ∧ B x ≠ 2 ∧ σ x = false), r x
noncomputable def core (A B : Assignment m) (i : (Fin 3)) (r : Fin m → ℝ) :=
  ∑ x ∈ univ.filter (fun x => A x = i ∧ B x ≠ 2), r x
noncomputable def outside (A B : Assignment m) (i : (Fin 3)) (r : Fin m → ℝ) :=
  ∑ x ∈ univ.filter (fun x => A x = i ∧ B x = 2), r x
def meet (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m) (i j : (Fin 3)) :=
  ∃ C, value v A i i < value v C i i ∧ value v B j j < value v C j j ∧
    min (value v A 2 2) (value v B 2 2) ≤ value v C 2 2
end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}

theorem divide (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m) (i j : (Fin 3)) :
    value v A i j = core A B j (v i) + outside A B j (v i) := by
  simp only [value,allocation_bundle,core,outside,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases h : B x = 2 <;> simp [h]

theorem reverseMeet (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (h : meet v A B i j) : meet v B A j i := by
  obtain ⟨C,hc,hc',ht⟩ := h
  exact ⟨C,hc',hc,by rwa [min_comm]⟩

theorem send_out (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (ni : i ≠ 2) (nj : j ≠ 2)
    (hc : value v B j j < core A B j (v j))
    (h : ¬ meet v A B i j) : outside A B j (v i) ≤ 0 := by
  by_contra! hpos
  let T := univ.filter fun x => A x = j ∧ B x = 2
  have sub : T ⊆ allocation_bundle A j := fun x hx =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2.1⟩
  obtain ⟨C,hi,hj,hk⟩ := transfer v A i j ne T sub
  change value v C i i = value v A i i + outside A B j (v i) at hi
  change value v C j j = value v A j j - outside A B j (v j) at hj
  rw [divide v A B j j,add_sub_cancel_right] at hj
  apply h
  exact ⟨C,by rw [hi]; exact lt_add_of_pos_right _ hpos,by rw [hj]; exact hc,
    by rw [hk 2 ni.symm nj.symm]; exact min_le_left _ _⟩

theorem common_floor (σ : Fin m → Bool) (A B : Assignment m)
    (r : Fin m → ℝ) (i : (Fin 3)) (ni : i ≠ 2)
    (sg : ∀ x, if σ x then 0 ≤ r x else r x ≤ 0) :
    base σ B A r ≤ core A B i r := by
  simp only [base,core,sum_filter]
  apply sum_le_sum
  intro x _
  have hs := sg x
  by_cases e : A x = i
  · cases H : σ x <;> by_cases g : B x = 2 <;> simp [H,e,g,ni] at hs ⊢ <;> exact hs
  · cases H : σ x <;> simp [H,e] at hs ⊢
    split <;> simp [hs]
end MannaSplit

namespace MannaSplit
open Finset MixedManna

theorem cross {m : ℕ} (v : Fin 3 → Fin m → ℝ) (A B : Fin m → Fin 3) (u w : ℝ)
    (hu : ∀ i, i ≠ (2 : Fin 3) → u < value v A 0 i)
    (hw : ∀ i, i ≠ (2 : Fin 3) → w < value v B 1 i)
    (hd : ∀ x, A x ≠ 2 → B x ≠ 2 → A x ≠ B x) :
    ∃ C : Fin m → Fin 3, u < value v C 0 0 ∧ w < value v C 1 1 ∧
      min (value v A 2 2) (value v B 2 2) ≤ value v C 2 2 := by
  let R (i : Fin 3) (x : Fin m) : Fin 3 :=
    if A x = i then 0 else if B x = i then 1 else 2
  have hfirst (i : Fin 3) (hi : i ≠ 2) : u < value v (R i) 0 0 := by
    have e : allocation_bundle (R i) 0 = allocation_bundle A i := by
      ext x
      by_cases ha : A x = i <;> by_cases hb : B x = i <;>
        simp +decide [allocation_bundle, R, ha, hb]
    simpa only [value, e] using hu i hi
  have hsecond (i : Fin 3) (hi : i ≠ 2) : w < value v (R i) 1 1 := by
    have e : allocation_bundle (R i) 1 = allocation_bundle B i := by
      ext x
      by_cases ha : A x = i
      · have hb : B x ≠ i := by
          intro hb
          exact hd x (fun e => hi (ha.symm.trans e)) (fun e => hi (hb.symm.trans e)) (ha.trans hb.symm)
        simp +decide [allocation_bundle, R, ha, hb]
      · by_cases hb : B x = i <;> simp +decide [allocation_bundle, R, ha, hb]
    simpa only [value, e] using hw i hi
  have total : value v (R 0) 2 2 + value v (R 1) 2 2 =
      value v A 2 2 + value v B 2 2 := by
    simp only [value, allocation_bundle, sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    dsimp only [R]
    have h := hd x
    have classify (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases classify (A x) with ha|ha|ha <;> rcases classify (B x) with hb|hb|hb <;>
      simp +decide [ha,hb] at h ⊢
  by_cases h : min (value v A 2 2) (value v B 2 2) ≤ value v (R 0) 2 2
  · exact ⟨R 0, hfirst 0 (by decide), hsecond 0 (by decide), h⟩
  refine ⟨R 1, hfirst 1 (by decide), hsecond 1 (by decide), ?_⟩
  linarith only [total, lt_of_not_ge h, min_le_left (value v A 2 2) (value v B 2 2),
    min_le_right (value v A 2 2) (value v B 2 2)]

end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}
theorem capacity (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (ni : i ≠ 2) (nj : j ≠ 2)
    (sg : ∀ x, if σ x then 0 ≤ v i x else v i x ≤ 0)
    (h : ¬ supply σ v A B i j) :
    base σ A B (v i) ≤ value v A i i ∧ value v A i j ≤ core B A i (v i) := by
  have which (k : (Fin 3)) : k = i ∨ k = j ∨ k = 2 := by omega
  unfold supply at h
  have hle := le_of_not_gt h
  constructor
  all_goals
    refine le_of_add_le_add_right (le_trans ?_ (add_le_add le_rfl hle))
    simp only [base, core, value, allocation_bundle, shared, extra, sum_filter,
      ← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hs := sg x
    cases H : σ x
    · simp [H] at hs
      rcases which (A x) with ha|ha|ha <;> rcases which (B x) with hb|hb|hb <;>
        simp [ha, hb, side, H, ne, ne.symm, ni, ni.symm, nj, nj.symm, abs_of_nonpos hs] <;>
        linarith only [hs]
    · simp [H] at hs
      rcases which (A x) with ha|ha|ha <;> rcases which (B x) with hb|hb|hb <;>
        simp [ha, hb, side, H, ne, ne.symm, ni, ni.symm, nj, nj.symm, abs_of_nonneg hs] <;>
        linarith only [hs]
end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}
theorem alone (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (ni : i ≠ 2) (nj : j ≠ 2)
    (sg : ∀ x, if σ x then 0 ≤ v i x else v i x ≤ 0)
    (hA : fails v A i j) (hB : fails v B j i)
    (small : outside A B j (v i) ≤ 0)
    (suff : base σ A B (v i) < value v A i j) :
    meet v A B i j := by
  let d := univ.filter (fun x => A x = side σ x j i ∧ B x ≠ 2)
  let W := fun H : Finset (Fin m) =>
    univ.filter (fun x => A x ≠ 2 ∧ B x ≠ 2 ∧ (if σ x then x ∈ H else x ∉ H))
  have active (x) (hx : x ∈ d) : A x ≠ 2 ∧ B x ≠ 2 := by
    obtain ⟨ha,hb⟩ := (mem_filter.mp hx).2
    refine ⟨?_,hb⟩
    cases e : σ x <;> simp [ha,side,e,ni,nj]
  have mass (H : Finset (Fin m)) (hh : H ⊆ d) :
      (∑ x ∈ W H, v i x) = base σ A B (v i) + ∑ x ∈ H, |v i x| := by
    have e : H = univ.filter (fun x => x ∈ H) := by ext; simp
    conv_rhs => rhs; rw [e, sum_filter]
    simp only [W,base,sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ H
    · obtain ⟨ha,hb⟩ := active x (hh hx)
      have hs := sg x
      cases h : σ x
      · simp [h] at hs
        simp [hx,ha,hb,abs_of_nonpos hs]
      · simp [h] at hs
        simp [hx,ha,hb,abs_of_nonneg hs]
    · cases h : σ x <;> simp [hx]
  have full : W d = univ.filter (fun x => A x = j ∧ B x ≠ 2) := by
    ext x
    have hd (y) : y ∈ d ↔ A y = side σ y j i ∧ B y ≠ 2 := by simp [d]
    have ha : A x = i ∨ A x = j ∨ A x = 2 := by omega
    rcases ha with ha|ha|ha <;> cases h : σ x <;> by_cases hb : B x = 2 <;>
      simp [W,hd,side,h,ha,hb,ne,ne.symm,ni,nj,nj.symm]
  have eq : core A B j (v i) = base σ A B (v i) + ∑ x ∈ d, |v i x| := by
    have he := mass d (Subset.refl _)
    rw [full] at he
    exact he
  have enough : value v A i i - base σ A B (v i) < ∑ x ∈ d, |v i x| := by
    linarith only [eq,divide v A B i j,small,hA.1]
  obtain ⟨H,_,hH⟩ := crossing_prefix (fun x => |v i x|) d
    (value v A i j - value v A i i)
    (fun x hx => atom σ v A i j ne sg hA x (mem_filter.mp hx).2.1)
  let T := H (value v A i i - base σ A B (v i))
  have hs : T ⊆ d := (hH (value v A i i - base σ A B (v i))).1
  have lo : value v A i i - base σ A B (v i) < ∑ x ∈ T, |v i x| :=
    (hH (value v A i i - base σ A B (v i))).2.1 enough
  have hi : (∑ x ∈ T, |v i x|) = 0 ∨ (∑ x ∈ T, |v i x|) <
      value v A i i - base σ A B (v i) + (value v A i j - value v A i i) :=
    (hH (value v A i i - base σ A B (v i))).2.2
  let S := W T
  have lower : value v A i i < ∑ x ∈ S, v i x := by
    unfold S
    rw [mass T hs]
    linarith only [lo]
  have upper : (∑ x ∈ S, v i x) < value v A i j := by
    unfold S
    rw [mass T hs]
    rcases hi with h|h <;> linarith only [suff,h]
  have partition (X : Assignment m) (a b : (Fin 3)) (hab : a ≠ b) (ha : a ≠ 2) (hb : b ≠ 2)
      (hx : ∀ x ∈ S, X x ≠ 2) :
      ∃ C : Assignment m, value v C 2 2 = value v X 2 2 ∧
        (∀ r, value v C r a = ∑ x ∈ S, v r x) ∧
        ∀ r, value v C r b + (∑ x ∈ S, v r x) = value v X r a + value v X r b := by
    let C : Assignment m := fun x => if X x = 2 then 2 else if x ∈ S then a else b
    have coreS : allocation_bundle C a = S := by
      ext x
      by_cases h : x ∈ S
      · simp [allocation_bundle,C,h,hx x h]
      · by_cases e : X x = 2 <;> simp [allocation_bundle,C,h,e,ha.symm,hab.symm]
    refine ⟨C,?_,fun r => by simp only [value,coreS],?_⟩
    · have e : allocation_bundle C 2 = allocation_bundle X 2 := by
        ext x
        by_cases h : x ∈ S <;> by_cases g : X x = 2 <;>
          simp [allocation_bundle,C,h,g,ha,hb]
      simp only [value,e]
    · intro r
      rw [← coreS]
      change value v C r b + value v C r a = _
      simp only [value,allocation_bundle,sum_filter,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      have h : X x = a ∨ X x = b ∨ X x = 2 := by omega
      rcases h with h|h|h <;> by_cases e : x ∈ S <;>
        simp [C,h,e,ha,hb,ha.symm,hb.symm,hab,hab.symm]
  by_cases h : value v B j j < ∑ x ∈ S, v j x
  · obtain ⟨C,hc,hj,hi⟩ := partition A j i ne.symm nj ni
      (fun x hx => (mem_filter.mp hx).2.1)
    refine ⟨C,?_,?_,?_⟩
    · linarith only [hi i,upper]
    · rwa [hj]
    · rw [hc]
      exact min_le_left _ _
  · obtain ⟨C,hc,hi,hj⟩ := partition B i j ne ni nj
      (fun x hx => (mem_filter.mp hx).2.2.1)
    refine ⟨C,?_,?_,?_⟩
    · rwa [hi]
    · linarith only [hj j,hB.1,le_of_not_gt h]
    · rw [hc]
      exact min_le_right _ _

end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}

theorem low_supply (σ : Fin m → Bool) (v : (Fin 3) → Fin m → ℝ) (A B : Assignment m)
    (i j : (Fin 3)) (ne : i ≠ j) (ni : i ≠ 2) (nj : j ≠ 2)
    (sg : ∀ x, if σ x then 0 ≤ v i x else v i x ≤ 0)
    (sg' : ∀ x, if σ x then 0 ≤ v j x else v j x ≤ 0)
    (hA : fails v A i j) (hB : fails v B j i)
    (bad : ¬ supply σ v A B i j) : meet v A B i j := by
  by_contra h
  have h' : ¬ meet v B A j i := fun w => h (reverseMeet _ _ _ _ _ w)
  obtain ⟨lo,hi⟩ := capacity σ v A B i j ne ni nj sg bad
  have outB := send_out v B A j i ne.symm nj ni (hA.1.trans_le hi) h'
  by_cases hb : base σ B A (v j) < value v B j i
  · exact h' (alone σ v B A j i ne.symm nj ni sg' hB hA outB hb)
  have hcore := (hB.1.trans_le (le_of_not_gt hb)).trans_le (common_floor σ A B (v j) j nj sg')
  have outA := send_out v A B i j ne ni nj hcore h
  exact h (alone σ v A B i j ne ni nj sg hA hB outA (lo.trans_lt hA.1))
end MannaSplit

namespace MannaSplit
open MixedManna Finset
variable {m : ℕ}

theorem separated (σ : Fin m → Bool) (A B : Assignment m)
    (p q t u : Finset (Fin m)) (hp : p ⊆ shared σ A B 0 1) (hq : q ⊆ shared σ A B 1 0)
    (ht : t ⊆ extra σ A B 0 1) (hu : u ⊆ extra σ B A 1 0) :
    let L := swapOn A (q ∪ t ∪ (shared σ A B 0 1 \ p))
    let R := swapOn B (p ∪ u ∪ (shared σ B A 1 0 \ q))
    ∀ x, L x ≠ 2 → R x ≠ 2 → L x ≠ R x := by
  intro L R x
  have pt : x ∈ p → A x = side σ x 0 1 ∧ B x = side σ x 0 1 := fun h => (mem_filter.mp (hp h)).2
  have qt : x ∈ q → A x = side σ x 1 0 ∧ B x = side σ x 1 0 := fun h => (mem_filter.mp (hq h)).2
  have tt : x ∈ t → B x = 2 := fun h => (mem_filter.mp (ht h)).2.2
  have ut : x ∈ u → A x = 2 := fun h => (mem_filter.mp (hu h)).2.2
  have hh (D : Finset (Fin m)) (O : Assignment m) (h : O x = 2) :
      swapOn O D x = 2 := by
    by_cases e : x ∈ D <;> simp +decide [swapOn,h,e]
  intro h1 h2
  have hA : A x ≠ 2 := fun h => h1 (hh _ _ h)
  have hB : B x ≠ 2 := fun h => h2 (hh _ _ h)
  have n1 : x ∉ t := fun h => hB (tt h)
  have n2 : x ∉ u := fun h => hA (ut h)
  change swapOn A _ x ≠ swapOn B _ x
  simp only [swapOn,mem_union,mem_sdiff,shared,mem_filter,mem_univ,true_and,n1,n2,or_false]
  by_cases h : A x = B x
  · have ha : A x = side σ x 0 1 ∨ A x = side σ x 1 0 := by
      generalize A x = y at hA ⊢
      cases H : σ x <;> fin_cases y <;> simp +decide [side,H] at hA ⊢
    have ne : side σ x 0 1 ≠ side σ x 1 0 := by cases H : σ x <;> simp +decide [side,H]
    have ns : Equiv.swap (0:(Fin 3)) 1 (A x) ≠ A x := by
      generalize A x = y at hA ⊢
      fin_cases y <;> simp +decide at hA ⊢
    rw [← h]
    rcases ha with ha|ha
    · have n : A x ≠ side σ x 1 0 := ha.trans_ne ne
      have nq : x ∉ q := fun e => n (qt e).1
      by_cases e : x ∈ p <;> simp [nq,e,ha,ne] <;> simp [ha] at ns <;> first | exact ns | exact Ne.symm ns
    · have n : A x ≠ side σ x 0 1 := ha.trans_ne ne.symm
      have np : x ∉ p := fun e => n (pt e).1
      by_cases e : x ∈ q <;> simp [np,e,ha,ne.symm] <;> simp [ha] at ns <;> first | exact ns | exact Ne.symm ns
  · have ne (y : (Fin 3)) : ¬ (A x = y ∧ B x = y) :=
      fun e => h (e.1.trans e.2.symm)
    have ne' (y : (Fin 3)) : ¬ (B x = y ∧ A x = y) :=
      fun e => h (e.2.trans e.1.symm)
    have np : x ∉ p := fun e => ne _ (pt e)
    have nq : x ∉ q := fun e => ne _ (qt e)
    simp [np,nq,ne,ne',h]

end MannaSplit
open MannaSplit MixedManna Finset

theorem MannaSplit.both (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (σ : Fin m → Bool) (A B : Fin m → Fin 3)
    (rSign : ∀ x, if σ x then 0 ≤ v 0 x else v 0 x ≤ 0)
    (sSign : ∀ x, if σ x then 0 ≤ v 1 x else v 1 x ≤ 0)
    (hA : fails v A 0 1) (hB : fails v B 1 0)
    (h1 : (∑ x ∈ shared σ A B 0 1, |v 0 x|) <
      (∑ x ∈ shared σ A B 1 0, |v 0 x|) + ∑ x ∈ extra σ A B 0 1, |v 0 x|)
    (h2 : (∑ x ∈ shared σ A B 1 0, |v 1 x|) <
      (∑ x ∈ shared σ A B 0 1, |v 1 x|) + ∑ x ∈ extra σ B A 1 0, |v 1 x|) :
    ∃ C : Fin m → Fin 3, value v A 0 0 < value v C 0 0 ∧
      value v B 1 1 < value v C 1 1 ∧
      min (value v A 2 2) (value v B 2 2) ≤ value v C 2 2 := by
  have eq (i j : (Fin 3)) : shared σ A B i j = shared σ B A i j := by
    ext x; simp [shared,and_comm]
  have fa := atom σ v A 0 1 (by decide) rSign hA
  have fb := atom σ v B 1 0 (by decide) sSign hB
  obtain ⟨p,hp,q,hq,t,ht,u,hu,la,ua,lb,ub⟩ :=
    prefixes (fun x => |v 0 x|) (fun x => |v 1 x|) (fun x => abs_nonneg _)
      (fun x => abs_nonneg _) (shared σ A B 0 1) (shared σ A B 1 0) (extra σ A B 0 1) (extra σ B A 1 0) _ _ (sub_pos.mpr hA.1) (sub_pos.mpr hB.1)
      (fun x hx => fa x (mem_filter.mp hx).2.1)
      (fun x hx => fa x (mem_filter.mp hx).2.1)
      (fun x hx => fb x (mem_filter.mp hx).2.2)
      (fun x hx => fb x (mem_filter.mp hx).2.1) h1 h2
  obtain ⟨l,l2⟩ := balance σ v A B 0 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) rSign p q t hq ht la ua
  have sep := separated σ A B p q t u hp hq ht hu
  rw [eq 0 1] at hp
  rw [eq 1 0] at lb ub
  obtain ⟨r,r2⟩ := balance σ v B A 1 0 (by decide) (by decide) (by decide)
    (by decide) (by decide) sSign q p u hp hu lb ub
  rw [← l2,← r2]
  exact cross v _ _ _ _ l r sep

theorem mixed_manna_opposite_violations (m : ℕ) (v : Fin 3 → Fin m → ℝ)
    (σ : Fin m → Bool) (A B : Fin m → Fin 3)
    (rSign : ∀ x, if σ x then 0 ≤ v 0 x else v 0 x ≤ 0)
    (sSign : ∀ x, if σ x then 0 ≤ v 1 x else v 1 x ≤ 0)
    (hA : MixedManna.value v A 0 0 < MixedManna.value v A 0 1 ∧
      ∀ x ∈ allocation_bundle A 0 ∪ allocation_bundle A 1,
        (∑ y ∈ (allocation_bundle A 0).erase x, v 0 y) <
          ∑ y ∈ (allocation_bundle A 1).erase x, v 0 y) (hB : MixedManna.value v B 1 1 < MixedManna.value v B 1 0 ∧
      ∀ x ∈ allocation_bundle B 1 ∪ allocation_bundle B 0,
        (∑ y ∈ (allocation_bundle B 1).erase x, v 1 y) <
          ∑ y ∈ (allocation_bundle B 0).erase x, v 1 y) :
    ∃ C : Fin m → Fin 3, MixedManna.value v A 0 0 < MixedManna.value v C 0 0 ∧
      MixedManna.value v B 1 1 < MixedManna.value v C 1 1 ∧
      min (MixedManna.value v A 2 2) (MixedManna.value v B 2 2) ≤ MixedManna.value v C 2 2 := by
  by_cases h : supply σ v A B 0 1
  · by_cases k : supply σ v B A 1 0
    · unfold supply at k
      have eq (i j : (Fin 3)) : shared σ B A i j = shared σ A B i j := by
        ext x; simp [shared,and_comm]
      rw [eq,eq] at k
      exact MannaSplit.both m v σ A B rSign sSign hA hB h k
    exact reverseMeet _ _ _ _ _ (low_supply σ v B A 1 0 (by decide) (by decide) (by decide)
      sSign rSign hB hA k)
  exact low_supply σ v A B 0 1 (by decide) (by decide) (by decide) rSign sSign hA hB h
