import AFTD.Prelude

/-!
# two_slot_welfare_four_point

Topic: fair_division   Node: f843459a229f

Provenance: helper lemma. OP-4563, IN-2947. The standard four-point exchange inequality for two omitted rows of an assignment problem.

Given any real n by n weight matrix and two distinct distinguished columns a and b, the maximum total weight of assigning the other columns to all rows except i and j, for distinct i,j, extends to a symmetric real array d such that for four distinct rows the sum d(i,k)+d(j,l) is at most the larger of d(i,j)+d(k,l) and d(i,l)+d(j,k).
-/

set_option maxHeartbeats 2500000
namespace TwoSlot
open Finset
variable {n : ℕ} {a b : Fin n}

/-- Stop the orbit from the first omitted column just before entering either omitted column. -/
lemma separate_columns (hab : a ≠ b) (f : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), a ∈ S ∧ b ∉ S ∧
      ((∀ x ∈ S, f x ∈ S) ∨ (∀ x ∈ S, Equiv.swap a b (f x) ∈ S)) := by
  classical
  let G := univ.filter fun S : Finset (Fin n) =>
    a ∈ S ∧ b ∉ S ∧ ∀ x ∈ S, f x ≠ b → f x ∈ S
  have init : univ.erase b ∈ G :=
    mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨hab,mem_univ _⟩,notMem_erase _ _,
      fun _ _ ne => mem_erase.mpr ⟨ne,mem_univ _⟩⟩
  obtain ⟨S,hs,least⟩ := exists_min_image G card ⟨_,init⟩
  obtain ⟨ha,hb,step⟩ := (mem_filter.mp hs).2
  refine ⟨S,ha,hb,?_⟩
  by_cases hit : a ∈ S.image f
  · left
    have ok : S ∩ S.image f ∈ G := by
      refine mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨ha,hit⟩,
        fun h => hb (mem_inter.mp h).1,?_⟩
      intro x hx ne
      have h := (mem_inter.mp hx).1
      exact mem_inter.mpr ⟨step x h ne,mem_image_of_mem f h⟩
    have eq : S ∩ S.image f = S := eq_of_subset_of_card_le inter_subset_left (least _ ok)
    have sub : S ⊆ S.image f := fun x hx =>
      (mem_inter.mp (show x ∈ S ∩ S.image f by rwa [eq])).2
    have same : S = S.image f :=
      eq_of_subset_of_card_le sub (card_image_of_injective S f.injective).le
    intro x hx
    rw [same]
    exact mem_image_of_mem f hx
  · right
    intro x hx
    by_cases last : f x = b
    · rwa [last,Equiv.swap_apply_right]
    have first : f x ≠ a := fun h => hit (mem_image.mpr ⟨x,hx,h⟩)
    rw [Equiv.swap_apply_of_ne_of_ne first last]
    exact step x hx last

lemma splice_columns (P Q : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (closed : ∀ x ∈ S, Q.symm (P x) ∈ S) :
    ∃ R : Equiv.Perm (Fin n), ∀ x, R x = if x ∈ S then P x else Q x := by
  let r (x : Fin n) := if x ∈ S then P x else Q x
  have clash (x y : Fin n) (hx : x ∈ S) (hy : y ∉ S) (e : P x = Q y) : False := by
    have h := closed x hx
    rw [e,Q.symm_apply_apply] at h
    exact hy h
  have inj : Function.Injective r := by
    intro x y e
    unfold r at e
    by_cases hx : x ∈ S
    · rw [if_pos hx] at e
      by_cases hy : y ∈ S
      · rw [if_pos hy] at e
        exact P.injective e
      rw [if_neg hy] at e
      exact (clash x y hx hy e).elim
    rw [if_neg hx] at e
    by_cases hy : y ∈ S
    · rw [if_pos hy] at e
      exact (clash y x hy hx e.symm).elim
    rw [if_neg hy] at e
    exact Q.injective e
  exact ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp inj),fun _ => rfl⟩

noncomputable def fixed_value (w : Fin n → Fin n → ℝ) (a b : Fin n)
    (P : Equiv.Perm (Fin n)) : ℝ :=
  ∑ x ∈ (univ.erase a).erase b, w (P x) x

lemma fixed_swap (w : Fin n → Fin n → ℝ) (a b : Fin n) (P : Equiv.Perm (Fin n)) :
    fixed_value w a b ((Equiv.swap a b).trans P) = fixed_value w a b P := by
  unfold fixed_value
  apply sum_congr rfl
  intro x hx
  obtain ⟨xb,h⟩ := mem_erase.mp hx
  change w (P (Equiv.swap a b x)) x = w (P x) x
  rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp h).1 xb]

lemma exchange_columns (w : Fin n → Fin n → ℝ) (P Q : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (ha : a ∈ S) (hb : b ∉ S)
    (closed : ∀ x ∈ S, Q.symm (P x) ∈ S) :
    ∃ R T : Equiv.Perm (Fin n), R a = P a ∧ R b = Q b ∧ T a = Q a ∧ T b = P b ∧
      fixed_value w a b P + fixed_value w a b Q =
        fixed_value w a b R + fixed_value w a b T := by
  have sub : S.image (P.trans Q.symm) ⊆ S := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact closed x hx
  have same : S.image (P.trans Q.symm) = S :=
    eq_of_subset_of_card_le sub (card_image_of_injective S (P.trans Q.symm).injective).ge
  have back : ∀ x ∈ S, P.symm (Q x) ∈ S := by
    intro x hx
    have h : x ∈ S.image (P.trans Q.symm) := by rwa [same]
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    change Q.symm (P y) = x at e
    rwa [← e,Q.apply_symm_apply,P.symm_apply_apply]
  obtain ⟨R,r⟩ := splice_columns P Q S closed
  obtain ⟨T,t⟩ := splice_columns Q P S back
  refine ⟨R,T,(r a).trans (if_pos ha),(r b).trans (if_neg hb),
    (t a).trans (if_pos ha),(t b).trans (if_neg hb),?_⟩
  unfold fixed_value
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [r,t]
  by_cases h : x ∈ S
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h,add_comm]


end TwoSlot

open TwoSlot Finset

theorem two_slot_welfare_four_point {n : ℕ} {a b : Fin n} (w : Fin n → Fin n → ℝ) (hab : a ≠ b) :
    ∃ d : Fin n → Fin n → ℝ, (∀ i j, d i j = d j i) ∧
      (∀ i j, i ≠ j →
        (∃ π : Equiv.Perm (Fin n), π a = i ∧ π b = j ∧
          d i j = ∑ k ∈ (univ.erase a).erase b, w (π k) k) ∧
        (∀ π : Equiv.Perm (Fin n), π a = i → π b = j →
          (∑ k ∈ (univ.erase a).erase b, w (π k) k) ≤ d i j)) ∧
      (∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
        d i k + d j l ≤ max (d i j + d k l) (d i l + d j k)) := by
  classical
  have optimum (i j : Fin n) : ∃ u : ℝ, i ≠ j →
      (∃ P : Equiv.Perm (Fin n), P a = i ∧ P b = j ∧ u = fixed_value w a b P) ∧
      (∀ P : Equiv.Perm (Fin n), P a = i → P b = j → fixed_value w a b P ≤ u) := by
    by_cases hij : i = j
    · exact ⟨0,fun h => (h hij).elim⟩
    let f := Equiv.swap a i
    have fa : f a = i := Equiv.swap_apply_left _ _
    have fb : i ≠ f b := fun h => hab (f.injective (fa.trans h))
    let p := f.trans (Equiv.swap (f b) j)
    have pa : p a = i := by
      change Equiv.swap (f b) j (f a) = i
      rw [fa,Equiv.swap_apply_of_ne_of_ne fb hij]
    have pb : p b = j := Equiv.swap_apply_left _ _
    let M := univ.filter fun P : Equiv.Perm (Fin n) => P a = i ∧ P b = j
    obtain ⟨P,hP,top⟩ := exists_max_image M (fixed_value w a b)
      ⟨p,mem_filter.mpr ⟨mem_univ _,pa,pb⟩⟩
    obtain ⟨ha,hb⟩ := (mem_filter.mp hP).2
    exact ⟨fixed_value w a b P,fun _ => ⟨⟨P,ha,hb,rfl⟩,fun Q qa qb =>
      top Q (mem_filter.mpr ⟨mem_univ _,qa,qb⟩)⟩⟩
  choose d opt using optimum
  have flip (i j : Fin n) : d i j ≤ d j i := by
    by_cases h : i = j
    · subst j; exact le_rfl
    obtain ⟨P,pa,pb,e⟩ := (opt i j h).1
    rw [e,← fixed_swap w a b P]
    exact (opt j i (Ne.symm h)).2 ((Equiv.swap a b).trans P) (by simpa using pb) (by simpa using pa)
  have sym (i j : Fin n) : d i j = d j i := le_antisymm (flip i j) (flip j i)
  refine ⟨d,sym,opt,?_⟩
  intro i j k l ij ik il jk jl kl
  obtain ⟨P,pa,pb,ep⟩ := (opt i k ik).1
  obtain ⟨Q,qa,qb,eq⟩ := (opt j l jl).1
  obtain ⟨S,ha,hb,h|h⟩ := separate_columns hab (P.trans Q.symm)
  · obtain ⟨R,T,ra,rb,ta,tb,sum⟩ := exchange_columns w P Q S ha hb h
    rw [ep,eq,sum]
    exact (add_le_add ((opt i l il).2 R (ra.trans pa) (rb.trans qb))
      ((opt j k jk).2 T (ta.trans qa) (tb.trans pb))).trans (le_max_right _ _)
  · let Q' := (Equiv.swap a b).trans Q
    have closed : ∀ x ∈ S, Q'.symm (P x) ∈ S := by
      intro x hx
      change (Equiv.swap a b).symm (Q.symm (P x)) ∈ S
      rw [Equiv.symm_swap]
      exact h x hx
    have qa' : Q' a = l := by simpa [Q'] using qb
    have qb' : Q' b = j := by simpa [Q'] using qa
    obtain ⟨R,T,ra,rb,ta,tb,sum⟩ := exchange_columns w P Q' S ha hb closed
    have old : fixed_value w a b Q' = fixed_value w a b Q := fixed_swap w a b Q
    rw [old] at sum
    rw [ep,eq,sum,sym k l]
    exact (add_le_add ((opt i j ij).2 R (ra.trans pa) (rb.trans qb'))
      ((opt l k kl.symm).2 T (ta.trans qa') (tb.trans pb))).trans (le_max_left _ _)
