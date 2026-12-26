import AFTD.Prelude

/-!
# prefix_two_sparse_distinct_magnitudes

Topic: combinatorics   Node: 74052629cbd6

Provenance: original. Related work: OP-4561, IN-2865. The prefix problem in section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf and arXiv:2202.02217 section 4. The equal-value pairing from the unit case is applied separately to each magnitude at each coordinate, then combined with the controlled signing reduction.

For n real vectors in dimension d with at most two nonzero entries in each vector, there are n real vectors b of the same dimension with the same entrywise absolute values and at most one strictly negative entry in each vector, such that for every natural k and each coordinate, the absolute value of the sum in that coordinate over times less than k is at most the sum of the distinct magnitudes occurring in that coordinate of the original sequence.
-/

open Finset Equiv Equiv.Perm

private theorem pb26_even {α : Type} [Fintype α] (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g)
    (hfx : ∀ x, f x ≠ x) (hgx : ∀ x, g x ≠ x) :
    ∃ s : α → ℝ, (∀ x, s x = 1 ∨ s x = -1) ∧
      (∀ x, s (f x) = -s x) ∧ (∀ x, s (g x) = -s x) := by
  classical
  let F := Function.Involutive.toPerm f hf
  let G := Function.Involutive.toPerm g hg
  let H := F * G
  have move (x : α) : H x = f (g x) := rfl
  have other (n : ℕ) (x : α) : (H ^ n) x ≠ f x := by
    induction n using Nat.strong_induction_on generalizing x with
    | h n ih =>
      match n with
      | 0 => exact (hfx x).symm
      | 1 =>
        rw [pow_one,move]
        exact fun e => hgx x (hf.injective e)
      | n+2 =>
        rw [pow_succ',pow_succ]
        change f (g ((H ^ n) (H x))) ≠ f x
        intro e
        apply ih n (by omega) (H x)
        have h : g ((H ^ n) (H x)) = x := hf.injective e
        exact (hg.injective (h.trans (hg x).symm)).trans (hf (g x)).symm
  have dis (x : α) : ¬ H.SameCycle x (f x) := by
    intro a
    obtain ⟨n,hn⟩ := a.exists_nat_pow_eq
    exact other n x hn
  have cj : F * H * F⁻¹ = H⁻¹ := by
    ext x
    change f (f (g (f x))) = g (f x)
    rw [hf]
  have inv {x y : α} (h : H.SameCycle x y) : H.SameCycle (f x) (f y) := by
    have he := h.conj (g := F)
    rw [cj,sameCycle_inv] at he
    exact he
  let orb (x : α) := univ.filter (H.SameCycle x)
  have hn (x : α) : (orb x).Nonempty :=
    ⟨x,mem_filter.mpr ⟨mem_univ _, SameCycle.rfl⟩⟩
  let a := Fintype.equivFin α
  let r (x : α) := a (hn x).choose
  have eq {x y : α} (h : H.SameCycle x y) : r x = r y := by
    have e : orb x = orb y := by
      ext z
      simp only [orb,mem_filter]
      exact and_congr_right fun _ => ⟨h.symm.trans, h.trans⟩
    unfold r
    congr 1
    exact (show ∀ (s t : Finset α) (u : s.Nonempty) (v : t.Nonempty), s = t → u.choose = v.choose from by intro s t u v e; subst t; rfl) _ _ _ _ e
  have ne (x : α) : r x ≠ r (f x) := by
    intro e
    have e' := a.injective e
    have hx := (mem_filter.mp (hn x).choose_spec).2
    have hy := (mem_filter.mp (hn (f x)).choose_spec).2
    rw [e'] at hx
    exact dis x (hx.trans hy.symm)
  let s := fun x => if r x < r (f x) then (1:ℝ) else -1
  have flip (x : α) : s (f x) = -s x := by
    dsimp [s]
    rw [hf]
    rcases lt_or_gt_of_ne (ne x) with l|l <;> simp [l,not_lt.mpr l.le]
  refine ⟨s, fun x => by unfold s; split <;> simp, flip, ?_⟩
  intro x
  have e : H.SameCycle (g x) (f x) := by
    rw [← sameCycle_apply_left,move,hg]
  rw [← flip]
  unfold s
  rw [eq e,eq (inv e)]

private theorem pb26_two {α : Type} [Fintype α] (f g : α → α)
    (hf : Function.Involutive f) (hg : Function.Involutive g) :
    ∃ s : α → ℝ, (∀ x, s x = 1 ∨ s x = -1) ∧
      (∀ x, f x ≠ x → s (f x) = -s x) ∧ (∀ x, g x ≠ x → s (g x) = -s x) := by
  classical
  let ext (p : α → α) (x : α × Bool) :=
    if p x.1 = x.1 then (x.1,!x.2) else (p x.1,x.2)
  have inv (p : α → α) (hp : Function.Involutive p) : Function.Involutive (ext p) := by
    rintro ⟨x,b⟩
    by_cases h : p x = x
    · simp [ext,h]
    · simp [ext,h,hp x,Ne.symm h]
  have ne (p : α → α) (x : α × Bool) : ext p x ≠ x := by
    obtain ⟨x,b⟩ := x
    by_cases h : p x = x
    · cases b <;> simp [ext,h]
    · simp [ext,h]
  obtain ⟨s,hs,a,b⟩ := pb26_even _ _ (inv f hf) (inv g hg) (ne f) (ne g)
  exact ⟨fun x => s (x,false), fun x => hs _, fun x h => by simpa [ext,h] using a (x,false),
    fun x h => by simpa [ext,h] using b (x,false)⟩

private theorem pb26_pair {α : Type} (u : α → ℕ) (S : Finset α) :
    ∃ f : α → α, Function.Involutive f ∧ (∀ x ∈ S, f x ∈ S) ∧
      ∀ s : α → ℝ, (∀ x, s x = 1 ∨ s x = -1) → (∀ x ∈ S, f x ≠ x → s (f x) = -s x) →
      ∀ k : ℕ, |∑ x ∈ S, if u x < k then s x else 0| ≤ 1 := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|h
    · subst S
      exact ⟨id,fun _ => rfl, by simp, by simp⟩
    obtain ⟨a,ha,ma⟩ := exists_min_image S u h
    rcases (S.erase a).eq_empty_or_nonempty with e|h'
    · have es : S = {a} := by rw [← insert_erase ha,e]; rfl
      refine ⟨id,fun _ => rfl, fun _ h => h, ?_⟩
      intro s hs _ k
      rw [es,sum_singleton]
      split
      · rcases hs a with l|l <;> simp [l]
      · simp
    obtain ⟨b,hb,mb⟩ := exists_min_image _ u h'
    have ba := (mem_erase.mp hb).1
    have ab := ma _ (mem_erase.mp hb).2
    let T := (S.erase a).erase b
    have sub : T ⊆ S.erase a := erase_subset _ _
    have inc := sub.trans (erase_subset a S)
    have off (x) (hx : x ∈ T) : x ≠ a ∧ x ≠ b := ⟨(mem_erase.mp (sub hx)).1,(mem_erase.mp hx).1⟩
    obtain ⟨g,hg,mt,bd⟩ := ih T (Finset.ssubset_of_subset_of_ssubset sub (erase_ssubset ha))
    let f x := if x = a then b else if x = b then a else if x ∈ T then g x else x
    have fa : f a = b := by simp [f]
    have fb : f b = a := by simp [f,ba]
    have fg (x) (h : x ∈ T) : f x = g x := by simp [f,h,(off x h).1,(off x h).2]
    refine ⟨f,?_,?_,?_⟩
    · intro x
      by_cases l : x = a
      · rw [l,fa,fb]
      by_cases r : x = b
      · rw [r,fb,fa]
      by_cases t : x ∈ T
      · rw [fg x t,fg _ (mt x t),hg]
      · simp [f,l,r,t]
    · intro x hx
      unfold f
      split_ifs with _ _ h
      · exact (mem_erase.mp hb).2
      · exact ha
      · exact inc (mt x h)
      · exact hx
    intro s hs h k
    have e : s b = -s a := by simpa [fa] using h a ha (by rw [fa]; exact ba)
    have rest := bd s hs (fun x hx => by rw [← fg x hx]; exact h x (inc hx)) k
    rw [← add_sum_erase S _ ha,← add_sum_erase (S.erase a) _ hb]
    by_cases l : u b < k
    · rw [if_pos (ab.trans_lt l),if_pos l,e,← add_assoc,add_neg_cancel,zero_add]
      exact rest
    · have z : (∑ x ∈ T, if u x < k then s x else 0) = 0 := by
        apply sum_eq_zero
        exact fun x hx => if_neg (not_lt.mpr ((not_lt.mp l).trans (mb x (sub hx))))
      rw [if_neg l,z,add_zero,add_zero]
      split
      · rcases hs a with m|m <;> simp [m]
      · simp

private theorem pb26_pick {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hs : ∀ t, (univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ s : Fin n → Fin d → ℝ, (∀ t i, s t i = 1 ∨ s t i = -1) ∧
      (∀ t i j, i ≠ j → v t i ≠ 0 → v t j ≠ 0 → s t j = -s t i) ∧
      ∀ i w (k : ℕ),
        |∑ t ∈ univ.filter (fun t : Fin n => |v t i| = w), if t.val < k then s t i else 0| ≤ 1 := by
  classical
  have row (t : Fin n) : ∃ p : Fin d → Fin d, Function.Involutive p ∧
      ∀ i j, i ≠ j → v t i ≠ 0 → v t j ≠ 0 → p i = j := by
    let S := univ.filter (fun i => v t i ≠ 0)
    have h (i) (hi : v t i ≠ 0) : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi⟩
    by_cases hh : S.card = 2
    · obtain ⟨a,b,ab,e⟩ := card_eq_two.mp hh
      refine ⟨swap a b,swap_apply_self a b,?_⟩
      intro i j ij x y
      have p := h i x
      have q := h j y
      simp only [e,mem_insert,mem_singleton] at p q
      rcases p with e1|e1 <;> rcases q with e2|e2 <;> subst i <;> subst j <;> simp_all only [ne_eq,not_true_eq_false,swap_apply_left,swap_apply_right]
    · have z : S.card ≤ 1 := by have r : S.card ≤ 2 := hs t; omega
      exact ⟨id,fun _ => rfl, fun i j ne x y => (ne (card_le_one.mp z _ (h i x) _ (h j y))).elim⟩
  choose p hp ep using row
  let A (i : Fin d) (w : ℝ) := univ.filter fun t : Fin n => |v t i| = w
  choose q hq mq aq using fun i w => pb26_pair Fin.val (A i w)
  let F (x : Fin n × Fin d) := (x.1,p x.1 x.2)
  let G (x : Fin n × Fin d) := (q x.2 |v x.1 x.2| x.1,x.2)
  have hf : Function.Involutive F := by
    rintro ⟨t,i⟩
    exact Prod.ext rfl (hp t i)
  have hg : Function.Involutive G := by
    rintro ⟨t,i⟩
    have h := mq i |v t i| t (mem_filter.mpr ⟨mem_univ _,rfl⟩)
    dsimp [G]
    rw [(mem_filter.mp h).2,hq i |v t i| t]
  obtain ⟨s,s1,sf,sg⟩ := pb26_two _ _ hf hg
  refine ⟨fun t i => s (t,i),fun t i => s1 _,?_,?_⟩
  · intro t i j ne a b
    have h : F (t,i) = (t,j) := by simp [F,ep t i j ne a b]
    simpa only [h] using sf (t,i) (by simpa [h] using ne.symm)
  · intro i w k
    refine aq i w (fun t => s (t,i)) (fun t => s1 _) ?_ k
    intro t ht he
    have h : G (t,i) = (q i w t,i) := by simp [G,(mem_filter.mp ht).2]
    simpa only [h] using sg (t,i) (by simpa [h] using he)

private theorem pb26_sum {n : ℕ} (u s : Fin n → ℝ) (k : ℕ)
    (h : ∀ w : ℝ,
      |∑ t ∈ univ.filter (fun t : Fin n => |u t| = w), if t.val < k then s t else 0| ≤ 1) :
    |∑ t : Fin n, if t.val < k then s t * |u t| else 0| ≤
        ∑ w ∈ univ.image (fun t => |u t|), w := by
  classical
  let A := fun t => |u t|
  let W := univ.image A
  have sub : ∀ t ∈ univ, A t ∈ W := fun t ht => mem_image_of_mem A ht
  rw [← sum_fiberwise_of_maps_to sub (fun t => if t.val < k then s t * |u t| else 0)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro w hw
  have pos : 0 ≤ w := by obtain ⟨t,_,rfl⟩ := mem_image.mp hw; exact abs_nonneg _
  have eq : (∑ t ∈ univ.filter (fun t => A t = w), if t.val < k then s t * |u t| else 0) =
      (∑ t ∈ univ.filter (fun t => A t = w), if t.val < k then s t else 0) * w := by
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro t ht
    have ht' : |u t| = w := (mem_filter.mp ht).2
    rw [ht']
    split <;> simp
  rw [eq,abs_mul,abs_of_nonneg pos]
  exact (mul_le_mul_of_nonneg_right (h w) pos).trans (one_mul w).le

theorem prefix_two_sparse_distinct_magnitudes {d n : ℕ} (v : Fin n → Fin d → ℝ)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ b : Fin n → Fin d → ℝ, (∀ t i, |b t i| = |v t i|) ∧
      (∀ t i j, b t i < 0 → b t j < 0 → i = j) ∧
      ∀ (k : ℕ) (i : Fin d), |∑ t : Fin n, if t.val < k then b t i else 0| ≤
        ∑ w ∈ Finset.univ.image (fun t => |v t i|), w := by
  classical
  obtain ⟨s,h,p,q⟩ := pb26_pick v hs
  refine ⟨fun t i => s t i * |v t i|,?_,?_,fun k i => pb26_sum (v · i) (s · i) k (fun w => q i w k)⟩
  · intro t i
    rcases h t i with a|a <;> simp [a]
  · intro t i j hi hj
    have neg (r) (a : s t r * |v t r| < 0) : v t r ≠ 0 ∧ s t r = -1 := by
      constructor
      · intro e
        simp [e] at a
      · rcases h t r with e|e
        · exact False.elim (not_lt_of_ge (mul_nonneg (by rw [e]; norm_num) (abs_nonneg _)) a)
        · exact e
    obtain ⟨x,y⟩ := neg i hi
    obtain ⟨w,z⟩ := neg j hj
    by_contra ne
    linarith [p t i j ne x w]
