import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseDistinctMagnitudes

/-!
# prefix_two_sparse_shifted_pair

Topic: combinatorics   Node: 74544a6727e9

Provenance: helper lemma. OP-4561, IN-2963. Compare https://arxiv.org/pdf/2612.08645 conjecture 2 and §6. Integral lemma for the dyadic signing route. Reuses prefix_two_sparse_distinct_magnitudes after omitting the first unit visit to each row. Experiment 83191 checks the local transition rule.

In any finite sequence of integer vectors in dimension d, assume that every entry has absolute value at most two, each vector has at most two nonzero entries, and whenever one entry has absolute value two all its other entries are zero. There is a choice of one sign in {1,−1} for each vector such that in every coordinate and for every natural m the absolute signed sum over the vectors with zero-based index less than m is at most two.
-/

open Finset

set_option maxHeartbeats 2000000

private def psGood (seen : Prop) (r b x : ℤ) : Prop :=
  (¬seen ∧ b = 0 ∧ (|x| = 2 ∨ x = 0)) ∨
  (seen ∧ ((b = 0 ∧ |x| = 1) ∨
    (b ≠ 0 ∧ (|x| = 2 ∨ x = 0) ∧ (b = -1 → |x| = r))))

private theorem psShiftStep (seen : Prop) (r q b u x v : ℤ)
    (h : psGood seen r b x) (hv : |v| ≤ 2) (hb : |b| ≤ 1)
    (hu : (seen ∧ |v| = 1 → |u| = 1) ∧ (¬ (seen ∧ |v| = 1) → u = 0))
    (h' : |b+u| ≤ 1) (hq : q = 0 ∨ q = 2)
    (hr : r = if |v| = 1 then 0 else if |v| = 2 then 2-q else q) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ a : ℤ, (a = 1 ∨ a = -1) → (u < 0 → a = s) →
        ∃ z : ℤ, (z = x ∨ (¬seen ∧ z = -x)) ∧
          ∃ d : ℤ, |d| = |v| ∧ (|v| = 1 → d = a*v) ∧
          psGood (seen ∨ |v| = 1) q (b+u) (z+d) := by
  by_cases hone : |v| = 1
  · simp only [hone,if_true] at hr
    by_cases hs : seen
    · have hu' := hu.1 ⟨hs,hone⟩
      simp only [psGood,hs,not_true_eq_false,false_and,false_or,true_and] at h
      have good : (psGood True q (b+u) (x+v) ∨ psGood True q (b+u) (x-v)) ∧
          (0 ≤ u → psGood True q (b+u) (x+v) ∧ psGood True q (b+u) (x-v)) := by
        simp only [psGood,not_true_eq_false,false_and,false_or,true_and]
        rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hu' with hu1|hu1 <;>
          rcases (abs_eq (by decide : (0:ℤ) ≤ 1)).mp hone with hv1|hv1 <;>
          rcases hq with hq|hq <;> (simp only [abs_eq_max_neg] at *; omega)
      have choose : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ psGood True q (b+u) (x+s*v) := by
        rcases good.1 with g|g
        · exact ⟨1,Or.inl rfl,by simpa using g⟩
        exact ⟨-1,Or.inr rfl,by simpa [sub_eq_add_neg] using g⟩
      obtain ⟨s,hs',gs⟩ := choose
      refine ⟨s,hs',?_⟩
      intro a ha ctrl
      refine ⟨x,Or.inl rfl,a*v,?_,fun _ => rfl,?_⟩
      · rcases ha with rfl|rfl <;> simp
      simp only [hs,true_or]
      by_cases neg : u < 0
      · rw [ctrl neg]
        exact gs
      rcases ha with rfl|rfl
      · simpa using (good.2 (le_of_not_gt neg)).1
      simpa [sub_eq_add_neg] using (good.2 (le_of_not_gt neg)).2
    have hu' := hu.2 (by tauto)
    simp only [psGood,hs,not_false_eq_true,true_and,false_and,or_false] at h
    refine ⟨1,Or.inl rfl,?_⟩
    intro a ha _
    have he : |a*v| = 1 := by rcases ha with rfl|rfl <;> simpa using hone
    have he' : |x+a*v| = 1 ∨ |-x+a*v| = 1 := by (simp only [abs_eq_max_neg] at *; omega)
    obtain ⟨z,hz,hh⟩ : ∃ z : ℤ, (z = x ∨ (¬seen ∧ z = -x)) ∧ |z+a*v| = 1 := by
      rcases he' with he'|he'
      · exact ⟨x,Or.inl rfl,he'⟩
      exact ⟨-x,Or.inr ⟨hs,rfl⟩,he'⟩
    exact ⟨z,hz,a*v,he.trans hone.symm,fun _ => rfl,
      Or.inr ⟨Or.inr hone,Or.inl ⟨by omega,hh⟩⟩⟩
  have hu' := hu.2 (by tauto)
  refine ⟨1,Or.inl rfl,?_⟩
  intro a ha _
  refine ⟨x,Or.inl rfl,?_⟩
  by_cases htwo : |v| = 2
  · simp only [if_neg hone,if_pos htwo] at hr
    have hh : psGood seen q (b+u) (x+2) ∨ psGood seen q (b+u) (x+ -2) := by
      unfold psGood at *
      by_cases hs : seen
      · simp only [hs,not_true_eq_false,false_and,false_or,true_and] at *
        (simp only [abs_eq_max_neg] at *; omega)
      simp only [hs,not_false_eq_true,true_and,false_and,or_false] at *
      (simp only [abs_eq_max_neg] at *; omega)
    rw [or_iff_left hone]
    rcases hh with hh|hh
    · exact ⟨2,by (simp only [abs_eq_max_neg] at *; omega),fun a => (hone a).elim,hh⟩
    exact ⟨-2,by (simp only [abs_eq_max_neg] at *; omega),fun a => (hone a).elim,hh⟩
  have hv0 : v = 0 := by (simp only [abs_eq_max_neg] at *; omega)
  simp only [if_neg hone,if_neg htwo] at hr
  exact ⟨0,by (simp only [abs_eq_max_neg] at *; omega),fun a => (hone a).elim,by simpa [hu',hone,← hr] using h⟩

private def psSeen {d n : ℕ} (v : Fin n → Fin d → ℤ) (m : ℕ) (i : Fin d) :=
  ∃ t : Fin n, t.val < m ∧ |v t i| = 1

private theorem psFuture {d n : ℕ} (v : Fin n → Fin d → ℤ) :
    ∃ r : ℕ → Fin d → ℤ, (∀ t i, r t i = 0 ∨ r t i = 2) ∧
      ∀ (t : Fin n) i, r t.val i = if |v t i| = 1 then 0 else
        if |v t i| = 2 then 2 - r (t.val+1) i else r (t.val+1) i := by
  classical
  have aux (k : ℕ) : ∃ r : ℕ → Fin d → ℤ, (∀ t i, r t i = 0 ∨ r t i = 2) ∧
      ∀ (t : Fin n), n ≤ t.val + k → ∀ i, r t.val i = if |v t i| = 1 then 0 else
        if |v t i| = 2 then 2 - r (t.val+1) i else r (t.val+1) i := by
    induction k with
    | zero => exact ⟨fun _ _ => 0,fun _ _ => Or.inl rfl,fun t ht => by omega⟩
    | succ k ih =>
      obtain ⟨r,hr,h⟩ := ih
      by_cases hk : k < n
      · let j : Fin n := ⟨n-(k+1),by omega⟩
        let g := fun i => if |v j i| = 1 then (0:ℤ) else
          if |v j i| = 2 then 2-r (j.val+1) i else r (j.val+1) i
        refine ⟨Function.update r j.val g,?_,?_⟩
        · intro t i
          by_cases eq : t = j.val
          · rw [eq,Function.update_self]
            have := hr (j.val+1) i
            unfold g
            split_ifs <;> omega
          rw [Function.update_of_ne eq]
          exact hr t i
        intro t ht i
        have hj : j.val = n-(k+1) := rfl
        rw [Function.update_of_ne (show t.val+1 ≠ j.val by omega)]
        by_cases eq : t.val = j.val
        · have := Fin.ext eq
          subst t
          rw [Function.update_self]
        rw [Function.update_of_ne eq,h t (by omega)]
      exact ⟨r,hr,fun t _ => h t (by omega)⟩
  obtain ⟨r,hr,h⟩ := aux n
  exact ⟨r,hr,fun t => h t (by omega)⟩

private theorem psMask {d n : ℕ} (v : Fin n → Fin d → ℤ)
    (hs : ∀ t, (univ.filter (fun i => v t i ≠ 0)).card ≤ 2) :
    ∃ b : ℕ → Fin d → ℤ, (∀ i, b 0 i = 0) ∧ (∀ m i, |b m i| ≤ 1) ∧
      (∀ (t : Fin n) i, (psSeen v t.val i ∧ |v t i| = 1 → |b (t.val+1) i - b t.val i| = 1) ∧
        (¬(psSeen v t.val i ∧ |v t i| = 1) → b (t.val+1) i - b t.val i = 0)) ∧
      ∀ (t : Fin n) i j, b (t.val+1) i < b t.val i → b (t.val+1) j < b t.val j → i = j := by
  classical
  let u (t : Fin n) (i : Fin d) : ℝ := if psSeen v t.val i ∧ |v t i| = 1 then 1 else 0
  have sub (t) : (univ.filter (fun i => u t i ≠ 0)).card ≤ 2 := by
    apply le_trans _ (hs t)
    apply card_le_card
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 (by simp [u,h])⟩
  obtain ⟨a,ha,na,pa⟩ := prefix_two_sparse_distinct_magnitudes u sub
  let V := fun (m : ℕ) i => ∑ t : Fin n, if t.val < m then a t i else 0
  have hd (t : Fin n) (i) : V (t.val+1) i = V t.val i + a t i := by
    have ee : univ.filter (fun s : Fin n => s.val < t.val+1) =
        insert t (univ.filter (fun s : Fin n => s.val < t.val)) := by
      ext s
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
      omega
    unfold V
    rw [← sum_filter,← sum_filter,ee,sum_insert (by simp),add_comm]
  have pv (m i) : |V m i| ≤ 1 := by
    apply (pa m i).trans
    have sub' : (univ.image (fun t => |u t i|)) ⊆ ({0,1} : Finset ℝ) := by
      intro a ha'
      obtain ⟨t,_,rfl⟩ := mem_image.mp ha'
      unfold u
      split <;> simp
    apply le_trans (sum_le_sum_of_subset_of_nonneg (f := id) sub' ?_)
    · norm_num
    intro a ha' _
    simp at ha'
    rcases ha' with rfl|rfl <;> norm_num
  let b := fun m i => ⌊V m i⌋
  have db (t : Fin n) i : ((b (t.val+1) i - b t.val i : ℤ) : ℝ) = a t i := by
    have z : ∃ j : ℤ, a t i = j := by
      have h := ha t i
      unfold u at h
      split at h
      · rw [abs_one] at h
        rcases abs_eq (by norm_num : (0:ℝ) ≤ 1) |>.mp h with l|l
        · exact ⟨1,by simpa using l⟩
        exact ⟨-1,by simpa using l⟩
      rw [abs_zero,abs_eq_zero] at h
      exact ⟨0,by simpa using h⟩
    obtain ⟨j,hj⟩ := z
    unfold b
    rw [hd,hj,Int.floor_add_intCast,add_sub_cancel_left]
  refine ⟨b,by simp [b,V],?_,?_,?_⟩
  · intro m i
    obtain ⟨lo,hi⟩ := abs_le.mp (pv m i)
    rw [abs_le]
    constructor
    · exact Int.le_floor.mpr (by simpa using lo)
    apply Int.floor_le_floor at hi
    simpa using hi
  · intro t i
    have h := ha t i
    rw [← db] at h
    constructor
    · intro hx
      simp only [u,if_pos hx,abs_one] at h
      exact_mod_cast h
    intro hx
    simp only [u,if_neg hx,abs_zero,abs_eq_zero] at h
    exact_mod_cast h
  intro t i j hi hj
  apply na t i j
  · rw [← db]
    exact_mod_cast sub_neg.mpr hi
  rw [← db]
  exact_mod_cast sub_neg.mpr hj

private def psCan {n d : ℕ} (v : Fin n → Fin d → ℤ) (m : ℕ) (i : Fin d)
    (s : Fin n → ℤ) (x : ℤ) : Prop :=
  ∃ z : ℕ → ℤ, z 0 = 0 ∧ z m = x ∧ (∀ j ≤ m, |z j| ≤ 2) ∧
    ∀ t : Fin n, t.val < m → |z (t.val+1) - z t.val| = |v t i| ∧
      (|v t i| = 1 → z (t.val+1) - z t.val = s t * v t i)

private theorem psExtend {n d : ℕ} (v : Fin n → Fin d → ℤ) (t : Fin n) (i : Fin d)
    (s : Fin n → ℤ) (a x y u : ℤ) (init : psCan v t.val i s x)
    (hy : y = x ∨ (¬psSeen v t.val i ∧ y = -x))
    (hu : |u| = |v t i|) (h : |v t i| = 1 → u = a*v t i) (bound : |y+u| ≤ 2) :
    psCan v (t.val+1) i (Function.update s t a) (y+u) := by
  have old : psCan v t.val i s y := by
    rcases hy with rfl|⟨hn,rfl⟩
    · exact init
    obtain ⟨z,h0,ht,hz,hv⟩ := init
    refine ⟨fun j => -z j,by simp [h0],by simp [ht],fun j hj => by simpa using hz j hj,?_⟩
    intro p hp
    refine ⟨?_,fun e => (hn ⟨p,hp,e⟩).elim⟩
    simp only [neg_sub_neg,abs_sub_comm (z p.val)]
    exact (hv p hp).1
  obtain ⟨z,h0,ht,hz,hv⟩ := old
  refine ⟨Function.update z (t.val+1) (y+u),by simp [h0],by simp,?_,?_⟩
  · intro j hj
    by_cases he : j = t.val+1
    · simpa [he] using bound
    rw [Function.update_of_ne he]
    exact hz j (by omega)
  intro p hp
  by_cases he : p = t
  · subst p
    simp only [Function.update_self,Function.update_of_ne (show t.val ≠ t.val+1 by omega),
      ht,add_sub_cancel_left]
    exact ⟨hu,h⟩
  have ne : p.val ≠ t.val := fun e => he (Fin.ext e)
  rw [Function.update_of_ne (show p.val+1 ≠ t.val+1 by omega),
    Function.update_of_ne (show p.val ≠ t.val+1 by omega), Function.update_of_ne he]
  exact hv p (by omega)

theorem prefix_two_sparse_shifted_pair {n d : ℕ} (v : Fin n → Fin d → ℤ)
    (hv : ∀ t i, |v t i| ≤ 2)
    (hs : ∀ t, (Finset.univ.filter (fun i => v t i ≠ 0)).card ≤ 2)
    (hd : ∀ t i j, |v t i| = 2 → v t j ≠ 0 → i = j) :
    ∃ s : Fin n → ℤ, (∀ t, s t = 1 ∨ s t = -1) ∧
      ∀ i : Fin d, ∀ m : ℕ, |∑ t : Fin n, if t.val < m then s t * v t i else 0| ≤ 2 := by
  classical
  obtain ⟨r,hr,he⟩ := psFuture v
  obtain ⟨b,h0,hb,hu,hn⟩ := psMask v hs
  have runs (m : ℕ) (hm : m ≤ n) :
      ∃ s : Fin n → ℤ, (∀ t, s t = 1 ∨ s t = -1) ∧
        ∀ i, ∃ x, psCan v m i s x ∧ psGood (psSeen v m i) (r m i) (b m i) x := by
    induction m with
    | zero =>
      refine ⟨fun _ => 1,fun _ => Or.inl rfl,fun i => ⟨0,?_,?_⟩⟩
      · exact ⟨fun _ => 0,rfl,rfl,by simp,by simp⟩
      exact Or.inl ⟨by simp [psSeen],h0 i,Or.inr rfl⟩
    | succ m ih =>
      obtain ⟨s,hsg,hx⟩ := ih (by omega)
      choose x cx gx using hx
      let t : Fin n := ⟨m,hm⟩
      have adv (i) := psShiftStep _ _ _ _ (b (m+1) i - b m i) _ (v t i)
        (gx i) (hv t i) (hb m i) (hu t i)
        (by rw [add_comm,sub_add_cancel]; exact hb (m+1) i) (hr (m+1) i) (he t i)
      choose a ha step using adv
      obtain ⟨c,hc,huse⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧
          ∀ i, b (m+1) i - b m i < 0 → c = a i := by
        by_cases hh : ∃ j, b (m+1) j < b m j
        · obtain ⟨j,hj⟩ := hh
          exact ⟨a j,ha j,fun i hi => congrArg a (hn t j i hj (sub_neg.mp hi))⟩
        exact ⟨1,Or.inl rfl,fun i hi => (hh ⟨i,sub_neg.mp hi⟩).elim⟩
      refine ⟨Function.update s t c,?_,?_⟩
      · intro j
        by_cases h : j = t
        · simpa [h] using hc
        simpa [h] using hsg j
      intro i
      obtain ⟨y,hy,z,hz,eq,g⟩ := step i c hc (huse i)
      have next : psSeen v (m+1) i ↔ psSeen v m i ∨ |v t i| = 1 := by
        constructor
        · rintro ⟨p,hp,h⟩
          by_cases e : p.val = m
          · exact Or.inr (by rwa [show t = p from Fin.ext e.symm])
          exact Or.inl ⟨p,by omega,h⟩
        rintro (⟨p,hp,h⟩|h)
        · exact ⟨p,by omega,h⟩
        exact ⟨t,Nat.lt_succ_self _,h⟩
      rw [← next,add_comm (b m i),sub_add_cancel] at g
      refine ⟨y+z,psExtend v t i s c _ _ _ (cx i) hy hz eq ?_,g⟩
      unfold psGood at g
      rcases g with ⟨_,_,g⟩|⟨_,⟨_,g⟩|⟨_,g,_⟩⟩ <;> (simp only [abs_eq_max_neg] at *; omega)
  obtain ⟨s,hsig,hx⟩ := runs n le_rfl
  choose x hx using hx
  choose z hz hend hbound hstep using fun i => (hx i).1
  let a (t : Fin n) i := z i (t.val+1) - z i t.val
  have signs (t : Fin n) : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ i, a t i = c * v t i := by
    have hh (i) : |a t i| = |v t i| := (hstep i t t.isLt).1
    by_cases big : ∃ i, |v t i| = 2
    · obtain ⟨i,hi⟩ := big
      obtain ⟨c,hc,ce⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ a t i = c * v t i := by
        have h := hh i
        by_cases eq : a t i = v t i
        · exact ⟨1,Or.inl rfl,by simpa using eq⟩
        exact ⟨-1,Or.inr rfl,by rw [neg_one_mul]; (simp only [abs_eq_max_neg] at *; omega)⟩
      refine ⟨c,hc,?_⟩
      intro j
      by_cases h : v t j = 0
      · have := hh j
        rw [h,mul_zero]
        (simp only [abs_eq_max_neg] at *; omega)
      rwa [← hd t i j hi h]
    refine ⟨s t,hsig t,?_⟩
    intro i
    by_cases h : v t i = 0
    · have := hh i
      rw [h,mul_zero]
      (simp only [abs_eq_max_neg] at *; omega)
    exact (hstep i t t.isLt).2 (by
      have := hv t i
      have hne : |v t i| ≠ 2 := fun e => big ⟨i,e⟩
      (simp only [abs_eq_max_neg] at *; omega))
  choose c hc ce using signs
  refine ⟨c,hc,?_⟩
  intro i m
  have eq (k : ℕ) (hk : k ≤ n) :
      (∑ t : Fin n, if t.val < k then c t * v t i else 0) = z i k := by
    induction k with
    | zero => simp [hz]
    | succ k ih =>
      let j : Fin n := ⟨k,hk⟩
      have cut : univ.filter (fun t : Fin n => t.val < k+1) =
          insert j (univ.filter (fun t : Fin n => t.val < k)) := by
        ext t
        simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,j]
        omega
      rw [← sum_filter,cut,sum_insert (by simp [j]),sum_filter,ih (by omega),← ce j i]
      exact sub_add_cancel _ _
  have heq (t : Fin n) : t.val < m ↔ t.val < min m n := by omega
  simp_rw [heq]
  rw [eq _ (min_le_right _ _)]
  exact hbound i _ (min_le_right _ _)
