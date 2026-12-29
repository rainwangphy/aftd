import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# alternating_tverberg_contact_triple

Topic: combinatorics   Node: 3906669664b0

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Joint obstruction for three representations on contact faces. See experiments 88846, 88849 and 88855.

Consider three nonnegative representations of the same lifted vector on an order-type homogeneous sequence in dimension d. Fix d−1 rows and three other rows in increasing order. For representation i=0,1,2, count the fixed rows and the i-th selected row below each positive entry outside these d rows. Suppose the counts have constant parity for each representation, alternating across the three. All representations then have identical weights supported on the fixed rows.
-/

set_option maxHeartbeats 3600000

private theorem alternating_tverberg_order_form {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (S : Finset (Fin m)) (hS : S.card = d) :
    ∃ G : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ k ∈ S, G (Matrix.vecCons 1 (p k)) = 0) ∧
      ∀ k ∉ S, 0 < (-1 : ℝ) ^ (S.filter (· < k)).card * G (Matrix.vecCons 1 (p k)) := by
  classical
  let v (k) := Matrix.vecCons (1 : ℝ) (p k)
  let M (f : Fin (d+1) → Fin m) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
    fun i j => v (f j) i
  obtain ⟨s,hs⟩ : ∃ s : ℝ, ∀ f : Fin (d+1) ↪o Fin m, 0 < s * (M f).det := by
    rcases hp with h|h
    · exact ⟨1,fun f => by rw [one_mul]; exact h f⟩
    · exact ⟨-1,fun f => by rw [neg_one_mul,neg_pos]; exact h f⟩
  let e := S.orderEmbOfFin hS
  let A (i : Fin (d+1)) : Matrix (Fin d) (Fin d) ℝ := fun a b => v (e b) (i.succAbove a)
  let c (i : Fin (d+1)) := s * (-1 : ℝ)^i.val * (A i).det
  let G : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun x => ∑ i, c i * x i
    map_add' := by intro x y; simp [mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring }
  have expansion (f : Fin (d+1) → Fin m) (j : Fin (d+1))
      (he : ∀ b, f (j.succAbove b) = e b) :
      s * (M f).det = (-1 : ℝ)^j.val * G (v (f j)) := by
    rw [Matrix.det_succ_column _ j]
    change _ = _ * ∑ i, c i * v (f j) i
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hA : (M f).submatrix i.succAbove j.succAbove = A i := by
      ext a b
      change v (f (j.succAbove b)) (i.succAbove a) = v (e b) _
      rw [he]
    rw [hA,pow_add]
    change s * (_ * v (f j) i * _) = _
    unfold c
    ring
  refine ⟨G,?_,?_⟩
  · intro k hk
    obtain ⟨i,hi⟩ : ∃ i, e i = k := by
      change k ∈ Set.range (S.orderEmbOfFin hS)
      rw [Finset.range_orderEmbOfFin]; exact hk
    let f : Fin (d+1) → Fin m := Fin.cons k (fun l => e l)
    have hv : ∀ b, f ((0 : Fin (d+1)).succAbove b) = e b := by
      intro b; simp [f]
    have hf : (M f).det = 0 := by
      apply Matrix.det_zero_of_column_eq (Fin.succ_ne_zero i)
      intro a
      change v (f i.succ) a = v (f 0) a
      simp [f,hi]
    have h := expansion f 0 hv
    rw [hf,mul_zero,Fin.val_zero,pow_zero,one_mul] at h
    exact h.symm
  · intro k hk
    have ht : (insert k S).card = d+1 := by rw [Finset.card_insert_of_notMem hk,hS]
    let f := (insert k S).orderEmbOfFin ht
    obtain ⟨j,hj⟩ : ∃ j, f j = k := by
      change k ∈ Set.range ((insert k S).orderEmbOfFin ht)
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_insert_self _ _
    have hef : (fun b => f (j.succAbove b)) = e := by
      refine Finset.orderEmbOfFin_unique hS (fun b => ?_) (f.strictMono.comp (Fin.strictMono_succAbove j))
      have hb := (insert k S).orderEmbOfFin_mem ht (j.succAbove b)
      exact (Finset.mem_insert.mp hb).resolve_left fun h =>
        j.succAbove_ne b (f.injective (h.trans hj.symm))
    have hJ : (S.filter (· < k)).card = j.val := by
      have hmap : (Finset.Iio j).map f.toEmbedding = S.filter (· < k) := by
        ext l
        simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_filter]
        constructor
        · rintro ⟨a,ha,rfl⟩
          have hlt := (f.strictMono ha).trans_eq hj
          exact ⟨(Finset.mem_insert.mp ((insert k S).orderEmbOfFin_mem ht a)).resolve_left
            hlt.ne,hlt⟩
        · rintro ⟨hl,hlt⟩
          obtain ⟨a,ha⟩ : ∃ a, f a = l := by
            change l ∈ Set.range ((insert k S).orderEmbOfFin ht)
            rw [Finset.range_orderEmbOfFin]
            exact Finset.mem_insert_of_mem hl
          exact ⟨a,f.lt_iff_lt.mp (by rw [ha,hj]; exact hlt),ha⟩
      rw [← hmap,Finset.card_map,Fin.card_Iio]
    have h := hs f
    rw [expansion f j (fun b => congrFun hef b),hj] at h
    rw [hJ]
    exact h

/-- Consider three nonnegative representations of the same lifted vector on an order-type homogeneous sequence in dimension d. Fix d−1 rows and three other rows in increasing order. For representation i=0,1,2, count the fixed rows and the i-th selected row below each positive entry outside these d rows. Suppose the counts have constant parity for each representation, alternating across the three. All representations then have identical weights supported on the fixed rows. -/
theorem alternating_tverberg_contact_triple {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (H : Finset (Fin m)) (hH : H.card+1 = d)
    (u : Fin 3 → Fin m) (hu : StrictMono u) (hoff : ∀ i, u i ∉ H)
    (w : Fin 3 → Fin m → ℝ) (hw : ∀ i k, 0 ≤ w i k)
    (y : Fin (d+1) → ℝ)
    (hy : ∀ i, ∑ k, w i k • Matrix.vecCons (1 : ℝ) (p k) = y)
    (b : ℕ) (hsign : ∀ i k, w i k ≠ 0 → k ∉ insert (u i) H →
      ((insert (u i) H).filter (· < k)).card % 2 = (b+i.val)%2) :
    ∀ i k, w i k ≠ 0 → k ∈ H ∧ ∀ j, w j k = w i k := by
  classical
  let v (k) := Matrix.vecCons (1 : ℝ) (p k)
  let S (i) := insert (u i) H
  have sc (i) : (S i).card = d := by unfold S; rw [Finset.card_insert_of_notMem (hoff i),hH]
  choose G gz gs using fun i => alternating_tverberg_order_form p hp (S i) (sc i)
  let F (i : Fin 3) := ((-1 : ℝ) ^ (b+i.val)) • G i
  have zero (i k) (hk : k ∈ S i) : F i (v k) = 0 := by
    simp only [F,LinearMap.smul_apply,smul_eq_mul,v,gz i k hk,mul_zero]
  have sign (i k) (hk : w i k ≠ 0) (ho : k ∉ S i) : 0 < F i (v k) := by
    have h := gs i k ho
    have he : (-1 : ℝ)^(b+i.val) = (-1 : ℝ)^((S i).filter (· < k)).card := by
      have hh := hsign i k hk ho
      change ((S i).filter (· < k)).card%2 = (b+i.val)%2 at hh
      rcases Nat.even_or_odd (b+i.val) with e|o
      · rw [e.neg_one_pow,(Nat.even_iff.mpr (hh.trans (Nat.even_iff.mp e))).neg_one_pow]
      · rw [o.neg_one_pow,(Nat.odd_iff.mpr (hh.trans (Nat.odd_iff.mp o))).neg_one_pow]
    change 0 < (-1 : ℝ)^(b+i.val)*G i (v k)
    rw [he]
    exact h
  have opp (i l j : Fin 3) (hi : i ≠ j) (hl : l ≠ j)
      (ord : (i < j ↔ l < j)) (adj : l.val=i.val+1) :
      0 < -(F l (v (u j))) / F i (v (u j)) := by
    have off (a) (ha : a ≠ j) : u j ∉ S a := by
      simpa [S,hoff j] using (hu.injective.ne ha.symm)
    have eq : ((S i).filter (· < u j)).card = ((S l).filter (· < u j)).card := by
      by_cases h : i < j
      · rw [show S i = insert (u i) H from rfl,show S l = insert (u l) H from rfl,
           Finset.filter_insert, Finset.filter_insert,if_pos (hu h),if_pos (hu (ord.mp h)),
           Finset.card_insert_of_notMem (by simp [hoff i]),
           Finset.card_insert_of_notMem (by simp [hoff l])]
      · simp [S,Finset.filter_insert,hu.lt_iff_lt,h,mt ord.mpr h]
    have a := gs i (u j) (off i hi)
    have c := gs l (u j) (off l hl)
    rw [← eq] at c
    have prod : 0 < G l (v (u j))*G i (v (u j)) := by
      have h := mul_pos c a
      rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm, pow_mul] at h
      norm_num at h
      exact h
    have h : 0 < -F l (v (u j)) * F i (v (u j)) := by
      simp only [F,LinearMap.smul_apply,smul_eq_mul,adj,← Nat.add_assoc,pow_succ,
        mul_neg_one,neg_mul,neg_neg]
      rw [mul_mul_mul_comm,← sq,← pow_mul,Nat.mul_comm, pow_mul]
      norm_num
      exact prod
    rw [← mul_div_mul_right _ _ (right_ne_zero_of_mul h.ne')]
    exact div_pos h (mul_self_pos.mpr (right_ne_zero_of_mul h.ne'))
  have z0 : F 0 (v (u 0)) = 0 := zero 0 _ (Finset.mem_insert_self _ _)
  have z2 : F 2 (v (u 2)) = 0 := zero 2 _ (Finset.mem_insert_self _ _)
  let a := -F 1 (v (u 2)) / F 0 (v (u 2))
  let c := -F 2 (v (u 0)) / F 1 (v (u 0))
  have pa : 0 < a := opp 0 1 2 (by decide) (by decide) (by decide) rfl
  have pc : 0 < c := opp 1 2 0 (by decide) (by decide) (by decide) rfl
  let L := (c*a) • F 0 + c • F 1 + F 2
  have eval (x) : L x = c*a*F 0 x + c*F 1 x + F 2 x := rfl
  have lzero (k) (hk : k ∈ insert (u 2) (S 0)) : L (v k) = 0 := by
    rw [eval]
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have nz : F 0 (v (u 2)) ≠ 0 := by
        intro h; simp [a,h] at pa
      have e : a * F 0 (v (u 2)) = -F 1 (v (u 2)) := div_mul_cancel₀ _ nz
      rw [mul_assoc c a,e,z2]; ring
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have nz : F 1 (v (u 0)) ≠ 0 := by
        intro h; simp [c,h] at pc
      have e : c * F 1 (v (u 0)) = -F 2 (v (u 0)) := div_mul_cancel₀ _ nz
      rw [e,z0]; ring
    · have h (i) := zero i k (Finset.mem_insert_of_mem hk)
      rw [h 0,h 1,h 2]; ring
  have two (i j : Fin 3) (h : j ≠ i) : (insert (u j) (S i)).card = d+1 := by
    rw [Finset.card_insert_of_notMem,sc]
    simpa [S,hoff j] using hu.injective.ne h
  have total : L y = 0 := by
    let f := (insert (u 2) (S 0)).orderEmbOfFin (two 0 2 (by decide))
    let M : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := fun i j => v (f j) i
    have unit : IsUnit M.det := by
      apply isUnit_iff_ne_zero.mpr
      rcases hp with pos|neg
      · exact (pos f).ne'
      · exact (neg f).ne
    let z := Matrix.mulVec M⁻¹ y
    have h : M.mulVec z = y := by
      unfold z
      rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv M unit,Matrix.one_mulVec]
    have hy' : ∑ j, z j • v (f j) = y := by
      funext i
      simpa only [Matrix.mulVec,dotProduct,M,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
        mul_comm] using congrFun h i
    rw [← hy',map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul,lzero _ ((insert (u 2) (S 0)).orderEmbOfFin_mem _ j),smul_zero]
  have rep (i : Fin 3) (D : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) :
      ∑ k, w i k * D (v k) = D y := by
    simpa only [map_sum,map_smul,smul_eq_mul,v] using congrArg D (hy i)
  have nn (i k) : 0 ≤ w i k * F i (v k) := by
    by_cases h : w i k = 0
    · simp [h]
    by_cases hk : k ∈ S i
    · simp [zero i k hk]
    exact mul_nonneg (hw i k) (sign i k h hk).le
  have nn' (i) : 0 ≤ F i y := by
    rw [← rep i]
    exact Finset.sum_nonneg fun k _ => nn i k
  have allzero (i) : F i y = 0 := by
    rw [eval] at total
    have h0 := mul_nonneg (mul_pos pc pa).le (nn' 0)
    have h1 := mul_nonneg pc.le (nn' 1)
    have h2 := nn' 2
    fin_cases i
    · exact (mul_eq_zero.mp (show c*a*F 0 y=0 by linarith only [total,h0,h1,h2])).resolve_left
        (mul_pos pc pa).ne'
    · exact (mul_eq_zero.mp (show c*F 1 y=0 by linarith only [total,h0,h1,h2])).resolve_left pc.ne'
    · change F 2 y = 0
      linarith only [total,h0,h1,h2]
  have mem (i k) (hk : w i k ≠ 0) : k ∈ S i := by
    by_contra h
    have hpos := mul_pos (lt_of_le_of_ne (hw i k) (Ne.symm hk)) (sign i k hk h)
    have hle := Finset.single_le_sum (f := fun t => w i t * F i (v t))
      (fun t _ => nn i t) (Finset.mem_univ k)
    rw [rep i (F i),allzero] at hle
    exact hpos.not_ge hle
  have same (i j k) (hk : w i k ≠ 0) : w j k = w i k := by
    by_cases h : j = i
    · rw [h]
    let W := insert (u j) (S i)
    have hkW : k ∈ W := Finset.mem_insert_of_mem (mem i k hk)
    have her : (W.erase k).card = d := by
      rw [Finset.card_erase_of_mem hkW,two i j h,Nat.add_sub_cancel]
    obtain ⟨D,Dz,Dp⟩ := alternating_tverberg_order_form p hp (W.erase k) her
    have nz : D (v k) ≠ 0 :=
      right_ne_zero_of_mul (Dp k (Finset.notMem_erase _ _)).ne'
    have value (l : Fin 3) (hl : S l ⊆ W) : D y = w l k * D (v k) := by
      rw [← rep l,Finset.sum_eq_single k]
      · intro t _ htk
        by_cases ht : w l t = 0
        · rw [ht,zero_mul]
        exact mul_eq_zero_of_right _ (Dz _ (Finset.mem_erase.mpr ⟨htk,hl (mem l t ht)⟩))
      · simp
    have sub : S j ⊆ W := by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · exact Finset.mem_insert_self _ _
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hl)
    exact mul_right_cancel₀ nz ((value j sub).symm.trans (value i (Finset.subset_insert _ _)))
  intro i k hk
  refine ⟨?_,fun j => same i j k hk⟩
  have ha (j) : k ∈ S j := mem j k (by rw [same i j k hk]; exact hk)
  by_contra h
  have h0 := (Finset.mem_insert.mp (ha 0)).resolve_right h
  have h1 := (Finset.mem_insert.mp (ha 1)).resolve_right h
  exact (show (0 : Fin 3) ≠ 1 by decide) (hu.injective (h0.symm.trans h1))
