import AFTD.Prelude
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_interpolation_pair

Topic: combinatorics   Node: ff08d33a4af2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. An obstruction to proposed separation tables on ordered circuits. See experiments 90077 and 90082.

In dimension d consider two disjointly supported signed representations on d+2 ordered homogeneous rows. If a linear form with d prescribed root rows is negative on their common lifted vector, some strictly negative contribution in each representation gives a pair with as many intervening roots as intervening selected rows.
-/

set_option maxHeartbeats 4200000

private theorem alternating_tverberg_circuit_order_form {d m : ℕ}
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

private theorem alternating_tverberg_circuit_zero {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (S : Finset (Fin m)) (hS : S.card = d+1)
    (L : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ) (lzero : ∀ k ∈ S, L (Matrix.vecCons 1 (p k)) = 0)
    (y : Fin (d+1) → ℝ) : L y = 0 := by
  let v (k) := Matrix.vecCons (1 : ℝ) (p k)
  let f := S.orderEmbOfFin hS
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
  rw [map_smul,show L (v (f j)) = 0 from lzero _ (S.orderEmbOfFin_mem _ j),smul_zero]

private theorem alternating_tverberg_circuit_neighbors {m : ℕ}
    (U : Finset (Fin m)) (hU : 2 ≤ U.card) (b : Fin m) (hb : b ∉ U) :
    ∃ x ∈ U, ∃ z ∈ U, x ≠ z ∧
    ∀ a : Fin m, a = x ∨ a = z →
      (∀ k ∈ U, k ≠ a → (a < k ↔ b < k)) ∨
      (∀ k ∈ U, k ≠ a → ¬(a < k ↔ b < k)) := by
  classical
  have h : U.Nonempty := Finset.card_pos.mp (by omega)
  have diff : U.min' h ≠ U.max' h := by
    intro e
    have le : U.card ≤ 1 := Finset.card_le_one.mpr (by
      intro i hi j hj
      have := U.min'_le i hi
      have := U.min'_le j hj
      have := U.le_max' i hi
      have := U.le_max' j hj
      omega)
    omega
  by_cases hl : (U.filter (· < b)).Nonempty
  · by_cases hr : (U.filter (b < ·)).Nonempty
    · let x := (U.filter (· < b)).max' hl
      let z := (U.filter (b < ·)).min' hr
      obtain ⟨hx,hxb⟩ := Finset.mem_filter.mp ((U.filter (· < b)).max'_mem hl)
      obtain ⟨hz,hbz⟩ := Finset.mem_filter.mp ((U.filter (b < ·)).min'_mem hr)
      change x < b at hxb
      change b < z at hbz
      refine ⟨x,hx,z,hz,by omega,?_⟩
      rintro a (rfl|rfl) <;> left <;> intro k hk hn
      · have ne : k ≠ b := by rintro rfl; contradiction
        have lt : k < b → k ≤ x := fun e => Finset.le_max' _ k (Finset.mem_filter.mpr ⟨hk,e⟩)
        omega
      · have lt : b < k → z ≤ k := fun e => Finset.min'_le _ k (Finset.mem_filter.mpr ⟨hk,e⟩)
        omega
    · refine ⟨_,U.min'_mem h,_,U.max'_mem h,diff,?_⟩
      rintro a (rfl|rfl)
      · right
        intro k hk hn
        have := U.min'_le k hk
        have : ¬ b < k := fun e => hr ⟨k,Finset.mem_filter.mpr ⟨hk,e⟩⟩
        omega
      · left
        intro k hk hn
        have := U.le_max' k hk
        have : ¬ b < k := fun e => hr ⟨k,Finset.mem_filter.mpr ⟨hk,e⟩⟩
        omega
  · have rise (k) (hk : k ∈ U) : b < k := by
      have : ¬ k < b := fun e => hl ⟨k,Finset.mem_filter.mpr ⟨hk,e⟩⟩
      have : k ≠ b := by rintro rfl; contradiction
      omega
    refine ⟨_,U.min'_mem h,_,U.max'_mem h,diff,?_⟩
    rintro a (rfl|rfl)
    · left
      intro k hk hn
      have := U.min'_le k hk
      have := rise k hk
      omega
    · right
      intro k hk hn
      have := U.le_max' k hk
      have := rise k hk
      omega

private theorem alternating_tverberg_circuit_swap {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (H U : Finset (Fin m)) {b a w : Fin m} (hb : b ∉ H) (ha : a ∉ H)
    (hH : (insert b H).card = d)
    (hoff : ∀ k ∈ U, k ∉ insert b H) (hw : w ∈ U) (hne : w ≠ a)
    (near : (∀ k ∈ U, k ≠ a → (a < k ↔ b < k)) ∨
      (∀ k ∈ U, k ≠ a → ¬(a < k ↔ b < k)))
    (F : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (fz : ∀ k ∈ insert b H, F (Matrix.vecCons 1 (p k)) = 0)
    {y : Fin (d+1) → ℝ} (neg : F y < 0) :
    ∃ G : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ,
      (∀ k ∈ insert a H, G (Matrix.vecCons 1 (p k)) = 0) ∧
      G (Matrix.vecCons 1 (p w)) = F (Matrix.vecCons 1 (p w)) ∧
      ∀ k ∈ U, k ≠ a → 0 < F (Matrix.vecCons 1 (p k))*G (Matrix.vecCons 1 (p k)) := by
  classical
  let v k := Matrix.vecCons (1 : ℝ) (p k)
  let R := insert b H
  let S := insert a H
  have hS : S.card = d := by
    rw [Finset.card_insert_of_notMem hb] at hH
    unfold S
    rw [Finset.card_insert_of_notMem ha,hH]
  have fw : F (v w) ≠ 0 := by
    intro he
    refine neg.ne (alternating_tverberg_circuit_zero p hp (insert w R) ?_ F ?_ y)
    · rw [Finset.card_insert_of_notMem (hoff w hw),show R.card = d from hH]
    · intro k hk
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact he
      · exact fz _ hk
  obtain ⟨P,pz,ps⟩ := alternating_tverberg_circuit_order_form p hp R hH
  obtain ⟨Q,qz,qs⟩ := alternating_tverberg_circuit_order_form p hp S hS
  have so (k) (hk : k ∈ U) (hne : k ≠ a) : k ∉ S := by
    have : k ∉ H := fun h => hoff k hk (Finset.mem_insert_of_mem h)
    simp [S,hne,this]
  have pw : P (v w) ≠ 0 := right_ne_zero_of_mul (ps w (hoff w hw)).ne'
  have qw : Q (v w) ≠ 0 := right_ne_zero_of_mul (qs w (so w hw hne)).ne'
  let c := F (v w) / P (v w)
  let e := F (v w) / Q (v w)
  have exactP (u) : F u = c * P u := by
    apply sub_eq_zero.mp
    exact alternating_tverberg_circuit_zero p hp (insert w R) (by rw [Finset.card_insert_of_notMem (hoff w hw),show R.card = d from hH]) (F - c • P) (by
      intro k hk
      change F (v k) - c * P (v k) = 0
      rcases Finset.mem_insert.mp hk with rfl|hk
      · exact sub_eq_zero.mpr (div_mul_cancel₀ _ pw).symm
      · rw [show F (v k) = 0 from fz k hk,show P (v k) = 0 from pz k hk,mul_zero,sub_zero]) u
  have ew : e * Q (v w) = F (v w) := div_mul_cancel₀ _ qw
  refine ⟨e • Q,fun k hk => by simp [qz k hk], ew,?_⟩
  let sgn (T : Finset (Fin m)) (k : Fin m) := (-1 : ℝ) ^ (T.filter (· < k)).card
  have same (k) (hk : k ∈ U) (hka : k ≠ a) :
      sgn R k * sgn S k = sgn R w * sgn S w := by
    have calcsgn (t : Fin m) (ht : t ∉ H) (j) :
        sgn (insert t H) j = sgn H j * (if t < j then (-1 : ℝ) else 1) := by
      by_cases h : t < j
      · simp [sgn, Finset.filter_insert,h,ht,pow_succ]
      · simp [sgn, Finset.filter_insert,h]
    have eq (j) : sgn R j * sgn S j =
        (if b < j then (-1 : ℝ) else 1)*(if a < j then (-1 : ℝ) else 1) := by
      unfold R S
      rw [calcsgn _ hb,calcsgn _ ha,mul_mul_mul_comm,← sq]
      unfold sgn
      rw [← pow_mul,Nat.mul_comm,pow_mul]
      norm_num
    rw [eq,eq]
    rcases near with h|h
    · simp only [h k hk hka,h w hw hne]
      split_ifs <;> norm_num
    · have eqk : a < k ↔ ¬ b < k := by specialize h k hk hka; tauto
      have eqw : a < w ↔ ¬ b < w := by specialize h w hw hne; tauto
      by_cases u : b < k <;> by_cases t : b < w <;> simp [eqk,eqw,u,t]
  have mul (k) (hk : k ∈ U) (hka : k ≠ a) :
      0 < (sgn R w * sgn S w) * (P (v k) * Q (v k)) := by
    rw [← same k hk hka,mul_mul_mul_comm]
    exact mul_pos (ps k (hoff k hk)) (qs k (so k hk hka))
  intro k hk hka
  have h := mul_pos (mul k hk hka) (mul w hw hne)
  rw [mul_mul_mul_comm,← sq] at h
  have pos := pos_of_mul_pos_right h (sq_nonneg _)
  change 0 < F (v k)*(e * Q (v k))
  rw [exactP,mul_mul_mul_comm]
  have he : c * e = (F (v w) * F (v w)) / (P (v w) * Q (v w)) := by
    unfold c e; rw [div_mul_div_comm]
  rw [he,div_mul_eq_mul_div, mul_div_assoc]
  apply mul_pos (mul_self_pos.mpr fw)
  rw [← mul_div_mul_right _ _ (mul_ne_zero pw qw)]
  exact div_pos pos (mul_self_pos.mpr (mul_ne_zero pw qw))

/-- In dimension d consider two disjointly supported signed representations on d+2 ordered homogeneous rows. If a linear form with d prescribed root rows is negative on their common lifted vector, some strictly negative contribution in each representation gives a pair with as many intervening roots as intervening selected rows. -/
theorem alternating_tverberg_interpolation_pair {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (hp : is_order_type_homogeneous d m p)
    (W : Finset (Fin m)) (hW : W.card = d+2)
    (u v : Fin m → ℝ) (dis : ∀ k ∈ W, u k = 0 ∨ v k = 0)
    (y : Fin (d+1) → ℝ)
    (hu : ∑ k ∈ W, u k • Matrix.vecCons (1 : ℝ) (p k) = y)
    (hv : ∑ k ∈ W, v k • Matrix.vecCons (1 : ℝ) (p k) = y)
    (R : Finset (Fin m)) (hR : R.card = d)
    (F : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ)
    (fz : ∀ k ∈ R, F (Matrix.vecCons 1 (p k)) = 0)
    (neg : F y < 0) :
    ∃ i ∈ W, ∃ j ∈ W, u i * F (Matrix.vecCons 1 (p i)) < 0 ∧
      v j * F (Matrix.vecCons 1 (p j)) < 0 ∧
      (R.filter (fun t => min i j < t ∧ t < max i j)).card =
        (W.filter (fun t => min i j < t ∧ t < max i j)).card := by
  classical
  let P k := Matrix.vecCons (1 : ℝ) (p k)
  suffices res : ∀ n : ℕ, ∀ T : Finset (Fin m), T.card = d → (T \ W).card ≤ n →
      ∀ G : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ, (∀ k ∈ T, G (P k) = 0) → G y < 0 →
      ∃ i ∈ W, ∃ j ∈ W, u i * G (P i) < 0 ∧ v j * G (P j) < 0 ∧
        (T.filter (fun t => min i j < t ∧ t < max i j)).card =
          (W.filter (fun t => min i j < t ∧ t < max i j)).card from
    res _ R hR le_rfl F fz neg
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T hT hnum G gz gy
    by_cases sub : T ⊆ W
    · have pick (c : Fin m → ℝ) (hc : ∑ k ∈ W, c k • P k = y) :
          ∃ k ∈ W, c k * G (P k) < 0 := by
        by_contra! h
        have he := congrArg G hc
        simp only [map_sum,map_smul,smul_eq_mul] at he
        rw [← he] at gy
        exact gy.not_ge (Finset.sum_nonneg h)
      obtain ⟨i,hi,ineg⟩ := pick u hu
      obtain ⟨j,hj,jneg⟩ := pick v hv
      have io : i ∉ T := fun h => by simp [gz _ h] at ineg
      have jo : j ∉ T := fun h => by simp [gz _ h] at jneg
      have ij : i ≠ j := by
        rintro rfl
        rcases dis i hi with h|h
        · simp [h] at ineg
        · simp [h] at jneg
      have eq : W = insert i (insert j T) := by
        symm
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · exact Finset.insert_subset hi (Finset.insert_subset hj sub)
        rw [Finset.card_insert_of_notMem (by simp [ij,io]),Finset.card_insert_of_notMem jo,hT,hW]
      refine ⟨i,hi,j,hj,ineg,jneg,?_⟩
      rw [eq]
      rw [Finset.filter_insert,if_neg (by simp only [min_lt_iff,lt_max_iff]; omega),
        Finset.filter_insert,if_neg (by simp only [min_lt_iff,lt_max_iff]; omega)]
    obtain ⟨b,hb,bo⟩ := Finset.not_subset.mp sub
    let H := T.erase b
    let U := W \ T
    have hH : insert b H = T := Finset.insert_erase hb
    have bn : b ∉ H := Finset.notMem_erase _ _
    have off (k) (hk : k ∈ U) : k ∉ insert b H := by
      rw [hH]
      exact (Finset.mem_sdiff.mp hk).2
    have hU : 2 ≤ U.card := by
      have := Finset.card_sdiff_add_card_inter W T
      have le := Finset.card_le_card (Finset.inter_subset_right (s₁ := W) (s₂ := T))
      unfold U
      omega
    have bo' : b ∉ U := fun h => bo (Finset.mem_sdiff.mp h).1
    obtain ⟨x,hx,z,hz,xz,near⟩ := alternating_tverberg_circuit_neighbors U hU b bo'
    have out (k) (hk : k ∈ U) : k ∉ H := fun h => off k hk (Finset.mem_insert_of_mem h)
    have hH' : (insert b H).card = d := by rw [hH,hT]
    have zero : ∀ k ∈ insert b H, G (Matrix.vecCons 1 (p k)) = 0 := by rw [hH]; exact gz
    obtain ⟨A,az,aw,asign⟩ := alternating_tverberg_circuit_swap p hp H U bn (out x hx)
      hH' off hz xz.symm (near x (Or.inl rfl)) G zero gy
    obtain ⟨B,bz,bw,bsign⟩ := alternating_tverberg_circuit_swap p hp H U bn (out z hz)
      hH' off hx xz (near z (Or.inr rfl)) G zero gy
    have e : G y = A y + B y := by
      have hc : (insert x (insert z H)).card = d+1 := by
        rw [Finset.card_insert_of_notMem bn] at hH'
        rw [Finset.card_insert_of_notMem (by simp [xz,out x hx]),
          Finset.card_insert_of_notMem (out z hz),hH']
      have he (k) (hk : k ∈ insert x (insert z H)) : (G - (A+B)) (P k) = 0 := by
        change G (P k) - (A (P k) + B (P k)) = 0
        unfold P
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [az _ (Finset.mem_insert_self _ _),bw,zero_add,sub_self]
        rcases Finset.mem_insert.mp hk with rfl|hk
        · rw [bz _ (Finset.mem_insert_self _ _),aw,add_zero,sub_self]
        · rw [az _ (Finset.mem_insert_of_mem hk),bz _ (Finset.mem_insert_of_mem hk),
            zero _ (Finset.mem_insert_of_mem hk),add_zero,sub_self]
      exact sub_eq_zero.mp (alternating_tverberg_circuit_zero p hp _ hc _ he y)
    obtain ⟨a,ha,ha',L,lz,ly,sgn⟩ : ∃ a ∈ U, (a = x ∨ a = z) ∧
        ∃ L : (Fin (d+1) → ℝ) →ₗ[ℝ] ℝ, (∀ k ∈ insert a H, L (P k) = 0) ∧
        L y < 0 ∧ ∀ k ∈ U, k ≠ a → 0 < G (P k)*L (P k) := by
      by_cases h : A y < 0
      · exact ⟨x,hx,Or.inl rfl,A,az,h,asign⟩
      · exact ⟨z,hz,Or.inr rfl,B,bz,by linarith,bsign⟩
    let S := insert a H
    have lt : (S \ W).card < n := by
      have eq : S \ W = (T \ W).erase b := by
        have := (Finset.mem_sdiff.mp ha).1
        ext k
        simp [S,H]
        grind
      rw [eq]
      exact lt_of_lt_of_le (Finset.card_erase_lt_of_mem (Finset.mem_sdiff.mpr ⟨hb,bo⟩)) hnum
    have hS : S.card = d := by
      rw [Finset.card_insert_of_notMem bn] at hH'
      unfold S
      rw [Finset.card_insert_of_notMem (out a ha),hH']
    obtain ⟨i,hi,j,hj,ineg,jneg,counts⟩ := ih _ lt S hS le_rfl L lz ly
    have keep (k) (hk : k ∈ W) (c : ℝ) (negk : c * L (P k) < 0) :
        k ∈ U ∧ k ≠ a ∧ c * G (P k) < 0 := by
      have nk : k ∉ insert a H := fun h => by simp [lz k h] at negk
      have ka : k ≠ a := fun h => nk (Finset.mem_insert.mpr (Or.inl h))
      have mem : k ∈ U := by
        apply Finset.mem_sdiff.mpr
        refine ⟨hk,fun h => ?_⟩
        have kb : k ≠ b := by rintro rfl; contradiction
        exact nk (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨kb,h⟩))
      refine ⟨mem,ka,?_⟩
      rcases mul_pos_iff.mp (sgn k mem ka) with h|h
      · exact mul_neg_of_neg_of_pos (neg_of_mul_neg_left negk h.2.le) h.1
      · exact mul_neg_of_pos_of_neg (pos_of_mul_neg_left negk h.2.le) h.1
    obtain ⟨iu,ia,ig⟩ := keep i hi _ ineg
    obtain ⟨ju,ja,jg⟩ := keep j hj _ jneg
    refine ⟨i,hi,j,hj,ig,jg,?_⟩
    have ib : i ≠ b := fun h => bo (h ▸ hi)
    have jb : j ≠ b := fun h => bo (h ▸ hj)
    have eq : (min i j < a ∧ a < max i j) ↔ (min i j < b ∧ b < max i j) := by
      simp only [min_lt_iff,lt_max_iff]
      rcases near a ha' with g|g <;> have := g i iu ia <;> have := g j ju ja <;> omega
    refine Eq.trans ?_ counts
    unfold S
    rw [← hH,Finset.filter_insert,Finset.filter_insert]
    simp only [eq]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [bn]),
        Finset.card_insert_of_notMem (by simp [out a ha])]
    · rfl
