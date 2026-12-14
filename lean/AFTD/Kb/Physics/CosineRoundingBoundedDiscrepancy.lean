import AFTD.Prelude
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# cosine_rounding_bounded_discrepancy

Topic: classical_mechanics   Node: 7ee64265c340

Provenance: helper lemma. AFTD construction for OP-3551, proposed here from arXiv:2008.01685, Phys. Rev. E 102, 023005 (2020), Sections III–V. That paper recovers perfect free chains from prescribed odd frequency gaps. OP-3551 asks for control of both mass and spring contrast in terms of the maximum permitted gap. Rounding lemma for the large-budget construction.

Given a finite set s of positive frequencies in Fin N and functions a,b : Fin N → ℝ with a_i ≤ 0 ≤ b_i and i|a_i|, i|b_i| ≤ 1 on s, there is c : Fin N → ℝ taking one of a_i,b_i at each i of s such that |∑_{i∈s} c_i cos(it)| ≤ 256 simultaneously for every real t between 0 and 8 inclusive.
-/

namespace CradleRounding

theorem step (x a t : ℝ) (ha : |a| ≤ 1) (ht : 0 ≤ t) :
    ((x+a)^2 + 16*t)^3 ≤ (x^2 + 16*(t+1))^3 + 6*(x^2 + 16*t)^2*x*a := by
  let y := x^2 + 16*t
  let b := 2*x*a + a^2
  have a2 : a^2 ≤ 1 := by nlinarith [sq_abs a, abs_nonneg a]
  have p : 0 ≤ y := by unfold y; positivity
  have b1 : b ≤ y+2 := by unfold b y; nlinarith [sq_nonneg (x-a)]
  have b2 : b^2 ≤ 8*y+2 := by
    unfold b y
    nlinarith [sq_nonneg (2*x*a-a^2),mul_le_mul_of_nonneg_left a2 (sq_nonneg x),
      mul_le_mul_of_nonneg_left a2 (sq_nonneg a)]
  calc
    _ = y^3 + 6*y^2*x*a + 3*y^2*a^2 + b^2*(3*y+b) := by unfold y b; ring
    _ ≤ y^3 + 6*y^2*x*a + 3*y^2*1 + (8*y+2)*(4*y+2) := by
      apply add_le_add
      · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left a2 (by positivity))
      · exact (mul_le_mul_of_nonneg_left (by linarith : 3*y+b ≤ 4*y+2) (sq_nonneg b)).trans
          (mul_le_mul_of_nonneg_right b2 (by positivity))
    _ ≤ (y+16)^3 + 6*y^2*x*a := by nlinarith [sq_nonneg y]
    _ = _ := by unfold y; ring

theorem select {ι κ : Type} [Fintype κ] (s : Finset ι) (v : ι → κ → ℝ) (a b : ι → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 0) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ba : ∀ i ∈ s, ∀ j, |a i * v i j| ≤ 1) (bb : ∀ i ∈ s, ∀ j, |b i * v i j| ≤ 1)
    (x : κ → ℝ) :
    ∃ c : ι → ℝ, (∀ i ∈ s, c i = a i ∨ c i = b i) ∧
      ∑ j, (x j + ∑ i ∈ s, c i * v i j)^6 ≤ ∑ j, (x j ^ 2 + 16*s.card)^3 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    exact ⟨a, by simp, by simp [← pow_mul]⟩
  | @insert i s hi ih =>
    have sub := Finset.subset_insert i s
    let w := ∑ j, 6*(x j^2 + 16*s.card)^2*x j*v i j
    have ex : ∃ u : ℝ, (u = a i ∨ u = b i) ∧ u*w ≤ 0 ∧ ∀ j, |u*v i j| ≤ 1 := by
      rcases le_total 0 w with h|h
      · exact ⟨_,Or.inl rfl,mul_nonpos_of_nonpos_of_nonneg (ha i (by simp)) h,ba i (by simp)⟩
      · exact ⟨_,Or.inr rfl,mul_nonpos_of_nonneg_of_nonpos (hb i (by simp)) h,bb i (by simp)⟩
    obtain ⟨u,hu,hw,hv⟩ := ex
    obtain ⟨c,hc,h⟩ := ih (fun j hj => ha j (sub hj)) (fun j hj => hb j (sub hj))
      (fun j hj => ba j (sub hj)) (fun j hj => bb j (sub hj)) (fun j => x j + u * v i j)
    refine ⟨Function.update c i u, ?_, ?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with hli|hs
      · subst l; simpa using hu
      · rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hs))]
        exact hc l hs
    have aux (j : κ) :
        ∑ l ∈ s, Function.update c i u l * v l j = ∑ l ∈ s, c l * v l j := by
      exact Finset.sum_congr rfl fun l hl => by
        rw [Function.update_of_ne (show l ≠ i from fun e => hi (e ▸ hl))]
    simp only [Finset.sum_insert hi, Function.update_self, aux, ← add_assoc,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    apply h.trans
    apply le_trans _ (add_le_of_nonpos_right hw)
    unfold w
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    exact (step (x j) (u*v i j) s.card (hv j) (by positivity)).trans_eq (by ring)

end CradleRounding

namespace CradleRounding

theorem block {N : ℕ} (s : Finset (Fin N)) (u : ℕ) (hu : 1 ≤ u)
    (hs : ∀ i ∈ s, u^6 ≤ i.val ∧ i.val < (2*u)^6) (a b : Fin N → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 0) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ba : ∀ i ∈ s, |a i| * i.val ≤ 1) (bb : ∀ i ∈ s, |b i| * i.val ≤ 1) :
    ∃ c : Fin N → ℝ, (∀ i ∈ s, c i = a i ∨ c i = b i) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 8 → |∑ i ∈ s, c i * Real.cos (i.val*t)| ≤ 128/u := by
  let m := u^6
  have pm : 0 < (m:ℝ) := by unfold m; positivity
  have pu : 0 < (u:ℝ) := by positivity
  have card : (s.card:ℝ) ≤ 64 * m := by
    have sub : s.image Fin.val ⊆ Finset.range (64*m) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      rw [Finset.mem_range, show 64*m = (2*u)^6 by unfold m; ring]
      exact (hs _ hj).2
    have h := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h
    exact_mod_cast h
  let p := fun j : Fin (9*m^2) => (j.val:ℝ) / m^2
  let v := fun i : Fin N => fun j : Fin (9*m^2) => (m:ℝ)*Real.cos (i.val*p j)
  have bound (w : Fin N → ℝ) (bw : ∀ i ∈ s, |w i| * i.val ≤ 1) (i) (hi : i ∈ s) (j) :
      |w i * v i j| ≤ 1 := by
    unfold v
    rw [← mul_assoc, abs_mul, abs_mul, abs_of_pos pm]
    have hv : (m:ℝ) ≤ i.val := by exact_mod_cast (hs i hi).1
    exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans
      ((mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans (bw i hi))
  obtain ⟨c,hc,h⟩ := select s v a b ha hb (bound a ba) (bound b bb) (fun _ => 0)
  simp only [zero_add, zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow] at h
  let f := fun t : ℝ => ∑ i ∈ s, c i * Real.cos (i.val*t)
  have grid (j : Fin (9*m^2)) : |f (p j)| ≤ 64 / (u:ℝ) := by
    have h6 := (Finset.single_le_sum (f := fun l => (∑ i ∈ s, c i * v i l)^6)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans h
    have eq : (∑ i ∈ s, c i * v i j) = (m:ℝ) * f (p j) := by
      unfold f v
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq, mul_pow] at h6
    have h' : |f (p j)|^6 * (m:ℝ)^6 ≤ (64/(u:ℝ))^6 * (m:ℝ)^6 := by
      rw [Even.pow_abs (by decide : Even 6), mul_comm]
      apply le_trans h6
      calc
        _ ≤ 9 * (m:ℝ)^2 * (16*(64*m))^3 := by gcongr
        _ ≤ _ := by
          unfold m
          push_cast
          field_simp
          norm_num
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) (by decide : 6 ≠ 0)).mp
      ((mul_le_mul_iff_left₀ (by positivity : 0 < (m:ℝ)^6)).mp h')
  refine ⟨c,hc, fun t ht ht' => ?_⟩
  have hp : t * (m:ℝ)^2 < (9*m^2 : ℕ) := by
    push_cast
    exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
  let j : Fin (9*m^2) := ⟨⌊t * (m:ℝ)^2⌋₊,by exact_mod_cast (Nat.floor_le (by positivity)).trans_lt hp⟩
  have dist : |t - p j| ≤ 1/(m:ℝ)^2 := by
    have l : (j.val:ℝ) ≤ t * (m:ℝ)^2 := Nat.floor_le (by positivity)
    have g : t * (m:ℝ)^2 < (j.val:ℝ)+1 := Nat.lt_floor_add_one _
    unfold p
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have small : |f t - f (p j)| ≤ 64 / (u:ℝ) := by
    unfold f
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ s, 1/(m:ℝ)^2 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        have hc' : |c i| * i.val ≤ 1 := by
          rcases hc i hi with he|he
          · rw [he]; exact ba i hi
          · rw [he]; exact bb i hi
        rw [← mul_sub, abs_mul]
        apply (mul_le_mul_of_nonneg_left (Real.abs_cos_sub_cos_le _ _) (abs_nonneg _)).trans
        rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) i.val), ← mul_assoc]
        exact (mul_le_of_le_one_left (abs_nonneg _) hc').trans dist
      _ ≤ 64 / (m:ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        field_simp
        linarith
      _ ≤ _ := by
        have hmu : (u:ℝ) ≤ m := by
          unfold m
          push_cast
          exact le_self_pow₀ (by exact_mod_cast hu) (by decide)
        gcongr
  change |f t| ≤ _
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans small)).trans
    ((add_le_add le_rfl (grid j)).trans_eq (by ring))

end CradleRounding

namespace CradleRounding

theorem levels {N : ℕ} (s : Finset (Fin N)) (k : ℕ)
    (hs : ∀ i ∈ s, 0 < i.val ∧ i.val < (2^k)^6) (a b : Fin N → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 0) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ba : ∀ i ∈ s, |a i| * i.val ≤ 1) (bb : ∀ i ∈ s, |b i| * i.val ≤ 1) :
    ∃ c : Fin N → ℝ, (∀ i ∈ s, c i = a i ∨ c i = b i) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 8 → |∑ i ∈ s, c i * Real.cos (i.val*t)| ≤ 256 - 256/2^k := by
  induction k generalizing s with
  | zero =>
    have e : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      have h := hs i hi
      norm_num at h
      omega
    subst s
    exact ⟨a,by simp,by simp⟩
  | succ k ih =>
    let p := fun i : Fin N => i.val < (2^k)^6
    let lo := s.filter p
    let hi := s.filter (fun i => ¬p i)
    have l := Finset.filter_subset p s
    have r := Finset.filter_subset (fun i => ¬p i) s
    obtain ⟨c,hc,bc⟩ := ih lo (fun i h => ⟨(hs i (l h)).1,(Finset.mem_filter.mp h).2⟩)
      (fun i h => ha i (l h)) (fun i h => hb i (l h))
      (fun i h => ba i (l h)) (fun i h => bb i (l h))
    have sh (i) (h : i ∈ hi) : (2^k)^6 ≤ i.val ∧ i.val < (2*2^k)^6 := by
      rw [← pow_succ']
      exact ⟨not_lt.mp (Finset.mem_filter.mp h).2, (hs i (r h)).2⟩
    obtain ⟨d,hd,bd⟩ := block hi (2^k) (Nat.one_le_pow _ _ (by decide)) sh a b
      (fun i h => ha i (r h)) (fun i h => hb i (r h))
      (fun i h => ba i (r h)) (fun i h => bb i (r h))
    let e := fun i => if p i then c i else d i
    refine ⟨e,?_,fun t ht ht' => ?_⟩
    · intro i h
      by_cases hp : p i
      · simpa [e,hp] using hc i (Finset.mem_filter.mpr ⟨h,hp⟩)
      · simpa [e,hp] using hd i (Finset.mem_filter.mpr ⟨h,hp⟩)
    have eq : (∑ i ∈ s, e i * Real.cos (i.val*t)) =
        (∑ i ∈ lo, c i * Real.cos (i.val*t)) + ∑ i ∈ hi, d i * Real.cos (i.val*t) := by
      rw [← Finset.sum_filter_add_sum_filter_not s p]
      congr 1
      · exact Finset.sum_congr rfl fun i h => by rw [show e i = c i from if_pos (Finset.mem_filter.mp h).2]
      · exact Finset.sum_congr rfl fun i h => by rw [show e i = d i from if_neg (Finset.mem_filter.mp h).2]
    rw [eq]
    apply (abs_add_le _ _).trans
    apply (add_le_add (bc t ht ht') (bd t ht ht')).trans_eq
    push_cast
    rw [pow_succ]
    field_simp
    ring

end CradleRounding

theorem cosine_rounding_bounded_discrepancy {N : ℕ} (s : Finset (Fin N))
    (hs : ∀ i ∈ s, 0 < i.val) (a b : Fin N → ℝ)
    (ha : ∀ i ∈ s, a i ≤ 0) (hb : ∀ i ∈ s, 0 ≤ b i)
    (ba : ∀ i ∈ s, |a i| * i.val ≤ 1) (bb : ∀ i ∈ s, |b i| * i.val ≤ 1) :
    ∃ c : Fin N → ℝ, (∀ i ∈ s, c i = a i ∨ c i = b i) ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ 8 → |∑ i ∈ s, c i * Real.cos (i.val*t)| ≤ 256 := by
  have ub (i : Fin N) (h : i ∈ s) : 0 < i.val ∧ i.val < (2^N)^6 :=
    ⟨hs i h, (i.isLt.trans (Nat.lt_two_pow_self)).trans_le
      (le_self_pow₀ (Nat.one_le_pow _ _ (by decide)) (by decide))⟩
  obtain ⟨c,hc,bound⟩ := CradleRounding.levels s N ub a b ha hb ba bb
  exact ⟨c,hc,fun t ht ht' => (bound t ht ht').trans (sub_le_self _ (by positivity))⟩
