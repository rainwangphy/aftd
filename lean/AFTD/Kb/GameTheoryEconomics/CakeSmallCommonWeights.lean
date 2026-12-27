import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_small_common_weights

Topic: fair_division   Node: 73b1b44bd775

Provenance: helper lemma. Denominator bound for cake_common_certificate_of_real_certificate on OP-4381.

Let v be a nonnegative real probability vector on m cells, B a positive integer and ε a nonnegative real. There are nonnegative integer weights w with total mass W between 1 and (m+1)! B^(m+1) such that for every vector of integer coefficients of absolute value at most B, each bound 1 or ε on its expectation under v holds also under w/W.
-/

namespace CakeSmall

open Finset Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma direction (c : ι) (d : ι → ℝ) (h : d ≠ 0) :
    ∃ e : ι → ℝ, (e = d ∨ e = -d) ∧ e c ≤ 0 ∧ ∃ i, e i < 0 := by
  rcases lt_trichotomy (d c) 0 with hn|he|hp
  · exact ⟨d, Or.inl rfl, hn.le, c, hn⟩
  · obtain ⟨i,hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra! ha
      exact h (funext ha)
    rcases hi.lt_or_gt with hl|hr
    · exact ⟨d, Or.inl rfl, he.le, i, hl⟩
    · exact ⟨-d, Or.inr rfl, by simp [he], i, by simpa using hr⟩
  · exact ⟨-d, Or.inr rfl, by simpa using hp.le, c, by simpa using hp⟩

lemma vertex (A : κ → ι → ℝ) (b : κ → ℝ) (c : ι) (x : ι → ℝ)
    (hx : ∀ r, A r ⬝ᵥ x ≤ b r)
    (hpos : ∀ i, ∃ r, ∀ z : ι → ℝ, A r ⬝ᵥ z = -z i) :
    ∃ y : ι → ℝ, (∀ r, A r ⬝ᵥ y ≤ b r) ∧ y c ≤ x c ∧
      ∀ d : ι → ℝ, (∀ r, A r ⬝ᵥ y = b r → A r ⬝ᵥ d = 0) → d = 0 := by
  classical
  let F := { y : ι → ℝ | (∀ r, A r ⬝ᵥ y ≤ b r) ∧ y c ≤ x c }
  let active := fun y : ι → ℝ => univ.filter fun r => A r ⬝ᵥ y = b r
  obtain ⟨_,⟨y,⟨hy,hyc⟩,rfl⟩,hmax⟩ :=
    Set.exists_max_image (active '' F) Finset.card (Set.toFinite _)
      ⟨active x,x,⟨hx,le_rfl⟩,rfl⟩
  refine ⟨y,hy,hyc,?_⟩
  intro d hd
  by_contra hne
  obtain ⟨e,he,hec,i,hi⟩ := direction c d hne
  have hz (r) (hr : A r ⬝ᵥ y = b r) : A r ⬝ᵥ e = 0 := by
    rcases he with h|h
    · rw [h,hd r hr]
    · rw [h,dotProduct_neg,hd r hr,neg_zero]
  let S := univ.filter fun r => 0 < A r ⬝ᵥ e
  have hS : S.Nonempty := by
    obtain ⟨r,hr⟩ := hpos i
    exact ⟨r,mem_filter.mpr ⟨mem_univ _,by rw [hr]; exact neg_pos.mpr hi⟩⟩
  let ratio := fun r => (b r - A r ⬝ᵥ y) / (A r ⬝ᵥ e)
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image ratio hS
  have hjp := (mem_filter.mp hj).2
  have ht : 0 ≤ ratio j := div_nonneg (sub_nonneg.mpr (hy j)) hjp.le
  let z := y + ratio j • e
  have eq (r) : A r ⬝ᵥ z = A r ⬝ᵥ y + ratio j * (A r ⬝ᵥ e) := by
    rw [show z = y + ratio j • e from rfl,dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hf : z ∈ F := by
    constructor
    · intro r
      rw [eq]
      by_cases h : 0 < A r ⬝ᵥ e
      · have hle := (le_div_iff₀ h).mp (hmin r (mem_filter.mpr ⟨mem_univ _,h⟩))
        linarith
      · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht (le_of_not_gt h))).trans (hy r)
    · change y c + ratio j * e c ≤ x c
      exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht hec)).trans hyc
  have hss : active y ⊂ active z := by
    constructor
    · intro r hr
      have hr' := (mem_filter.mp hr).2
      exact mem_filter.mpr ⟨mem_univ _,by rw [eq,hz r hr',mul_zero,add_zero,hr']⟩
    · intro h
      have h1 : A j ⬝ᵥ z = b j := by
        rw [eq]
        unfold ratio
        rw [div_mul_cancel₀ _ hjp.ne']
        ring
      have h2 := (mem_filter.mp (h (mem_filter.mpr ⟨mem_univ _,h1⟩))).2
      exact hjp.ne' (hz j h2)
  exact (card_lt_card hss).not_ge (hmax (active z) ⟨z,hf,rfl⟩)

lemma square [DecidableEq ι] (A : κ → ι → ℝ)
    (hf : ∀ d : ι → ℝ, (∀ r, A r ⬝ᵥ d = 0) → d = 0) :
    ∃ p : ι → κ, (Matrix.of fun i j => A (p i) j).det ≠ 0 := by
  classical
  let M : Matrix κ ι ℝ := Matrix.of A
  have hinj : Function.Injective M.mulVec := by
    intro x y h
    apply sub_eq_zero.mp
    exact hf _ fun r => by rw [dotProduct_sub]; exact sub_eq_zero.mpr (congrFun h r)
  have rankeq : M.rank = Fintype.card ι := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj (show Function.Injective M.mulVecLin from hinj),
      Module.finrank_pi]
  obtain ⟨J,p,hp,hsp,hli⟩ := exists_linearIndependent' ℝ M.row
  have : Finite J := Finite.of_injective p hp
  let : Fintype J := Fintype.ofFinite _
  have hc : Fintype.card J = Fintype.card ι := by
    rw [← finrank_span_eq_card hli,hsp,← M.rank_eq_finrank_span_row,rankeq]
  let e : ι ≃ J := Fintype.equivOfCardEq hc.symm
  refine ⟨p ∘ e, ?_⟩
  apply IsUnit.ne_zero
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  exact Matrix.linearIndependent_rows_iff_isUnit.mp (hli.comp e e.injective)

lemma det_bound [DecidableEq ι] (M : Matrix ι ι ℤ) (B : ℕ) (hB : ∀ i j, |M i j| ≤ B) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * B^(Fintype.card ι) := by
  rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs,Nat.cast_mul,Nat.cast_pow,Matrix.det_apply']
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, (B : ℤ) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [abs_mul,abs_unit_intCast,one_mul,Finset.abs_prod]
      exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hB (σ i) i)
    _ = _ := by simp [Fintype.card_perm]

lemma scale [DecidableEq ι] (M : Matrix ι ι ℤ) (b : ι → ℤ) (y : ι → ℝ)
    (hy : ∀ i, 0 ≤ y i)
    (he : M.map (Int.castRingHom ℝ) *ᵥ y = (Int.castRingHom ℝ) ∘ b) :
    ∃ w : ι → ℕ, ∀ i, (w i : ℝ) = (M.det.natAbs : ℝ) * y i := by
  let f := Int.castRingHom ℝ
  change f.mapMatrix M *ᵥ y = f ∘ b at he
  have hk (i) : f ((M.adjugate *ᵥ b) i) = f M.det * y i := by
    rw [f.map_mulVec]
    change (f.mapMatrix M.adjugate *ᵥ (f ∘ b)) i = _
    rw [f.map_adjugate,← he,Matrix.mulVec_mulVec,Matrix.adjugate_mul,
      Matrix.smul_mulVec,Matrix.one_mulVec,Pi.smul_apply,smul_eq_mul,f.map_det]
  refine ⟨fun i => ((M.adjugate *ᵥ b) i).natAbs,fun i => ?_⟩
  simp only [Nat.cast_natAbs,Int.cast_abs]
  change |f ((M.adjugate *ᵥ b) i)| = |f M.det| * y i
  rw [hk,abs_mul,abs_of_nonneg (hy i)]

end CakeSmall

namespace CakeSmall

open Finset Matrix

lemma retain {ι : Type} [Fintype ι] (B : ℕ) (hB : 1 ≤ B)
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (c : ι) :
    ∃ (D : ℕ) (w : ι → ℕ), 1 ≤ D ∧ D ≤ (Fintype.card ι).factorial * B^(Fintype.card ι) ∧
      (w c : ℝ) ≤ D * x c ∧
      ∀ (a : ι → ℤ) (b : ℤ), (∀ i, |a i| ≤ B) → |b| ≤ 1 →
        (∑ i, x i * (a i : ℝ)) ≤ b →
        (∑ i, (w i : ℝ) * (a i : ℝ)) ≤ D * (b : ℝ) := by
  classical
  let R := {p : (ι → ℤ) × ℤ // (∀ i, |p.1 i| ≤ B) ∧ |p.2| ≤ 1 ∧
    (fun i => (p.1 i : ℝ)) ⬝ᵥ x ≤ p.2}
  have : Finite R := by
    let code (r : R) : (ι → Set.Icc (-(B:ℤ)) B) × Set.Icc (-1:ℤ) 1 :=
      (fun i => ⟨r.val.1 i,abs_le.mp (r.property.1 i)⟩,⟨r.val.2,abs_le.mp r.property.2.1⟩)
    refine Finite.of_injective code ?_
    intro r s h
    exact Subtype.ext (Prod.ext
      (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) i))
      (congrArg Subtype.val (congrArg Prod.snd h)))
  let : Fintype R := Fintype.ofFinite _
  let A := fun r : R => fun i => (r.val.1 i : ℝ)
  let b := fun r : R => (r.val.2 : ℝ)
  have hpos (i : ι) : ∃ r : R, b r = 0 ∧ ∀ z : ι → ℝ, A r ⬝ᵥ z = -z i := by
    let a : ι → ℤ := fun j => if j = i then -1 else 0
    have ha (j) : |a j| ≤ B := by
      unfold a
      split
      · simpa using (show (1:ℤ) ≤ B by exact_mod_cast hB)
      · simp
    have hdot (z : ι → ℝ) : (fun j => (a j : ℝ)) ⬝ᵥ z = -z i := by
      simp [dotProduct,a,ite_mul]
    exact ⟨⟨(a,0),ha,by simp,by simpa only [hdot,Int.cast_zero] using neg_nonpos.mpr (hx i)⟩,
      Int.cast_zero,hdot⟩
  obtain ⟨y,hy,hyc,hker⟩ := vertex A b c x (fun r => r.property.2.2)
    (fun i => (hpos i).imp fun _ h => h.2)
  have hnn (i) : 0 ≤ y i := by
    obtain ⟨r,hb,ha⟩ := hpos i
    have ht := hy r
    rw [hb,ha] at ht
    exact neg_nonpos.mp ht
  let S := {r : R // A r ⬝ᵥ y = b r}
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨p,hp⟩ := square (fun r : S => A r.val)
    (fun d hd => hker d fun r hr => hd ⟨r,hr⟩)
  let M : Matrix ι ι ℤ := Matrix.of fun i => (p i).val.val.1
  let u : ι → ℤ := fun i => (p i).val.val.2
  have hd : M.det ≠ 0 := by
    intro h
    apply hp
    have h0 := congrArg (Int.castRingHom ℝ) h
    rw [RingHom.map_det,map_zero] at h0
    exact h0
  have hM (i j) : |M i j| ≤ B := (p i).val.property.1 j
  have he : M.map (Int.castRingHom ℝ) *ᵥ y = (Int.castRingHom ℝ) ∘ u :=
    funext fun i => (p i).property
  obtain ⟨w,hw⟩ := scale M u y hnn he
  have hn : 1 ≤ M.det.natAbs := Nat.succ_le_iff.mpr (Int.natAbs_pos.mpr hd)
  refine ⟨M.det.natAbs,w,hn,det_bound M B hM,?_,?_⟩
  · rw [hw]
    exact mul_le_mul_of_nonneg_left hyc (by positivity)
  intro a k ha hk ht
  have ht' : (fun i => (a i : ℝ)) ⬝ᵥ x ≤ k := by
    rw [dotProduct_comm]
    exact ht
  have hle : (∑ i, y i * (a i : ℝ)) ≤ k := by
    change y ⬝ᵥ (fun i => (a i : ℝ)) ≤ k
    rw [dotProduct_comm]
    exact hy ⟨(a,k),ha,hk,ht'⟩
  simp_rw [hw,mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

end CakeSmall

theorem cake_small_common_weights {m : ℕ} (B : ℕ) (hB : 1 ≤ B)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (h1 : ∑ i, v i = 1)
    (ε : ℝ) (he : 0 ≤ ε) :
    ∃ w : Fin m → ℕ, let W := ∑ i, w i
      1 ≤ W ∧ W ≤ (m+1).factorial * B^(m+1) ∧
      (∀ a : Fin m → ℤ, (∀ i, |a i| ≤ B) → (∑ i, v i * (a i : ℝ)) ≤ 1 →
        (∑ i, (w i : ℝ) * (a i : ℝ)) ≤ W) ∧
      (∀ a : Fin m → ℤ, (∀ i, |a i| ≤ B) → (∑ i, v i * (a i : ℝ)) ≤ ε →
        (∑ i, (w i : ℝ) * (a i : ℝ)) ≤ ε * W) := by
  let x : Option (Fin m) → ℝ := fun i => i.elim ε v
  have hnn : ∀ i, 0 ≤ x i := by
    rintro (_|i)
    · exact he
    exact hv i
  obtain ⟨D,u,hD,hU,hu,h⟩ := CakeSmall.retain B hB x hnn none
  let w : Fin m → ℕ := fun i => u (some i)
  have hB' : (1 : ℤ) ≤ B := by exact_mod_cast hB
  have fit (a : Fin m → ℤ) (ha : ∀ i, |a i| ≤ B) (z k : ℤ)
      (hz : |z| ≤ 1) (hk : |k| ≤ 1)
      (ht : ε * (z:ℝ) + (∑ i, v i * (a i : ℝ)) ≤ k) :
      (u none : ℝ) * (z:ℝ) + (∑ i, (w i : ℝ) * (a i : ℝ)) ≤ D * (k:ℝ) := by
    let q := fun i : Option (Fin m) => i.elim z a
    have hq : ∀ i, |q i| ≤ B := by
      rintro (_|i)
      · exact hz.trans hB'
      exact ha i
    have hr := h q k hq hk
    rw [Fintype.sum_option,Fintype.sum_option] at hr
    exact hr ht
  have hs : (∑ i, w i) = D := by
    have hl := fit (fun _ => -1) (fun _ => by simpa using hB') 0 (-1)
      (by simp) (by simp) (by simp [h1])
    have hr := fit (fun _ => 1) (fun _ => by simpa using hB') 0 1
      (by simp) (by simp) (by simp [h1])
    simp only [Int.cast_zero,Int.cast_neg,Int.cast_one,mul_zero,zero_add,mul_neg,mul_one,
      Finset.sum_neg_distrib,neg_le_neg_iff] at hl hr
    exact_mod_cast le_antisymm hr hl
  refine ⟨w,?_⟩
  dsimp only
  rw [hs]
  refine ⟨hD,by simpa using hU,?_,?_⟩
  · intro a ha ht
    simpa using fit a ha 0 1 (by simp) (by simp) (by simpa using ht)
  intro a ha ht
  have hh := fit a ha (-1) 0 (by simp) (by simp) (by
    simp only [Int.cast_neg,Int.cast_one,Int.cast_zero,mul_neg,mul_one]; linarith)
  simp only [Int.cast_neg,Int.cast_one,Int.cast_zero,mul_neg,mul_one,mul_zero] at hh
  change (u none : ℝ) ≤ D * ε at hu
  linarith
