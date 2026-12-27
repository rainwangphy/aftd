import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MinimaxSkewOptimal
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3412_skew_support_partition

Topic: combinatorics   Node: c0d1bb23b744

Provenance: helper lemma. OP-3412, arXiv:2612.14000 Question 9.2(b). The positive support method, experiment 82256.

For a real skew matrix with entries 1 or −1 off the diagonal and any nonempty finite set Y, there is exactly one support X inside Y with positive kernel weights that give every row of Y nonpositive payoff. Here Fits uses a fixed kernel witness for each positive support.
-/

namespace AltGame

theorem exists_mix {ι : Type} [Fintype ι] [Nonempty ι] (A : ι → ι → ℝ)
    (hs : ∀ i j, A i j = - A j i) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ ∀ i, (∑ j, A i j * w j) ≤ 0 := by
  classical
  obtain ⟨w, hw, hsum, hcol⟩ := Minimax.skew_optimal A hs
  refine ⟨w, hw, hsum, fun i => ?_⟩
  calc
    (∑ j, A i j * w j) = -(∑ j, w j * A j i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hs i j, neg_mul, mul_comm]
    _ ≤ 0 := neg_nonpos.mpr (hcol i)

end AltGame

namespace AltGame

theorem even_kernel {ι : Type} [Fintype ι] [DecidableEq ι] (A : ι → ι → ℝ)
    (hs : ∀ i j, A i j = - A j i) (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (he : Even (Fintype.card ι)) (w : ι → ℝ) (h : ∀ i, (∑ j, A i j * w j) = 0) :
    ∀ i, w i = 0 := by
  classical
  let B : Matrix ι ι ℤ := Matrix.of fun i j =>
    if i = j then 0 else if A i j = 1 then 1 else -1
  have hR : (Int.castRingHom ℝ).mapMatrix B = Matrix.of A := by
    ext i j
    change (B i j : ℝ) = A i j
    by_cases hij : i = j
    · subst j
      have hii : A i i = 0 := by linarith [hs i i]
      simp [B, hii]
    · rcases ha i j hij with h1 | h1 <;> norm_num [B, hij, h1]
  let J : Matrix ι ι (ZMod 2) := Matrix.of fun _ _ => 1
  have hF : (Int.castRingHom (ZMod 2)).mapMatrix B = J - 1 := by
    ext i j
    change (B i j : ZMod 2) = 1 - (1 : Matrix ι ι (ZMod 2)) i j
    by_cases hij : i = j
    · simp [B, Matrix.one_apply, hij]
    · by_cases h1 : A i j = 1 <;> simp [B, hij, h1, CharTwo.neg_eq]
  -- In the kernel modulo two every entry equals the sum of all entries.
  have hmod : (J - 1).det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
    have hc (i : ι) : v i = ∑ j, v j := by
      simpa only [Matrix.mulVec, dotProduct, J, Matrix.of_apply, one_mul] using
        congrFun hv0.symm i
    have hn : (Fintype.card ι : ZMod 2) = 0 :=
      (CharP.cast_eq_zero_iff (ZMod 2) 2 _).mpr he.two_dvd
    apply hv
    funext i
    calc
      v i = ∑ j, v j := hc i
      _ = ∑ _j : ι, (∑ k, v k) := Finset.sum_congr rfl fun j _ => hc j
      _ = 0 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn, zero_mul]
  have hB : B.det ≠ 0 := by
    intro hd
    apply hmod
    rw [← hF, ← RingHom.map_det, hd, map_zero]
  have hA : (Matrix.of A).det ≠ 0 := by
    rw [← hR, ← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hB
  have hw : (Matrix.of A).mulVec w = 0 := funext h
  exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hA hw) i

end AltGame

namespace AltGame

open Finset
variable {ι : Type}

def Kernel (A : ι → ι → ℝ) (X : Finset ι) (w : ι → ℝ) : Prop :=
  X.Nonempty ∧ (∀ i ∈ X, 0 < w i) ∧ ∀ i ∈ X, (∑ j ∈ X, A i j * w j) = 0

def Good (A : ι → ι → ℝ) (X : Finset ι) : Prop := ∃ w, Kernel A X w

noncomputable def vec (A : ι → ι → ℝ) (X : Finset ι) : ι → ℝ := by
  classical
  exact if h : Good A X then Classical.choose h else fun _ => 0

theorem vec_spec {A : ι → ι → ℝ} {X : Finset ι} (h : Good A X) :
    Kernel A X (vec A X) := by
  classical
  rw [vec, dif_pos h]
  exact Classical.choose_spec h

def Fits (A : ι → ι → ℝ) (X Y : Finset ι) : Prop :=
  Good A X ∧ X ⊆ Y ∧ ∀ i ∈ Y, (∑ j ∈ X, A i j * vec A X j) ≤ 0

end AltGame

namespace AltGame
open Finset
variable {ι : Type} [DecidableEq ι] {A : ι → ι → ℝ}

theorem even_zero (hs : ∀ i j, A i j = - A j i)
    (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (X : Finset ι) (h : Even X.card) (w : ι → ℝ)
    (hw : ∀ i ∈ X, (∑ j ∈ X, A i j * w j) = 0) :
    ∀ i ∈ X, w i = 0 := by
  have hz := even_kernel (ι := ↥X) (fun i j => A i j)
    (fun i j => hs _ _) (fun i j hij => ha _ _ fun he => hij (Subtype.ext he))
    (by simpa using h) (fun i => w i) (by
      intro i
      exact (Finset.sum_attach X (fun j => A i j * w j)).trans (hw i i.prop))
  exact fun i hi => hz ⟨i,hi⟩

theorem odd (hs : ∀ i j, A i j = - A j i)
    (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    {X : Finset ι} (h : Good A X) : ¬Even X.card := by
  rintro he
  obtain ⟨w,hx,hp,hw⟩ := h
  obtain ⟨i,hi⟩ := hx
  exact (hp i hi).ne (even_zero hs ha X he w hw i hi).symm

theorem strict (hs : ∀ i j, A i j = - A j i)
    (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    {X : Finset ι} {w : ι → ℝ} (hw : Kernel A X w) {i : ι} (hi : i ∉ X) :
    (∑ j ∈ X, A i j * w j) ≠ 0 := by
  intro h
  have he : Even (insert i X).card := by
    rw [card_insert_of_notMem hi, Nat.even_add_one]
    exact odd hs ha ⟨w,hw⟩
  let u := fun j => if j = i then (0 : ℝ) else w j
  have hu (k) (hk : k ∈ insert i X) : (∑ j ∈ insert i X, A k j * u j) = 0 := by
    rw [sum_insert hi, show u i = 0 by simp [u], mul_zero, zero_add]
    refine Eq.trans (Finset.sum_congr rfl (g := fun j => A k j * w j)
      fun j hj => by simp [u, show j ≠ i from fun he => hi (he ▸ hj)]) ?_
    rcases mem_insert.mp hk with rfl | hk'
    · exact h
    · exact hw.2.2 k hk'
  obtain ⟨j,hj⟩ := hw.1
  have hj0 := even_zero hs ha _ he u hu j (mem_insert_of_mem hj)
  rw [show u j = w j by simp [u, show j ≠ i from fun he => hi (he ▸ hj)]] at hj0
  exact (hw.2.1 j hj).ne hj0.symm

theorem transfer_to (hs : ∀ i j, A i j = - A j i)
    (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    {X : Finset ι} {w : ι → ℝ} (hw : Kernel A X w)
    {v : ι → ℝ} (hv : Kernel A X v) (i : ι) (hi : (∑ j ∈ X, A i j * w j) ≤ 0) :
    (∑ j ∈ X, A i j * v j) ≤ 0 := by
  by_contra! hp
  have hn : i ∉ X := fun hii => hp.ne (hv.2.2 i hii).symm
  let a := ∑ j ∈ X, A i j * v j
  let b := ∑ j ∈ X, A i j * w j
  let u := fun j => a * w j - b * v j
  have hu : Kernel A X u := by
    refine ⟨hw.1,fun j hj => ?_,fun k hk => ?_⟩
    · exact sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hi (hv.2.1 j hj).le).trans_lt
        (mul_pos hp (hw.2.1 j hj)))
    · simp only [u, mul_sub, mul_left_comm (A k _) a, mul_left_comm (A k _) b,
        sum_sub_distrib, ← mul_sum, hw.2.2 k hk, hv.2.2 k hk, mul_zero, sub_zero]
  apply strict hs ha hu hn
  change (∑ j ∈ X, A i j * (a * w j - b * v j)) = 0
  simp only [mul_sub, mul_left_comm (A i _) a, mul_left_comm (A i _) b,
    sum_sub_distrib, ← mul_sum]
  change a * b - b * a = 0
  ring

theorem transfer (hs : ∀ i j, A i j = - A j i)
    (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    {X : Finset ι} {w : ι → ℝ} (hw : Kernel A X w)
    (i : ι) (hi : (∑ j ∈ X, A i j * w j) ≤ 0) :
    (∑ j ∈ X, A i j * vec A X j) ≤ 0 := by
  exact transfer_to hs ha hw (vec_spec ⟨w,hw⟩) i hi
end AltGame

namespace AltGame

private theorem support_zero_rows {ι : Type} {A : ι → ι → ℝ}
    (hs : ∀ i j, A i j = - A j i) {X Z : Finset ι} {w v : ι → ℝ}
    (hw : ∀ i ∈ X, 0 < w i) (hv : ∀ j ∈ Z, 0 < v j)
    (hx : ∀ i ∈ X, (∑ j ∈ Z, A i j * v j) ≤ 0)
    (hz : ∀ j ∈ Z, (∑ i ∈ X, A j i * w i) ≤ 0) :
    ∀ i ∈ X, (∑ j ∈ Z, A i j * v j) = 0 := by
  have hle : ∀ i ∈ X, w i * (∑ j ∈ Z, A i j * v j) ≤ 0 :=
    fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi).le (hx i hi)
  have he : (∑ i ∈ X, w i * (∑ j ∈ Z, A i j * v j)) = 0 := by
    refine le_antisymm (Finset.sum_nonpos hle) ?_
    calc
      0 ≤ -(∑ j ∈ Z, v j * (∑ i ∈ X, A j i * w i)) :=
        neg_nonneg.mpr (Finset.sum_nonpos fun j hj =>
          mul_nonpos_of_nonneg_of_nonpos (hv j hj).le (hz j hj))
      _ = ∑ i ∈ X, w i * (∑ j ∈ Z, A i j * v j) := by
        simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [hs j i]
        ring
  intro i hi
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos hle).mp he i hi
  exact (mul_eq_zero.mp hzero).resolve_left (hw i hi).ne'

end AltGame

open AltGame

theorem op3412_skew_support_partition {ι : Type} [DecidableEq ι] {A : ι → ι → ℝ}
    (hs : ∀ i j, A i j = - A j i) (ha : ∀ i j, i ≠ j → A i j = 1 ∨ A i j = -1)
    (Y : Finset ι) (hy : Y.Nonempty) : ∃! X, Fits A X Y := by
  classical
  have sub : ∀ {X Z : Finset ι}, Fits A X Y → Fits A Z Y → X ⊆ Z := by
    intro X Z hX hZ
    have hw := vec_spec hX.1
    have hv := vec_spec hZ.1
    have he := support_zero_rows hs hw.2.1 hv.2.1
      (fun i hi => hZ.2.2 i (hX.2.1 hi)) (fun j hj => hX.2.2 j (hZ.2.1 hj))
    intro i hi
    by_contra hout
    exact strict hs ha hv hout (he i hi)
  let _ : Nonempty Y := hy.coe_sort
  obtain ⟨v, hv, hsum, hrow⟩ := exists_mix (fun i j : Y => A i j) (fun i j => hs i j)
  let w : ι → ℝ := fun i => if hi : i ∈ Y then v ⟨i, hi⟩ else 0
  have hw (i : Y) : w i = v i := by simp [w, i.property]
  let X := Y.filter fun i => w i ≠ 0
  have hsub : X ⊆ Y := Finset.filter_subset _ _
  have hoff : ∀ i ∈ Y, i ∉ X → w i = 0 := by
    intro i hi h
    by_contra hn
    exact h (Finset.mem_filter.mpr ⟨hi, hn⟩)
  have hX : X.Nonempty := by
    have hs1 : (∑ i ∈ X, w i) = 1 := by
      rw [Finset.sum_subset hsub hoff, ← Finset.sum_coe_sort Y w]
      simpa only [hw] using hsum
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hs1
    exact zero_ne_one hs1
  have hpos : ∀ i ∈ X, 0 < w i := by
    intro i hi
    obtain ⟨hiy, hn⟩ := Finset.mem_filter.mp hi
    have hw0 : 0 ≤ w i := (hv ⟨i, hiy⟩).trans_eq (hw ⟨i, hiy⟩).symm
    exact lt_of_le_of_ne hw0 (Ne.symm hn)
  have hle : ∀ i ∈ Y, (∑ j ∈ X, A i j * w j) ≤ 0 := by
    intro i hi
    calc
      (∑ j ∈ X, A i j * w j) = ∑ j ∈ Y, A i j * w j :=
        Finset.sum_subset hsub fun j hj hnj => by rw [hoff j hj hnj, mul_zero]
      _ ≤ 0 := by
        rw [← Finset.sum_coe_sort Y (fun j => A i j * w j)]
        simpa only [hw] using hrow ⟨i, hi⟩
  have hleX : ∀ i ∈ X, (∑ j ∈ X, A i j * w j) ≤ 0 := fun i hi => hle i (hsub hi)
  have hk : Kernel A X w := ⟨hX, hpos, support_zero_rows hs hpos hpos hleX hleX⟩
  have hf : Fits A X Y := ⟨⟨w, hk⟩, hsub, fun i hi => transfer hs ha hk i (hle i hi)⟩
  exact ⟨X, hf, fun Z hz => Finset.Subset.antisymm (sub hz hf) (sub hf hz)⟩
