import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveOdd
import AFTD.Kb.Tcs.OaThreeFiveOddFactorFamily
import AFTD.Kb.Tcs.OaThreeFiveTernaryScaling
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix
import AFTD.Kb.Tcs.OaThreeFiveThreeBatches
import AFTD.Kb.Tcs.OaThreeFiveSmallOverlapFamilies
import AFTD.Kb.GameTheoryEconomics.Endpoints

/-!
# oa_three_five_five_batches

Topic: combinatorics   Node: e2f180e56a6d

Provenance: original. Related work: OP-4505. Extension of oa_three_five_three_batches via experiments 91666, 91684, 91686, 91693, 91719, 91729, 91767, 91811 and 91842. Compare https://arxiv.org/pdf/2612.40199 Sections 2–4 and Appendix A, https://doi.org/10.1016/j.jcta.2024.105864 Theorems 1.5–1.6. Uses the odd-order difference construction from has_index_one_oa_three_five_odd. No numerical threshold is part of this theorem.

Let a and y be odd, with a equal to one or at least seven, y at least seven, and every maximal prime power factor of either at least seven. For r ≤ a put m = r(y−1)+a−1. For any odd w ≥ 5 with 5m/2 ≤ w ≤ 5m and w ≤ 5ry, and any odd g ≥ 5w with three not dividing g or nine dividing g, there is an index-one orthogonal array of strength three and degree five on 11ayg+w symbols.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace OElarge

private abbrev Col := Fin 5
private abbrev Letter := ZMod 11
private abbrev Tag (h : ℕ) := Fin (11 + 3*h)
private abbrev Input (h : ℕ) := Tag h × Letter × Letter

private def slope : Col → Letter := ![0,1,2,3,4]

private lemma distinct : ∀ i j : Col, i ≠ j → slope i ≠ slope j := by
  decide +kernel

-- The first 11−2h tags are ordinary. Each of the five remaining
-- blocks of h tags has a hole in its designated column.
private def hole (h : ℕ) (s : Tag h) (i : Col) : Option (Fin h) :=
  let start := 11 - 2*h + i.val*h
  if p : start ≤ s.val ∧ s.val < start + h then
    some ⟨s.val - start, by omega⟩
  else none

private lemma one_col (h : ℕ) (hh : h = 4 ∨ h = 5) :
    ∀ s : Tag h, ∀ i : Col, hole h s i ≠ none →
      ∀ j : Col, hole h s j ≠ none → i = j := by
  rcases hh with rfl | rfl <;> decide +kernel

private lemma one_tag (h : ℕ) (hh : h = 4 ∨ h = 5) :
    ∀ s : Tag h, ∀ i : Col, hole h s i ≠ none →
      ∀ t : Tag h, hole h s i = hole h t i → s = t := by
  rcases hh with rfl | rfl <;> decide +kernel

-- Translation representatives of experiment 91666.
private def base4 : Tag 4 → Col → Letter :=
  ![![0,0,0,0,0], ![0,0,1,5,8], ![0,0,10,6,3], ![0,0,0,2,7],
    ![0,0,0,9,4], ![0,0,0,5,3], ![0,0,0,6,8], ![0,0,0,1,4],
    ![0,0,0,10,7], ![0,0,0,4,2], ![0,0,0,7,9], ![0,0,0,2,1],
    ![0,0,0,9,10], ![0,0,0,3,7], ![0,0,0,8,4], ![0,0,2,0,5],
    ![0,0,9,0,6], ![0,0,5,0,2], ![0,0,6,0,9], ![0,0,3,7,0],
    ![0,0,8,4,0], ![0,0,4,1,0], ![0,0,7,10,0]]

private def base5 : Tag 5 → Col → Letter :=
  ![![0,0,0,0,0], ![0,0,0,3,4], ![0,0,0,9,1], ![0,0,0,1,5],
    ![0,0,0,4,9], ![0,0,0,5,3], ![0,0,0,2,6], ![0,0,0,6,7],
    ![0,0,0,8,2], ![0,0,0,10,8], ![0,0,0,7,10], ![0,0,0,10,10],
    ![0,0,0,8,8], ![0,0,0,7,7], ![0,0,0,6,6], ![0,0,0,2,2],
    ![0,0,9,0,1], ![0,0,5,0,3], ![0,0,3,0,4], ![0,0,1,0,5],
    ![0,0,4,0,9], ![0,0,2,1,0], ![0,0,6,3,0], ![0,0,8,4,0],
    ![0,0,10,5,0], ![0,0,7,9,0]]

-- The determinant removes the two translation parameters.
private def det3 (i j k : Col) (x y z : Letter) : Letter :=
  (slope j - slope k)*x + (slope k - slope i)*y + (slope i - slope j)*z

private def index (z : Letter) : Fin 11 := ⟨z.val, z.val_lt⟩

-- Experiment 91684 gives one inverse table for each triple in increasing order.
private def lookup4 (i j k : Col) : Fin 11 → Tag 4 :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => ![0, 2, 16, 20, 22, 18, 17, 21, 19, 15, 1]
  | 0, 1, 3 => ![0, 22, 12, 14, 19, 2, 1, 20, 13, 11, 21]
  | 0, 1, 4 => ![0, 12, 18, 1, 13, 16, 15, 14, 2, 17, 11]
  | 0, 2, 3 => ![0, 22, 8, 9, 1, 20, 19, 2, 10, 7, 21]
  | 0, 2, 4 => ![0, 2, 16, 7, 10, 17, 18, 9, 8, 15, 1]
  | 0, 3, 4 => ![0, 10, 13, 7, 2, 11, 12, 1, 8, 14, 9]
  | 1, 2, 3 => ![0, 20, 4, 2, 22, 6, 5, 21, 1, 3, 19]
  | 1, 2, 4 => ![0, 15, 17, 6, 3, 2, 1, 4, 5, 18, 16]
  | 1, 3, 4 => ![0, 2, 6, 3, 11, 14, 13, 12, 4, 5, 1]
  | 2, 3, 4 => ![0, 1, 8, 4, 6, 10, 9, 5, 3, 7, 2]
  | _, _, _ => fun _ => 0

private def lookup5 (i j k : Col) : Fin 11 → Tag 5 :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => ![0, 24, 16, 23, 25, 22, 17, 20, 18, 21, 19]
  | 0, 1, 3 => ![0, 11, 25, 12, 13, 14, 24, 23, 22, 15, 21]
  | 0, 1, 4 => ![0, 11, 20, 12, 13, 14, 19, 18, 17, 15, 16]
  | 0, 2, 3 => ![0, 22, 9, 25, 21, 23, 8, 6, 10, 24, 7]
  | 0, 2, 4 => ![0, 16, 10, 17, 18, 19, 9, 8, 7, 20, 6]
  | 0, 3, 4 => ![0, 6, 15, 7, 8, 9, 14, 13, 12, 10, 11]
  | 1, 2, 3 => ![0, 23, 2, 21, 24, 25, 5, 4, 1, 22, 3]
  | 1, 2, 4 => ![0, 17, 4, 20, 16, 18, 3, 1, 5, 19, 2]
  | 1, 3, 4 => ![0, 1, 15, 2, 3, 4, 14, 13, 12, 5, 11]
  | 2, 3, 4 => ![0, 9, 1, 8, 10, 7, 2, 5, 3, 6, 4]
  | _, _, _ => fun _ => 0

private def checked (h : ℕ) (A : Tag h → Col → Letter)
    (L : Col → Col → Col → Fin 11 → Tag h) : Prop :=
  ∀ i j k : Col, i < j → j < k → ∀ s : Tag h,
    hole h s i = none → hole h s j = none → hole h s k = none →
      L i j k (index (det3 i j k (A s i) (A s j) (A s k))) = s

-- Only the eleven representatives without a visible hole in each triple
-- require a determinant check.
private lemma check4 : checked 4 base4 lookup4 := by
  unfold checked
  decide +kernel

private lemma check5 : checked 5 base5 lookup5 := by
  unfold checked
  decide +kernel

variable {h : ℕ}

private def value (A : Tag h → Col → Letter) (u : Input h) (i : Col) :=
  A u.1 i + (u.2.1 + slope i * u.2.2)

private def row (A : Tag h → Col → Letter) (u : Input h) (i : Col) : Letter ⊕ Fin h :=
  match hole h u.1 i with
  | none => .inl (value A u i)
  | some x => .inr x

private def mark : Letter ⊕ Fin h → Option (Fin h)
  | .inl _ => none
  | .inr x => some x

private lemma mark_row (A : Tag h → Col → Letter) (u : Input h) (i : Col) :
    mark (row A u i) = hole h u.1 i := by
  unfold row
  cases hole h u.1 i <;> rfl

private lemma marks {A : Tag h → Col → Letter} {u v : Input h} {i : Col}
    (eq : row A u i = row A v i) : hole h u.1 i = hole h v.1 i := by
  rw [← mark_row A u i, ← mark_row A v i, eq]

private lemma plain {A : Tag h → Col → Letter} {u v : Input h} {i : Col}
    (eq : row A u i = row A v i) (hu : hole h u.1 i = none) :
    value A u i = value A v i := by
  have hv := (marks eq).symm.trans hu
  simpa only [row, hu, hv, Sum.inl.injEq] using eq

private lemma tag_of_plain {A : Tag h → Col → Letter}
    {L : Col → Col → Col → Fin 11 → Tag h} (ok : checked h A L)
    {i j k : Col} (ij : i < j) (jk : j < k)
    (u : Input h) (pi : hole h u.1 i = none) (pj : hole h u.1 j = none)
    (pk : hole h u.1 k = none) :
    L i j k (index (det3 i j k (value A u i) (value A u j) (value A u k))) = u.1 := by
  have cancel : det3 i j k (value A u i) (value A u j) (value A u k) =
      det3 i j k (A u.1 i) (A u.1 j) (A u.1 k) := by
    unfold det3 value
    ring
  rw [cancel]
  exact ok i j k ij jk u.1 pi pj pk

-- Once the tag is known, two ordinary letters recover the two parameters.
private lemma pair {A : Tag h → Col → Letter} {i j : Col} (ij : i < j) {u v : Input h}
    (hs : u.1 = v.1) (hi : row A u i = row A v i) (hj : row A u j = row A v j)
    (pi : hole h u.1 i = none) (pj : hole h u.1 j = none) : u = v := by
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have diff {l : Col} (eq : row A u l = row A v l) (p : hole h u.1 l = none) :
      u.2.1 + slope l * u.2.2 = v.2.1 + slope l * v.2.2 := by
    have a := plain eq p
    unfold value at a
    rw [hs] at a
    exact add_left_cancel a
  have a := diff hi pi
  have b := diff hj pj
  have e : u.2.2 = v.2.2 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (distinct i j ij.ne))
    linear_combination a - b
  rw [e] at a
  exact Prod.ext hs (Prod.ext (add_right_cancel a) e)

private lemma ordered (hh : h = 4 ∨ h = 5) {A : Tag h → Col → Letter}
    {L : Col → Col → Col → Fin 11 → Tag h} (ok : checked h A L)
    {i j k : Col} (ij : i < j) (jk : j < k) (u v : Input h)
    (hi : row A u i = row A v i) (hj : row A u j = row A v j) (hk : row A u k = row A v k) :
    u = v := by
  have avoid {l m : Col} (p : hole h u.1 l ≠ none) (lm : l ≠ m) :
      hole h u.1 m = none := by
    by_contra q
    exact lm (one_col h hh _ _ p _ q)
  by_cases pi : hole h u.1 i = none
  · by_cases pj : hole h u.1 j = none
    · by_cases pk : hole h u.1 k = none
      · have hs : u.1 = v.1 := by
          have a := tag_of_plain ok ij jk u pi pj pk
          rw [plain hi pi, plain hj pj, plain hk pk] at a
          exact a.symm.trans (tag_of_plain ok ij jk v ((marks hi).symm.trans pi)
            ((marks hj).symm.trans pj) ((marks hk).symm.trans pk))
        exact pair ij hs hi hj pi pj
      · exact pair ij (one_tag h hh _ _ pk _ (marks hk)) hi hj pi pj
    · exact pair (lt_trans ij jk) (one_tag h hh _ _ pj _ (marks hj)) hi hk pi (avoid pj jk.ne)
  · exact pair jk (one_tag h hh _ _ pi _ (marks hi)) hj hk (avoid pi ij.ne)
      (avoid pi (lt_trans ij jk).ne)

private lemma separate (hh : h = 4 ∨ h = 5) {A : Tag h → Col → Letter}
    {L : Col → Col → Col → Fin 11 → Tag h} (ok : checked h A L) :
    OAternary.separates (row A) := by
  intro i j k nij nik njk u v hi hj hk
  rcases lt_or_gt_of_ne nij with ij | ji
  · rcases lt_or_gt_of_ne njk with jk | kj
    · exact ordered hh ok ij jk u v hi hj hk
    rcases lt_or_gt_of_ne nik with ik | ki
    · exact ordered hh ok ik kj u v hi hk hj
    · exact ordered hh ok ki ij u v hk hi hj
  · rcases lt_or_gt_of_ne nik with ik | ki
    · exact ordered hh ok ji ik u v hj hi hk
    rcases lt_or_gt_of_ne njk with jk | kj
    · exact ordered hh ok jk ki u v hj hk hi
    · exact ordered hh ok kj ji u v hk hj hi

private lemma single (hh : h = 4 ∨ h = 5) (A : Tag h → Col → Letter) :
    ∀ u i j x y, row A u i = Sum.inr x → row A u j = Sum.inr y → i = j := by
  intro u i j x y hi hj
  have vis {l : Col} {z : Fin h} (e : row A u l = Sum.inr z) : hole h u.1 l ≠ none := by
    rw [← mark_row A u l, e]
    simp [mark]
  exact one_col h hh u.1 i (vis hi) j (vis hj)

end OElarge

open OElarge in
theorem oa_eleven_more_stars : ∀ h : ℕ, h = 4 ∨ h = 5 →
    ∃ (D : Type) (inst : Fintype D), letI := inst;
      Fintype.card D = 11^3 + 3*h*11^2 ∧
      ∃ R : D → Fin 5 → ZMod 11 ⊕ Fin h, OAternary.separates R ∧
        (∀ d i j x y, R d i = Sum.inr x → R d j = Sum.inr y → i = j) := by
  intro h hh
  refine ⟨Input h, inferInstance, ?_, ?_⟩
  · simp only [Input, Tag, Letter, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  · rcases hh with rfl | rfl
    · exact ⟨row base4, separate (.inl rfl) check4, single (.inl rfl) base4⟩
    · exact ⟨row base5, separate (.inr rfl) check5, single (.inr rfl) base5⟩

namespace OAcross
open Finset

-- On adjoining b there is at most one forbidden shift per old point per column.
lemma avoid_four {H : Type} [AddCommGroup H] [Fintype H]
    (v : Fin 4 → H → H) (P : Finset H) (hp : 4*(P.card-1) < Fintype.card H) :
    ∃ a : H → H, ∀ i, Set.InjOn (fun b => a b + v i b) ↑P := by
  classical
  revert hp
  induction P using Finset.induction_on with
  | empty =>
    intro _
    refine ⟨fun _ => 0, ?_⟩
    intro i x hx
    simp at hx
  | @insert b P hb ih =>
    intro hp
    rw [card_insert_of_notMem hb, Nat.add_sub_cancel] at hp
    obtain ⟨a, ha⟩ := ih (by omega)
    let bad (p : Fin 4 × H) := a p.2 + v p.1 p.2 - v p.1 b
    have small : ((univ ×ˢ P).image bad).card < (univ : Finset H).card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_product, card_univ, Fintype.card_fin, card_univ]
      exact hp
    obtain ⟨c, _, hc⟩ := exists_mem_notMem_of_card_lt_card small
    let f (x : H) := if x = b then c else a x
    have old (x : H) (hx : x ∈ P) : f x = a x :=
      if_neg (show x ≠ b from fun e => hb (e ▸ hx))
    have new₀ : f b = c := if_pos rfl
    refine ⟨f, ?_⟩
    intro i
    have sep (x : H) (hx : x ∈ P) : f b + v i b ≠ f x + v i x := by
      rw [new₀, old x hx]
      intro h
      apply hc
      exact mem_image.mpr ⟨(i, x), mem_product.mpr ⟨mem_univ i, hx⟩,
        (eq_sub_iff_add_eq.mpr h).symm⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hx0
    · rcases mem_insert.mp hy with rfl | hy0
      · rfl
      · exact (sep y hy0 hxy).elim
    · rcases mem_insert.mp hy with rfl | hy0
      · exact (sep x hx0 hxy.symm).elim
      · change f x + v i x = f y + v i y at hxy
        rw [old x hx0, old y hy0] at hxy
        exact ha i hx0 hy0 hxy

end OAcross

namespace OAcross
open Finset

-- Consecutive intervals with endpoints floor(j*n/5) give five batches.
lemma partition5 {H : Type} [Fintype H] {y k : ℕ}
    (low : 5*(y-1) ≤ 2*Fintype.card H) (high : Fintype.card H ≤ 5*(y-1))
    (hw : 0 < Fintype.card H) (hk : Fintype.card H ≤ 5*k) :
    ∃ P : Fin 5 → Finset H, (∀ a, ∃! j, a ∈ P j) ∧
      (∀ j, (P j).card ≤ k ∧ (P j).card + 2*(y-1) ≤ Fintype.card H ∧
        Fintype.card H ≤ (P j).card + 4*(y-1) ∧
        4*((P j).card-1) < Fintype.card H) := by
  classical
  let e := Fintype.equivFin H
  let rank (a : H) := (e a).val
  let cut (j : ℕ) := j * Fintype.card H / 5
  have mono : Monotone cut := by
    intro i j hij
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ hij)
  have last : cut 5 = Fintype.card H := by unfold cut; omega
  let P (j : Fin 5) := univ.filter fun a : H =>
    cut j.val ≤ rank a ∧ rank a < cut (j.val+1)
  have mem (a : H) (j : Fin 5) :
      a ∈ P j ↔ cut j.val ≤ rank a ∧ rank a < cut (j.val+1) := by
    simp [P]
  refine ⟨P, ?_, ?_⟩
  · intro a
    have first : cut 0 ≤ rank a := by simp [cut]
    have final : rank a < cut 5 := by rw [last]; exact (e a).isLt
    obtain ⟨j, hj⟩ : ∃ j : Fin 5, cut j.val ≤ rank a ∧ rank a < cut (j.val+1) := by
      by_cases h1 : rank a < cut 1
      · exact ⟨0, first, h1⟩
      by_cases h2 : rank a < cut 2
      · exact ⟨1, le_of_not_gt h1, h2⟩
      by_cases h3 : rank a < cut 3
      · exact ⟨2, le_of_not_gt h2, h3⟩
      by_cases h4 : rank a < cut 4
      · exact ⟨3, le_of_not_gt h3, h4⟩
      exact ⟨4, le_of_not_gt h4, final⟩
    refine ⟨j, (mem a j).mpr hj, ?_⟩
    intro k hk
    have h := (mem a k).mp hk
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt lt)).trans hj.1)) h.2
    · exact (not_lt_of_ge ((mono (Nat.succ_le_of_lt gt)).trans h.1)) hj.2
  · intro j
    have inj : Function.Injective rank := by
      intro a b hab
      exact e.injective (Fin.ext hab)
    have image_eq : (P j).image rank = Ico (cut j.val) (cut (j.val+1)) := by
      ext x
      rw [mem_image, mem_Ico]
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact (mem a j).mp ha
      · intro hx
        have lt : x < Fintype.card H := by
          rw [← last]
          exact lt_of_lt_of_le hx.2 (mono j.isLt)
        let d : Fin (Fintype.card H) := ⟨x,lt⟩
        have hr : rank (e.symm d) = x := by simp [rank, d]
        refine ⟨e.symm d, (mem _ j).mpr ?_, hr⟩
        rw [hr]
        exact hx
    rw [← card_image_of_injective (P j) inj, image_eq, Nat.card_Ico]
    unfold cut
    rw [Nat.add_mul, one_mul]
    omega

end OAcross

namespace OAcross
open scoped Classical
noncomputable section

lemma good_odd {n : ℕ} (hn : 5 ≤ n) (ho : Odd n) : OAadditive.Good n := by
  obtain ⟨a,k,h,h₂,hk,co⟩ := OAweave.split_odd hn ho
  by_cases one : a = 1
  · rw [one,pow_one] at h
    rw [h]
    exact OAOdd.good (by omega) co
  rw [h]
  by_cases z : a = 0
  · simpa [z] using OAadditive.rest k h₂ hk
  exact OAadditive.mul (OAadditive.primePower 3 a Nat.prime_three
    (le_trans (by decide : 4 ≤ 3^2) (Nat.pow_le_pow_right (by decide) (by omega))))
    (OAadditive.rest k h₂ hk)

variable {H : Type} [AddCommGroup H] [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
lemma diff4 (B C : H → H)
    (b : ∀ i j, B i = B j → i = j) (c : ∀ i j, C i = C j → i = j)
    (x : ∀ i j, C i - i = C j - j → i = j)
    (y : ∀ i j, C i - B i = C j - B j → i = j)
    (z : ∀ i j, C i - i - B i = C j - j - B j → i = j) :
    ∃ v : Fin 4 → H → H, ∀ i j, i ≠ j → Function.Injective (fun a => v i a - v j a) := by
  let v : Fin 4 → H → H := ![fun _ => 0,id,C,fun a => C a - B a]
  have ordered (i j : Fin 4) (ij : i < j) :
      Function.Injective (fun a => v j a - v i a) := by
    intro a d e
    fin_cases i <;> fin_cases j <;> try (exfalso; revert ij; decide)
    · change a - 0 = d - 0 at e
      simpa only [sub_zero] using e
    · apply c
      change C a - 0 = C d - 0 at e
      simpa only [sub_zero] using e
    · apply y
      change C a - B a - 0 = C d - B d - 0 at e
      simpa only [sub_zero] using e
    · exact x _ _ e
    · change C a - B a - a = C d - B d - d at e
      apply z
      rw [sub_right_comm,sub_right_comm (C d)]
      exact e
    · change C a - B a - C a = C d - B d - C d at e
      rw [sub_right_comm,sub_right_comm (C d),sub_self,sub_self] at e
      exact b _ _ (by simpa using e)
  refine ⟨v,fun i j h => ?_⟩
  rcases lt_or_gt_of_ne h with l|l
  · intro a d e
    apply ordered i j l
    change v i a - v j a = v i d - v j d at e
    change v j a - v i a = v j d - v i d
    simpa only [neg_sub] using congrArg Neg.neg e
  exact ordered j i l

-- Develop each partial transversal by all additive translations.
lemma balance (v : Fin 4 → H → H)
    (iv : ∀ i j, i ≠ j → Function.Injective (fun a => v i a - v j a))
    (P : Fin 5 → Finset H) (part : ∀ b, ∃! j, b ∈ P j)
    (hp : ∀ j, 4*((P j).card-1) < Fintype.card H) :
    ∃ (E : (H × Fin 5) → I → H ≃ H) (Q : H × Fin 5 → Finset H),
      schedule E Q ∧ ∀ l, (Q l).card = (P l.2).card := by
  let u (d : H × H) : I → H := Fin.cases d.1 (fun i => d.2 + v i d.1)
  have pair (i j : I) (ij : i ≠ j) (a b : H) : ∃! d, u d i = a ∧ u d j = b := by
    let f (d : H × H) := (u d i, u d j)
    suffices h : Function.Bijective f by
      simpa only [f,Prod.mk.injEq] using h.existsUnique (a,b)
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro d e he
    obtain ⟨hi,hj⟩ := Prod.mk.inj he
    change u d i = u e i at hi
    change u d j = u e j at hj
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact False.elim (ij rfl)
    · rename_i j
      change d.1 = e.1 at hi
      change d.2 + v j d.1 = e.2 + v j e.1 at hj
      rw [hi] at hj
      exact Prod.ext hi (add_right_cancel hj)
    · rename_i i
      change d.1 = e.1 at hj
      change d.2 + v i d.1 = e.2 + v i e.1 at hi
      rw [hj] at hi
      exact Prod.ext hj (add_right_cancel hi)
    · rename_i i j
      change d.2 + v i d.1 = e.2 + v i e.1 at hi
      change d.2 + v j d.1 = e.2 + v j e.1 at hj
      have h : d.1 = e.1 := by
        apply iv i j (fun eq => ij (congrArg Fin.succ eq))
        simpa only [add_sub_add_left_eq_sub] using congrArg₂ (· - ·) hi hj
      rw [h] at hi
      exact Prod.ext h (add_right_cancel hi)
  choose a ha using fun j => avoid_four v (P j) (hp j)
  let emb (l : H × Fin 5) : H ↪ H × H :=
    ⟨fun b => (b,l.1 + a l.2 b),fun _ _ e => congrArg Prod.fst e⟩
  let D (l : H × Fin 5) := (P l.2).map (emb l)
  have cover (d : H × H) : ∃! l, d ∈ D l := by
    obtain ⟨j,hj,uj⟩ := part d.1
    refine ⟨(d.2 - a j d.1,j), Finset.mem_map.mpr ⟨d.1,hj,Prod.ext rfl
      (sub_add_cancel d.2 (a j d.1))⟩, ?_⟩
    rintro ⟨s,k⟩ h
    obtain ⟨b,hb,he⟩ := Finset.mem_map.mp h
    change (b,s + a k b) = d at he
    subst d
    have eq : k = j := uj k hb
    subst k
    exact Prod.ext (add_sub_cancel_right s (a j b)).symm rfl
  have inj (l : H × Fin 5) (i : I) : Set.InjOn (fun d => u d i) ↑(D l) := by
    intro d hd e he eq
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hd
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp he
    apply congrArg (emb l)
    cases i using Fin.cases
    · exact eq
    · rename_i i
      change l.1 + a l.2 x + v i x = l.1 + a l.2 z + v i z at eq
      rw [add_assoc,add_assoc] at eq
      exact ha l.2 i hx hz (add_left_cancel eq)
  obtain ⟨E,Q,h,c⟩ := schedule_of_words (B := D) (u := u) pair cover inj
  exact ⟨E,Q,h,fun l => (c l).trans (Finset.card_map _)⟩

end
end OAcross

namespace OAcross
open scoped Classical
noncomputable section

-- The second set of columns may be read using a different axis
-- on the first factor of the coefficient ring.
def splice {A B : Type} (x y : A × B) : A × B := (x.1,y.2)

variable {A B : Type} [Fintype A] [Fintype B] [CommRing A] [CommRing B]

lemma positions (T : Finset A) {m : ℕ}
    (hm : m = T.card*(Fintype.card B-1)+(Fintype.card A-1)) :
    ∃ (U : (↥T × B) ↪ A × B) (Z : A × B → A × B → Option (Fin m)),
      (∀ i z, Z (U i) z = none ↔ z = 0) ∧
      ∀ j, (∃ p, ∀ x z, Z x z = some j ↔ z = p) ∨
        (∃ p, ∀ x z, Z x z = some j ↔ splice x z = p) := by
  classical
  have az : Fintype.card {a : A // a ≠ 0} = Fintype.card A - 1 :=
    (Fintype.card_subtype_compl (fun a : A => a = 0)).trans (by rw [Fintype.card_subtype_eq])
  have bz : Fintype.card {b : B // b ≠ 0} = Fintype.card B - 1 :=
    (Fintype.card_subtype_compl (fun b : B => b = 0)).trans (by rw [Fintype.card_subtype_eq])
  let e : ((↥T × {b : B // b ≠ 0}) ⊕ {a : A // a ≠ 0}) ≃ Fin m := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,
      az,bz,hm])
  let Z (x z : A × B) : Option (Fin m) :=
    if b : z.2 ≠ 0 then
      if h : x.1 ∈ T then some (e (.inl (⟨x.1,h⟩,⟨z.2,b⟩))) else none
    else if a : z.1 ≠ 0 then some (e (.inr ⟨z.1,a⟩)) else none
  let U : (↥T × B) ↪ A × B := ⟨fun p => (p.1.val,p.2), by
    rintro ⟨a,b⟩ ⟨a',b'⟩ h
    change (a.val,b) = (a'.val,b') at h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h₁) h₂⟩
  refine ⟨U,Z,?_,?_⟩
  · rintro ⟨a,b⟩ ⟨u,v⟩
    change Z (a.val,b) (u,v) = none ↔ (u,v) = 0
    by_cases hv : v = 0 <;> by_cases hu : u = 0 <;>
      simp [Z,a.property,hv,hu,Prod.ext_iff]
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  rcases i with ⟨t,v⟩|u
  · refine Or.inr ⟨(t.val,v.val),fun x z => ?_⟩
    by_cases b : z.2 ≠ 0
    · by_cases h : x.1 ∈ T
      · simp [Z,b,h,splice,Subtype.ext_iff]
      have ne : x.1 ≠ t.val := fun he => h (he.symm ▸ t.property)
      simp [Z,b,h,splice,ne]
    have ne : z.2 ≠ v.val := fun he => v.property (he ▸ not_ne_iff.mp b)
    simp only [Z,dif_neg b]
    split <;> simp [splice,ne]
  · refine Or.inl ⟨(u.val,0),fun x z => ?_⟩
    by_cases b : z.2 ≠ 0
    · by_cases h : x.1 ∈ T <;> simp [Z,h,b,Prod.ext_iff]
    simp only [Z,dif_neg b]
    by_cases a : z.1 ≠ 0
    · rw [dif_pos a]
      simp [Prod.ext_iff,Subtype.ext_iff,not_ne_iff.mp b]
    have ne : z.1 ≠ u.val := fun he => u.property (he ▸ not_ne_iff.mp a)
    rw [dif_neg a]
    simp [Prod.ext_iff,ne]

end
end OAcross

namespace OAcross
noncomputable section
variable {A B D E : Type}

private lemma together {P : D → Prop} {Q : E → Prop} {R : D × E → Prop}
    (p : ∃! d, P d) (q : ∃! e, Q e) (h : ∀ u, R u ↔ P u.1 ∧ Q u.2) :
    ∃! u, R u := by
  obtain ⟨d,hd,ud⟩ := p
  obtain ⟨e,he,ue⟩ := q
  exact ⟨(d,e),(h _).mpr ⟨hd,he⟩,fun v hv =>
    Prod.ext (ud _ ((h _).mp hv).1) (ue _ ((h _).mp hv).2)⟩

lemma axes [Fintype A] [Fintype B] [CommRing A] [CommRing B]
    (s : I → A) (su : ∀ i, IsUnit (s i)) (st : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (t : I → B) (tu : ∀ i, IsUnit (t i)) (tt : ∀ i j, i ≠ j → IsUnit (t i - t j)) :
    ∃ (D : Type) (u : D → I → A × B) (X Y : D → A × B), all3 u ∧
      (∀ j k, j ≠ k → ∀ p x y, ∃! d, X d = p ∧ u d j = x ∧ u d k = y) ∧
      (∀ j k, j ≠ k → ∀ p x y, ∃! d, Y d = p ∧ u d j = x ∧ u d k = y) ∧
      (∀ j k, j ≠ k → ∀ p x y, ∃! d, splice (X d) (Y d) = p ∧ u d j = x ∧ u d k = y) ∧
      (∀ k, ∀ p : (A × B) × (A × B), ∀ z, ∃! d, (X d,Y d) = p ∧ u d k = z) := by
  obtain ⟨u,h,a,b,c⟩ := oa_cross_projection s su st
  obtain ⟨v,h',a',b',c'⟩ := oa_cross_projection t tu tt
  let M := (A × A × A) × (B × B × B)
  let r (d : M) (i : I) := (u d.1 i,v d.2 i)
  let X (d : M) := (d.1.1,d.2.1)
  let Y (d : M) := (d.1.2.1,d.2.2.1)
  refine ⟨M,r,X,Y,?_,?_,?_,?_,?_⟩
  · intro i j k ij ik jk x y z
    refine together (h i j k ij ik jk x.1 y.1 z.1) (h' i j k ij ik jk x.2 y.2 z.2) ?_
    intro d
    simp only [at3,r,Prod.ext_iff]
    tauto
  · intro j k jk p x y
    refine together (a j k jk p.1 x.1 y.1) (a' j k jk p.2 x.2 y.2) ?_
    intro d
    simp only [X,r,Prod.ext_iff]
    tauto
  · intro j k jk p x y
    refine together (b j k jk p.1 x.1 y.1) (b' j k jk p.2 x.2 y.2) ?_
    intro d
    simp only [Y,r,Prod.ext_iff]
    tauto
  · intro j k jk p x y
    refine together (a j k jk p.1 x.1 y.1) (b' j k jk p.2 x.2 y.2) ?_
    intro d
    simp only [X,Y,splice,r,Prod.ext_iff]
    tauto
  intro k p z
  refine together (c k (p.1.1,p.2.1) z.1) (c' k (p.1.2,p.2.2) z.2) ?_
  intro d
  simp only [X,Y,r,Prod.ext_iff]
  tauto

end
end OAcross

namespace OAcross
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 900000

-- Distribute the labels of A cyclically over m columns.
private lemma circles {A : Type} [Fintype A] {m k : ℕ} (hm : 0 < m)
    (low : 2*m ≤ Fintype.card A) (high : Fintype.card A ≤ k*m) :
    ∃ c : A → Fin m, ∀ j, 2 ≤ (univ.filter fun a => c a = j).card ∧
      (univ.filter fun a => c a = j).card ≤ k := by
  let e := Fintype.equivFin A
  let c (a : A) : Fin m := ⟨(e a).val % m, Nat.mod_lt _ hm⟩
  let t (a : A) : Fin k := ⟨(e a).val / m, (Nat.div_lt_iff_lt_mul hm).mpr
    (lt_of_lt_of_le (e a).isLt high)⟩
  refine ⟨c,fun j => ⟨?_,?_⟩⟩
  · let a : Fin (Fintype.card A) := ⟨j.val,by omega⟩
    let b : Fin (Fintype.card A) := ⟨j.val+m,by omega⟩
    have ne : e.symm a ≠ e.symm b := by
      intro h
      have hh := congrArg Fin.val (e.symm.injective h)
      change j.val = j.val + m at hh
      omega
    have ha : c (e.symm a) = j := by
      apply Fin.ext
      simp [c,a,Nat.mod_eq_of_lt j.isLt]
    have hb : c (e.symm b) = j := by
      apply Fin.ext
      simp [c,b,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
    have sub : ({e.symm a,e.symm b} : Finset A) ⊆ univ.filter fun x => c x = j := by
      simp [insert_subset_iff,ha,hb]
    simpa [ne] using card_le_card sub
  · have inj : Set.InjOn t ↑(univ.filter fun a => c a = j) := by
      intro a ha b hb eq
      have eq1 := congrArg Fin.val (((mem_filter.mp ha).2).trans (mem_filter.mp hb).2.symm)
      have eq2 := congrArg Fin.val eq
      change (e a).val % m = (e b).val % m at eq1
      change (e a).val / m = (e b).val / m at eq2
      apply e.injective
      apply Fin.ext
      exact (Nat.mod_add_div (e a).val m).symm.trans
        (by rw [eq1,eq2,Nat.mod_add_div])
    simpa using card_le_card_of_injOn (s := univ.filter fun a => c a = j)
      (t := (univ : Finset (Fin k))) t (fun _ _ => mem_univ _) inj

variable {Y H : Type} [Fintype H] [DecidableEq H]

-- Active labels index distinct rows. The remaining labels occupy
-- the chosen sections at least twice and at most four times each
-- (five times in the absence of active labels).
private lemma wide_grid {X : Type} [Fintype X] [Zero Y] {m : ℕ}
    (U : X ↪ Y) (Z : Y → Y → Option (Fin m)) (L : Y → Y → Y)
    (alone : ∀ i z, Z (U i) z = none ↔ z = 0)
    (form : ∀ j, (∃ p, ∀ x z, Z x z = some j ↔ z = p) ∨
      (∃ p, ∀ x z, Z x z = some j ↔ L x z = p))
    (hm : 0 < m) (P : Finset H) (hp : P.card ≤ Fintype.card X)
    (low : P.card + 2*m ≤ Fintype.card H)
    (high : Fintype.card H ≤ P.card + 4*m ∨ P.card = 0 ∧ Fintype.card H ≤ 5*m) :
    ∃ S : Y → Y → Finset H, (∀ a b, (S a b).card ≤ 5) ∧
      (∀ h, (∃ x, ∀ a b, h ∈ S a b ↔ a = x) ∨ (∃ y, ∀ a b, h ∈ S a b ↔ b = y) ∨
        (∃ z, ∀ a b, h ∈ S a b ↔ L a b = z)) ∧
      (∀ h, if h ∈ P then ∃! p : Y × Y, S p.1 p.2 = {h} else ∀ a b, S a b ≠ {h}) := by
  classical
  let A := {h : H // h ∈ P}
  let B := {h : H // h ∉ P}
  let k := if P.card = 0 then 5 else 4
  have ca : Fintype.card A = P.card := Fintype.card_coe P
  have cb : Fintype.card B = Fintype.card H - P.card := by
    exact (Fintype.card_subtype_compl (fun h => h ∈ P)).trans (congrArg (Fintype.card H - ·) ca)
  obtain ⟨f'⟩ : Nonempty (A ↪ X) := Function.Embedding.nonempty_of_card_le (by omega)
  let f := f'.trans U
  obtain ⟨c,counts⟩ := circles (A := B) (m := m) (k := k) hm
    (by omega) (by unfold k; split <;> omega)
  let i : A ↪ H := ⟨Subtype.val,Subtype.val_injective⟩
  let j : B ↪ H := ⟨Subtype.val,Subtype.val_injective⟩
  let R (x : Y) := (univ.filter fun a => f a = x).map i
  let C (z : Option (Fin m)) := (univ.filter fun b => some (c b) = z).map j
  let S (x y : Y) := R x ∪ C (Z x y)
  have none' : C none = ∅ := by simp [C]
  have cardC (u : Fin m) : 2 ≤ (C (some u)).card ∧ (C (some u)).card ≤ k := by
    simpa [C] using counts u
  have cardR (x : Y) : (R x).card ≤ 1 := by
    unfold R
    rw [card_map,card_le_one]
    exact fun a ha b hb => f.injective ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have row (a : A) (x y : Y) : a.val ∈ S x y ↔ x = f a := by
    have hn : a.val ∉ C (Z x y) := by
      intro h
      obtain ⟨b,_,e⟩ := mem_map.mp h
      change b.val = a.val at e
      exact b.property (e.symm ▸ a.property)
    change a.val ∈ R x ∪ C (Z x y) ↔ _
    rw [mem_union,or_iff_left hn]
    change i a ∈ (univ.filter fun a => f a = x).map i ↔ _
    rw [Finset.mem_map' i]
    simp [eq_comm]
  have col (b : B) (x y : Y) : b.val ∈ S x y ↔ Z x y = some (c b) := by
    have hn : b.val ∉ R x := by
      intro h
      obtain ⟨a,_,e⟩ := mem_map.mp h
      change a.val = b.val at e
      exact b.property (e ▸ a.property)
    change b.val ∈ R x ∪ C (Z x y) ↔ _
    rw [mem_union,or_iff_right hn]
    change j b ∈ (univ.filter fun b => some (c b) = Z x y).map j ↔ _
    rw [Finset.mem_map' j]
    simp [eq_comm]
  have empty (x y : Y) (h : H) (e : S x y = {h}) : Z x y = none := by
    have le := card_le_card (show C (Z x y) ⊆ S x y from subset_union_right)
    rw [e,card_singleton] at le
    cases hz : Z x y with
    | none => rfl
    | some u => rw [hz] at le; have := (cardC u).1; omega
  refine ⟨S,?_,?_,?_⟩
  · intro x y
    apply le_trans (card_union_le _ _)
    have bound : (C (Z x y)).card ≤ k := by
      cases Z x y with
      | none => simp [none']
      | some u => exact (cardC u).2
    by_cases p : P.card = 0
    · have sz : (R x).card = 0 := by
        have le : (univ.filter fun a => f a = x).card ≤ Fintype.card A := card_le_univ _
        unfold R
        rw [card_map]
        omega
      rw [sz,zero_add]
      simpa only [k,if_pos p] using bound
    have kk : k = 4 := if_neg p
    have := cardR x
    omega
  · intro h
    by_cases h' : h ∈ P
    · exact Or.inl ⟨f ⟨h,h'⟩,row ⟨h,h'⟩⟩
    · rcases form (c ⟨h,h'⟩) with ⟨q,hq⟩|⟨q,hq⟩
      · exact Or.inr (Or.inl ⟨q,fun x y => (col ⟨h,h'⟩ x y).trans (hq _ _)⟩)
      · exact Or.inr (Or.inr ⟨q,fun x y => (col ⟨h,h'⟩ x y).trans (hq _ _)⟩)
  intro h
  split
  next hh =>
    let a : A := ⟨h,hh⟩
    refine ⟨(f a,0),?_,?_⟩
    · have mem : h ∈ S (f a) (0) := (row a _ _).mpr rfl
      have le : (S (f a) (0)).card ≤ 1 := by
        have hZ : Z (f a) 0 = none := (alone (f' a) 0).mpr rfl
        simp only [S,hZ,none',union_empty]
        exact cardR (f a)
      ext x
      exact ⟨fun hx => mem_singleton.mpr (card_le_one.mp le _ hx _ mem),
        fun hx => (mem_singleton.mp hx).symm ▸ mem⟩
    intro p he
    have mem : h ∈ S p.1 p.2 := by rw [he]; simp
    have hx := (row a _ _).mp mem
    have hZ := empty _ _ _ he
    rw [hx] at hZ
    exact Prod.ext hx ((alone (f' a) _).mp hZ)
  next hh =>
    intro x y he
    have p := (col ⟨h,hh⟩ x y).mp (by rw [he]; exact mem_singleton_self _)
    rw [empty _ _ _ he] at p
    contradiction

end
end OAcross


namespace OAcross
open OAternary
open scoped Classical
noncomputable section
set_option synthInstance.maxSize 4096

variable {H : Type} [Fintype H] [DecidableEq H]

omit [Fintype H] [DecidableEq H] in
private lemma use_more (S : Finset H)
    (size : S.card = 4 ∨ S.card = 5) : layout F11 S never := by
  obtain ⟨D,inst,cd,r,sep,ord⟩ := oa_eleven_more_stars S.card size
  let _ := inst
  have size' : Fintype.card D =
      Fintype.card F11 ^ 3 + 3 * Fintype.card (Fin S.card) * Fintype.card F11 ^ 2 := by
    rw [cd,Fintype.card_fin,ZMod.card]
  let e := (Fintype.equivFinOfCardEq (show Fintype.card ↥S = S.card by simp)).symm
  let f : Fin S.card → H := fun b => (e b).val
  let R (d : D) (i : I) : F11 ⊕ H := Sum.map id f (r d i)
  have left (w : F11 ⊕ Fin S.card) (x : F11) :
      Sum.map id f w = Sum.inl x ↔ w = Sum.inl x := by cases w <;> simp
  have right (w : F11 ⊕ Fin S.card) (x : H) :
      Sum.map id f w = Sum.inr x ↔ ∃ b, f b = x ∧ w = Sum.inr b := by
    cases w <;> simp
  refine ⟨D,R,?_⟩
  intro i j k ij ik jk
  have cover := star_full sep ord size' i j k ij ik jk
  have clash (a b : H) d (h : R d i = Sum.inr a) (l : R d j = Sum.inr b) : False := by
    obtain ⟨x,_,hx⟩ := (right _ _).mp h
    obtain ⟨y,_,hy⟩ := (right _ _).mp l
    exact ij (ord d i j x y hx hy)
  refine ⟨fun x y z => ?_,fun a y z => ?_,fun a b z => ?_,fun a b c => ?_⟩
  · simpa only [Exact,at3,R,left,decode] using Exact.yes (cover (.inl (x,y,z)))
  · constructor
    · rintro d ⟨hd,_⟩
      obtain ⟨x,rfl,_⟩ := (right _ _).mp hd
      exact (e x).property
    intro ha
    let b := e.symm ⟨a,ha⟩
    have fb : f b = a := by simp [f,b]
    obtain ⟨d,⟨hd,hd'⟩,ud⟩ := cover (.inr (.inl (b,y,z)))
    simp only [at3,R,left,right]
    refine ⟨d,⟨⟨b,fb,hd⟩,hd'⟩,?_⟩
    rintro p ⟨⟨v,hv,hp⟩,hp'⟩
    have vb : v = b := e.injective (Subtype.ext (hv.trans fb.symm))
    subst v
    exact ud p ⟨hp,hp'⟩
  · exact Exact.no fun d h => clash a b d h.1 h.2.1
  · exact Exact.no fun d h => clash a b d h.1 h.2.1


private lemma five (S : Finset H) (size : S.card ≤ 5) : layout F11 S (single S) := by
  by_cases sm : S.card ≤ 3
  · exact small oa_eleven_stars S sm
  have eq : single S = never := by
    funext i a j b
    apply propext
    exact iff_false_intro fun e => sm (by rw [e.1,Finset.card_singleton]; decide)
  rw [eq]
  exact use_more S (by omega)

variable {A B : Type} [Fintype A] [Fintype B] [CommRing A] [CommRing B]

lemma wide_cross
    (s : I → A) (su : ∀ i, IsUnit (s i)) (st : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (t : I → B) (hu : ∀ i, IsUnit (t i)) (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (T : Finset A) {m : ℕ} (hm : m = T.card*(Fintype.card B-1)+(Fintype.card A-1))
    (P : Finset H) (hpos : 0 < m) (hp : P.card ≤ T.card*Fintype.card B)
    (low : P.card + 2*m ≤ Fintype.card H)
    (high : Fintype.card H ≤ P.card + 4*m ∨ P.card = 0 ∧ Fintype.card H ≤ 5*m) :
    layout ((A × B) × F11) Finset.univ (matchRule P) := by
  obtain ⟨D,u,X,Y,h0,ha,hb,hmix,hc⟩ := axes s su st t hu ht
  obtain ⟨U,Z,only,form⟩ := positions T hm
  obtain ⟨S,sc,line,alone⟩ := wide_grid U Z splice only form hpos P
    (by rwa [Fintype.card_prod,Fintype.card_coe]) low high
  let W (d : D) := S (X d) (Y d)
  refine stack (u := u) (S := W) (L := fun d => single (W d)) h0 ?_ ?_
    (fun d => five (W d) (sc _ _))
  · intro j k jk a x y
    rcases line a with ⟨c,hc⟩|⟨c,hc⟩|⟨c,hc⟩
    · simp only [W,hc]
      exact ha j k jk c x y
    · simp only [W,hc]
      exact hb j k jk c x y
    · simp only [W,hc]
      exact hmix j k jk c x y
  intro i j k _ _ _ h b z
  have eh : ∀ d, W d = {h} → h ∈ P := by
    intro d he
    by_contra hn
    have ha := alone h
    rw [if_neg hn] at ha
    exact ha (X d) (Y d) he
  refine ⟨fun d h' => ⟨h'.1.2,eh d h'.1.1⟩,?_⟩
  rintro ⟨rfl,hh⟩
  have singleton := alone h
  rw [if_pos hh] at singleton
  obtain ⟨p,hp,up⟩ := singleton
  have iff' (d : D) : W d = {h} ↔ (X d,Y d) = p := by
    refine ⟨fun h => up _ h,?_⟩
    intro he
    change (fun t : (A × B) × (A × B) => S t.1 t.2 = {h}) (X d,Y d)
    rw [he]
    exact hp
  simp only [single,and_true,iff']
  exact hc k p z

lemma six_or_one {a : ℕ} (ha : a = 1 ∨ 7 ≤ a) (oa : Odd a)
    (a3 : ¬ 3 ∣ a ∨ 9 ∣ a) (a5 : ¬ 5 ∣ a ∨ 25 ∣ a) :
    ∃ (A : Type) (r : CommRing A) (f : Fintype A), letI := r; letI := f;
      Fintype.card A = a ∧ ∃ s : I → A,
        (∀ i, IsUnit (s i)) ∧ (∀ i j, i ≠ j → IsUnit (s i - s j)) := by
  rcases ha with rfl|ha
  · refine ⟨ZMod 1,inferInstance,inferInstance,ZMod.card 1,fun _ => 1,
      fun _ => isUnit_one,fun i j _ => ?_⟩
    rw [Subsingleton.elim ((1 : ZMod 1)-1) 1]
    exact isUnit_one
  exact oa_six_points ha oa a3 a5

end
end OAcross

theorem oa_three_five_five_batches {a y r m g w : ℕ}
    (ha : a = 1 ∨ 7 ≤ a) (oa : Odd a)
    (a3 : ¬ 3 ∣ a ∨ 9 ∣ a) (a5 : ¬ 5 ∣ a ∨ 25 ∣ a)
    (hy : 7 ≤ y) (oy : Odd y)
    (y3 : ¬ 3 ∣ y ∨ 9 ∣ y) (y5 : ¬ 5 ∣ y ∨ 25 ∣ y)
    (hr : r ≤ a) (hm : m = r*(y-1)+(a-1))
    (low : 5*m ≤ 2*w) (high : w ≤ 5*m) (capacity : w ≤ 5*(r*y)) (hw : 5 ≤ w) (ow : Odd w)
    (hg : 5*w ≤ g) (og : Odd g) (g3 : ¬ 3 ∣ g ∨ 9 ∣ g) :
    has_index_one_oa 3 5 (11*(a*y)*g+w) := by
  classical
  obtain ⟨A,cA,fA,ca,u,uu,ut⟩ := OAcross.six_or_one ha oa a3 a5
  obtain ⟨Y,cY,fY,cy,t,hu,ht⟩ := oa_six_points hy oy y3 y5
  obtain ⟨H,cH,fH,B,C,ch,b,c,hx,hy',hz⟩ := OAcross.good_odd (by omega) ow
  obtain ⟨G,cG,fG,cg,v,hv⟩ := OAweave.oddLabels (by omega) og g3
  let _ := cA
  let _ := fA
  let _ := cY
  let _ := fY
  let _ := cH
  let _ := fH
  let _ := cG
  let _ := fG
  obtain ⟨s,hs⟩ := OAcross.diff4 B C b c hx hy' hz
  obtain ⟨T,_,ct⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset A)) (n := r) (by rw [Finset.card_univ,ca]; exact hr)
  have mm : m = T.card*(Fintype.card Y-1)+(Fintype.card A-1) := by rwa [ct,cy,ca]
  obtain ⟨P,hp,sizes⟩ := OAcross.partition5 (H := H) (y := m+1) (k := r*y)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨E,Q,sched,counts⟩ := OAcross.balance s hs P hp (fun j => (sizes j).2.2.2)
  have star : OAcross.layout ((A × Y) × OAcross.F11) (Finset.univ : Finset H) OAcross.never := by
    have eq : OAcross.matchRule (∅ : Finset H) = OAcross.never := by
      funext i a j b
      simp [OAcross.matchRule,OAcross.never]
    rw [← eq]
    have cz : (∅ : Finset H).card = 0 := rfl
    apply OAcross.wide_cross u uu ut t hu ht T mm
    · omega
    · rw [ct,cy]; omega
    · omega
    · omega
  have cf : Fintype.card ((A × Y) × OAcross.F11) = 11*(a*y) := by
    rw [Fintype.card_prod,Fintype.card_prod,ca,cy,ZMod.card,mul_comm]
  have base : has_index_one_oa 3 5 (Fintype.card ((A × Y) × OAcross.F11)) := by
    rw [cf]
    have pos : 1 ≤ a := by omega
    have h := Nat.mul_le_mul_right y pos
    rw [one_mul] at h
    exact has_index_one_oa_three_five_odd (by omega) ((by decide : Odd 11).mul (oa.mul oy))
  have ho : has_index_one_oa 3 5 (Fintype.card H) := by
    rw [ch]
    exact has_index_one_oa_three_five_odd (by omega) ow
  have patch (l : H × Fin 5) :
      OAcross.layout ((A × Y) × OAcross.F11) Finset.univ (OAcross.matchRule (Q l)) := by
    obtain ⟨h₁,h₂,h₃,_⟩ := sizes l.2
    have h₄ := counts l
    apply OAcross.wide_cross u uu ut t hu ht T mm
    · omega
    · rw [ct,cy]; omega
    · omega
    · omega
  -- The assembly theorem carries a ring instance on H. Only the
  -- permutations of the schedule are used at this point.
  let _ : NeZero w := ⟨by omega⟩
  let e : H ≃ ZMod w := Fintype.equivOfCardEq (by rw [ch,ZMod.card])
  let _ : CommRing H := e.commRing
  have result := OAcross.assemble sched star patch base ho
    (by rw [Fintype.card_prod,ch,cg,Fintype.card_fin]; omega) v hv
  rwa [cf,cg,ch] at result
