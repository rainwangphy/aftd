import AFTD.Prelude
import AFTD.Kb.Tcs.HasIndexOneOa
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveOdd
import AFTD.Kb.Tcs.OaThreeFiveOddFactorFamily
import AFTD.Kb.Tcs.OaThreeFiveTernaryScaling
import AFTD.Kb.Tcs.OaThreeFiveTernaryInflation
import AFTD.Kb.Tcs.OaThreeFiveTernaryHoleRows
import AFTD.Kb.Tcs.HasIndexOneOaThreeFiveFourDvd
import AFTD.Kb.Tcs.ZmodDiffIsUnitOfCoprimeSix

/-!
# oa_three_five_three_batches

Topic: combinatorics   Node: 8403b0d7ef25

Provenance: original. Related work: OP-4505. New use of overlapping sections in the setting of https://arxiv.org/pdf/2612.40199, Sections 2 and 3, Appendix A.1. Compare https://doi.org/10.1016/j.jcta.2024.105864, Theorems 1.5 and 1.6. The 11-letter starred arrays are from experiments 91443, 91450, 91456. See also oa_cross_rows, 91536 and 91550. Experiments 91495 and 91530 explore the parameters. Their numerical sieves are separate from this theorem.

Let y, g and w be odd natural numbers. Assume y is at least seven, each maximal prime power factor of y is at least seven, and each maximal prime power factor of g and w is at least five. If 2y−1 ≤ w ≤ 3y−4 and 3w ≤ g, then there is an index-one orthogonal array of strength three and degree five on 11yg+w symbols.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace OAElevenStars

private abbrev Col := Fin 5
private abbrev Letter := ZMod 11
private abbrev Tag (h : ℕ) := Fin (11 + 3*h)
private abbrev Input (h : ℕ) := Tag h × Letter × Letter

private def slope : Col → Letter := ![5,10,1,6,0]

private lemma distinct : ∀ i j : Col, i ≠ j → slope i ≠ slope j := by
  decide +kernel

-- The first 11−2h tags are ordinary. Each of the five remaining
-- blocks of h tags has a hole in its designated column.
private def hole (h : ℕ) (s : Tag h) (i : Col) : Option (Fin h) :=
  let start := 11 - 2*h + i.val*h
  if p : start ≤ s.val ∧ s.val < start + h then
    some ⟨s.val - start, by omega⟩
  else none

private lemma one_col (h : ℕ) (hh : h = 2 ∨ h = 3) :
    ∀ s : Tag h, ∀ i : Col, hole h s i ≠ none →
      ∀ j : Col, hole h s j ≠ none → i = j := by
  rcases hh with rfl | rfl <;> decide +kernel

private lemma one_tag (h : ℕ) (hh : h = 2 ∨ h = 3) :
    ∀ s : Tag h, ∀ i : Col, hole h s i ≠ none →
      ∀ t : Tag h, hole h s i = hole h t i → s = t := by
  rcases hh with rfl | rfl <;> decide +kernel

-- Translation representatives of experiments 91443 and 91450.
private def base2 : Tag 2 → Col → Letter :=
  ![![0,0,0,0,0], ![0,0,2,3,6], ![0,0,3,6,5], ![0,0,5,10,10],
    ![0,0,7,2,2], ![0,0,8,8,7], ![0,0,10,5,1],
    ![0,0,0,4,1], ![0,0,0,6,10], ![0,0,0,7,6], ![0,0,0,8,2],
    ![0,0,0,4,9], ![0,0,0,7,4], ![0,0,1,0,3], ![0,0,4,0,8],
    ![0,0,6,9,0], ![0,0,9,1,0]]

private def base3 : Tag 3 → Col → Letter :=
  ![![0,0,0,0,0], ![0,0,9,10,2], ![0,0,1,6,10], ![0,0,2,1,9], ![0,0,10,5,1],
    ![0,0,0,1,5], ![0,0,0,2,9], ![0,0,0,4,1],
    ![0,0,0,6,8], ![0,0,0,8,2], ![0,0,0,10,4],
    ![0,0,0,2,3], ![0,0,0,7,4], ![0,0,0,8,5],
    ![0,0,4,0,8], ![0,0,5,0,7], ![0,0,8,0,6],
    ![0,0,3,3,0], ![0,0,6,9,0], ![0,0,7,4,0]]

-- The determinant removes the two translation parameters.
private def det3 (i j k : Col) (x y z : Letter) : Letter :=
  (slope j - slope k)*x + (slope k - slope i)*y + (slope i - slope j)*z

private def index (z : Letter) : Fin 11 := ⟨z.val, z.val_lt⟩

-- Experiment 91456 gives one inverse table for each triple in increasing order.
private def lookup2 (i j k : Col) : Fin 11 → Tag 2 :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => ![0, 1, 14, 15, 5, 6, 13, 2, 3, 4, 16]
  | 0, 1, 3 => ![0, 4, 11, 2, 5, 3, 16, 1, 6, 12, 15]
  | 0, 1, 4 => ![0, 4, 12, 1, 14, 3, 6, 13, 2, 5, 11]
  | 0, 2, 3 => ![0, 3, 16, 1, 4, 2, 9, 5, 6, 15, 10]
  | 0, 2, 4 => ![0, 14, 9, 1, 3, 2, 4, 13, 10, 6, 5]
  | 0, 3, 4 => ![0, 1, 10, 9, 11, 12, 3, 6, 5, 2, 4]
  | 1, 2, 3 => ![0, 4, 15, 7, 3, 6, 16, 5, 1, 2, 8]
  | 1, 2, 4 => ![0, 1, 8, 4, 2, 5, 13, 3, 6, 7, 14]
  | 1, 3, 4 => ![0, 12, 8, 5, 2, 1, 3, 11, 7, 6, 4]
  | 2, 3, 4 => ![0, 1, 7, 3, 10, 5, 6, 9, 4, 2, 8]
  | _, _, _ => fun _ => 0

private def lookup3 (i j k : Col) : Fin 11 → Tag 3 :=
  match i.val, j.val, k.val with
  | 0, 1, 2 => ![0, 3, 14, 18, 16, 4, 2, 17, 15, 19, 1]
  | 0, 1, 3 => ![0, 11, 19, 2, 13, 1, 3, 17, 4, 12, 18]
  | 0, 1, 4 => ![0, 1, 12, 16, 14, 2, 4, 11, 13, 15, 3]
  | 0, 2, 3 => ![0, 19, 8, 2, 17, 1, 3, 10, 4, 18, 9]
  | 0, 2, 4 => ![0, 14, 2, 15, 3, 10, 16, 1, 9, 4, 8]
  | 0, 3, 4 => ![0, 10, 9, 1, 2, 12, 8, 4, 3, 11, 13]
  | 1, 2, 3 => ![0, 3, 18, 7, 17, 4, 2, 6, 19, 5, 1]
  | 1, 2, 4 => ![0, 5, 15, 2, 6, 1, 3, 16, 4, 7, 14]
  | 1, 3, 4 => ![0, 12, 2, 11, 3, 6, 13, 1, 7, 4, 5]
  | 2, 3, 4 => ![0, 1, 7, 10, 9, 2, 4, 5, 6, 8, 3]
  | _, _, _ => fun _ => 0

private def checked (h : ℕ) (A : Tag h → Col → Letter)
    (L : Col → Col → Col → Fin 11 → Tag h) : Prop :=
  ∀ i j k : Col, i < j → j < k → ∀ s : Tag h,
    hole h s i = none → hole h s j = none → hole h s k = none →
      L i j k (index (det3 i j k (A s i) (A s j) (A s k))) = s

-- Only the eleven representatives without a visible hole in each triple
-- require a determinant check.
private lemma check2 : checked 2 base2 lookup2 := by
  unfold checked
  decide +kernel

private lemma check3 : checked 3 base3 lookup3 := by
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

private lemma ordered (hh : h = 2 ∨ h = 3) {A : Tag h → Col → Letter}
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

private lemma separate (hh : h = 2 ∨ h = 3) {A : Tag h → Col → Letter}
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

private lemma single (hh : h = 2 ∨ h = 3) (A : Tag h → Col → Letter) :
    ∀ u i j x y, row A u i = Sum.inr x → row A u j = Sum.inr y → i = j := by
  intro u i j x y hi hj
  have vis {l : Col} {z : Fin h} (e : row A u l = Sum.inr z) : hole h u.1 l ≠ none := by
    rw [← mark_row A u l, e]
    simp [mark]
  exact one_col h hh u.1 i (vis hi) j (vis hj)

end OAElevenStars

open OAElevenStars in
theorem oa_eleven_stars : ∀ h : ℕ, h = 2 ∨ h = 3 →
    ∃ (D : Type) (inst : Fintype D), letI := inst;
      Fintype.card D = 11^3 + 3*h*11^2 ∧
      ∃ R : D → Fin 5 → ZMod 11 ⊕ Fin h, OAternary.separates R ∧
        (∀ d i j x y, R d i = Sum.inr x → R d j = Sum.inr y → i = j) := by
  intro h hh
  refine ⟨Input h, inferInstance, ?_, ?_⟩
  · simp only [Input, Tag, Letter, Fintype.card_prod, Fintype.card_fin, ZMod.card]
    ring
  · rcases hh with rfl | rfl
    · exact ⟨row base2, separate (.inl rfl) check2, single (.inl rfl) base2⟩
    · exact ⟨row base3, separate (.inr rfl) check3, single (.inr rfl) base3⟩

set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

namespace OAcross
open OAternary
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section

abbrev I := Fin 5
variable {H : Type} [Fintype H] [DecidableEq H]
variable {A B D F G T X Y : Type}

-- Each permitted projection has exactly one preimage, each forbidden one none.
def Exact (P : D → Prop) (b : Prop) : Prop :=
  (∀ d, P d → b) ∧ (b → ∃! d, P d)

lemma Exact.congr {P Q : D → Prop} {a b : Prop} (h : Exact P a)
    (e : ∀ d, P d ↔ Q d) (w : a ↔ b) : Exact Q b := by
  rwa [← funext (fun d => propext (e d)),← propext w]

lemma Exact.yes {P : D → Prop} (p : ∃! d, P d) : Exact P True :=
  ⟨fun _ _ => trivial, fun _ => p⟩

lemma Exact.no {P : D → Prop} (p : ∀ d, P d → False) : Exact P False :=
  ⟨p, False.elim⟩

lemma Exact.bind {D : T → Type} {p : T → Prop} {b : Prop}
    {P : (Σ t, D t) → Prop} (base : Exact p b)
    (localRows : ∀ t, Exact (fun d => P ⟨t,d⟩) (p t)) : Exact P b := by
  constructor
  · rintro ⟨t,d⟩ hd
    exact base.1 _ ((localRows t).1 _ hd)
  intro hb
  obtain ⟨t,ht,ut⟩ := base.2 hb
  obtain ⟨d,hd,ud⟩ := (localRows t).2 ht
  refine ⟨⟨t,d⟩,hd,?_⟩
  rintro ⟨s,e⟩ he
  have hst := ut s ((localRows s).1 _ he)
  subst s
  exact congrArg (fun a => Sigma.mk t a) (ud e he)

def at3 (r : D → I → X) (i j k : I) (x y z : X) (d : D) : Prop :=
  r d i = x ∧ r d j = y ∧ r d k = z

def all3 (r : D → I → X) : Prop :=
  ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → ∀ x y z, ∃! d, at3 r i j k x y z d

abbrev Rule (H : Type) := I → H → I → H → Prop

def layout (F : Type) (S : Finset H) (L : Rule H) : Prop :=
  ∃ (D : Type) (r : D → I → F ⊕ H), ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    (∀ x y z, Exact (at3 r i j k (.inl x) (.inl y) (.inl z)) True) ∧
    (∀ a y z, Exact (at3 r i j k (.inr a) (.inl y) (.inl z)) (a ∈ S)) ∧
    (∀ a b z, Exact (at3 r i j k (.inr a) (.inr b) (.inl z)) (L i a j b)) ∧
    (∀ a b c, Exact (at3 r i j k (.inr a) (.inr b) (.inr c)) False)

lemma tagged {g a : G} {w : F ⊕ H} {x : F} :
    label g w = Sum.inl (a,x) ↔ g = a ∧ w = Sum.inl x := by
  cases w <;> simp [label]
lemma untagged {g : G} {w : F ⊕ H} {h : H} :
    label g w = Sum.inr h ↔ w = Sum.inr h := by
  cases w <;> simp [label]

lemma Exact.and {P : D → Prop} {a : Prop} (h : Exact P a) (b : Prop) :
    Exact (fun d => b ∧ P d) (b ∧ a) := by
  refine ⟨fun d hd => ⟨hd.1,h.1 d hd.2⟩,?_⟩
  rintro ⟨hb,ha⟩
  obtain ⟨d,hd,ud⟩ := h.2 ha
  exact ⟨d,⟨hb,hd⟩,fun e he => ud e he.2⟩

-- Local designs may overlap on a label block. A single hole sees its
-- section of strength two, and a pair sees just the selected parallel class.
lemma stack {u : T → I → G} {S : T → Finset H} {L : T → Rule H} {L' : Rule H}
    (blocks : all3 u)
    (one : ∀ j k : I, j ≠ k → ∀ h x y, ∃! t, h ∈ S t ∧ u t j = x ∧ u t k = y)
    (two : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k → ∀ h b x,
      Exact (fun t => L t i h j b ∧ u t k = x) (L' i h j b))
    (fill : ∀ t, layout F (S t) (L t)) : layout (G × F) Finset.univ L' := by
  choose D r good using fill
  let R (p : Σ t, D t) (i : I) := label (u p.1 i) (r p.1 p.2 i)
  refine ⟨_,R,?_⟩
  intro i j k ij ik jk
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩
    apply Exact.bind (Exact.yes (blocks i j k ij ik jk a b c))
    intro t
    apply (((good t i j k ij ik jk).1 x y z).and (at3 u i j k a b c t)).congr
    · intro d
      simp only [at3,R,tagged]
      tauto
    · simp
  · rintro h ⟨b,y⟩ ⟨c,z⟩
    rw [show (h ∈ (Finset.univ : Finset H)) = True from propext (by simp)]
    apply Exact.bind (Exact.yes (one j k jk h b c))
    intro t
    apply (((good t i j k ij ik jk).2.1 h y z).and (u t j = b ∧ u t k = c)).congr
    · intro d
      simp only [at3,R,tagged,untagged]
      tauto
    · tauto
  · rintro h b ⟨c,z⟩
    apply Exact.bind (two i j k ij ik jk h b c)
    intro t
    apply (((good t i j k ij ik jk).2.2.1 h b z).and (u t k = c)).congr
    · intro d
      simp only [at3,R,tagged,untagged]
      tauto
    · tauto
  · intro h b c
    apply Exact.no
    rintro ⟨t,d⟩ hd
    apply ((good t i j k ij ik jk).2.2.2 h b c).1 d
    simpa only [at3,R,untagged] using hd

lemma reindex {S : Finset H} {L : Rule H} (h : layout F S L)
    (e : I → H ≃ H) (hs : ∀ i a, (e i) a ∈ S ↔ a ∈ S) :
    layout F S (fun i a j b => L i (e i a) j (e j b)) := by
  obtain ⟨D,r,good⟩ := h
  let E (i : I) : F ⊕ H ≃ F ⊕ H := Equiv.sumCongr (Equiv.refl F) (e i)
  refine ⟨D,fun d i => (E i).symm (r d i),?_⟩
  intro i j k ij ik jk
  obtain ⟨a,b,c,d⟩ := good i j k ij ik jk
  refine ⟨fun x y z => ?_,fun x y z => ?_,fun x y z => ?_,fun x y z => ?_⟩
  · apply (a x y z).congr
    · intro p
      simp only [at3,Equiv.symm_apply_eq]
      rfl
    · rfl
  · apply (b (e i x) y z).congr
    · intro p
      simp only [at3,Equiv.symm_apply_eq]
      rfl
    · exact hs i x
  · apply (c (e i x) (e j y) z).congr
    · intro p
      simp only [at3,Equiv.symm_apply_eq]
      rfl
    · rfl
  · apply (d (e i x) (e j y) (e k z)).congr
    · intro p
      simp only [at3,Equiv.symm_apply_eq]
      rfl
    · rfl

abbrev F11 := ZMod 11
abbrev never : Rule H := fun _ _ _ _ => False
abbrev single (S : Finset H) : Rule H := fun _ a _ b => S = {a} ∧ a = b

lemma from_array (X : Type) [Fintype X] (h : has_index_one_oa 3 5 (Fintype.card X)) :
    ∃ (D : Type) (r : D → I → X), all3 r := by
  obtain ⟨_,_,A,hA⟩ := h
  let e := Fintype.equivFin X
  refine ⟨↥A,fun d i => e.symm (d.val i),?_⟩
  intro i j k ij ik jk x y z
  let c : Fin 3 → I := ![i,j,k]
  have hc : Function.Injective c := by
    intro a b
    fin_cases a <;> fin_cases b <;> simp [c,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk]
  obtain ⟨d,⟨hd,he⟩,ud⟩ := hA c hc ![e x,e y,e z]
  refine ⟨⟨d,hd⟩,⟨e.symm_apply_eq.mpr (he 0),e.symm_apply_eq.mpr (he 1),
    e.symm_apply_eq.mpr (he 2)⟩,?_⟩
  rintro a ⟨ax,ay,az⟩
  apply Subtype.ext
  apply ud
  refine ⟨a.property,?_⟩
  intro l
  fin_cases l
  · exact e.symm_apply_eq.mp ax
  · exact e.symm_apply_eq.mp ay
  · exact e.symm_apply_eq.mp az

lemma plain [Fintype F] (h : has_index_one_oa 3 5 (Fintype.card F)) :
    layout F (∅ : Finset H) never := by
  obtain ⟨D,r,hr⟩ := from_array F h
  refine ⟨D,fun d i => .inl (r d i),?_⟩
  intro i j k ij ik jk
  refine ⟨fun x y z => ?_,?_,?_,?_⟩
  · simpa only [Exact,at3,Sum.inl.injEq] using Exact.yes (hr i j k ij ik jk x y z)
  all_goals simp [Exact,at3,never]

lemma one_hole (a : H) : layout F11 {a} (single {a}) := by
  let X := F11 ⊕ Unit
  let o : X := .inr ()
  have h : has_index_one_oa 3 5 (Fintype.card X) := by
    rw [show Fintype.card X = 12 by simp [X,F11,ZMod.card]]
    exact has_index_one_oa_three_five_four_dvd (by decide) (by decide)
  obtain ⟨D,r,hr⟩ := from_array X h
  obtain ⟨q,_,_⟩ := hr 0 1 2 (by decide) (by decide) (by decide) o o o
  let E (i : I) := Equiv.swap (r q i) o
  let s (d : D) (i : I) := E i (r d i)
  have sq (i : I) : s q i = o := Equiv.swap_apply_left _ _
  have hs : all3 s := by
    intro i j k ij ik jk x y z
    simpa only [at3,s,Equiv.eq_symm_apply] using
      hr i j k ij ik jk ((E i).symm x) ((E j).symm y) ((E k).symm z)
  let R (d : {d : D // d ≠ q}) (i : I) : F11 ⊕ H := Sum.map id (fun _ => a) (s d i)
  have left (w : X) (x : F11) :
      Sum.map id (fun _ : Unit => a) w = Sum.inl x ↔ w = Sum.inl x := by
    cases w <;> simp [X]
  have right (w : X) (x : H) :
      Sum.map id (fun _ : Unit => a) w = Sum.inr x ↔ x = a ∧ w = o := by
    cases w <;> simp [o,eq_comm]
  refine ⟨_,R,?_⟩
  intro i j k ij ik jk
  have cut (x y : X) (z : F11) :
      ∃! d : {d : D // d ≠ q}, at3 s i j k x y (.inl z) d.val := by
    obtain ⟨d,hd,ud⟩ := hs i j k ij ik jk x y (.inl z)
    have hne : d ≠ q := by
      intro e
      have eq := hd.2.2
      rw [e,sq] at eq
      contradiction
    exact ⟨⟨d,hne⟩,hd,fun e he => Subtype.ext (ud _ he)⟩
  refine ⟨fun x y z => ?_,fun b y z => ?_,fun b c z => ?_,fun b c l => ?_⟩
  · simpa only [Exact,at3,R,left] using Exact.yes (cut (.inl x) (.inl y) z)
  · apply ((Exact.yes (cut o (.inl y) z)).and (b = a)).congr
    · intro d
      simp only [at3,R,right,left,and_assoc]
    · simp
  · apply ((Exact.yes (cut o o z)).and (b = a ∧ c = a)).congr
    · intro d
      simp only [at3,R,right,left]
      tauto
    · simp only [single,Finset.singleton_inj,and_true]
      grind
  · apply Exact.no
    intro d hd
    simp only [at3,R,right] at hd
    exact d.property ((hs i j k ij ik jk o o o).unique
      ⟨hd.1.2,hd.2.1.2,hd.2.2.2⟩ ⟨sq i,sq j,sq k⟩)

abbrev Targets (F B : Type) :=
  (F × F × F) ⊕ (B × F × F) ⊕ (F × B × F) ⊕ (F × F × B)
def decode : Targets F B → (F ⊕ B) × (F ⊕ B) × (F ⊕ B)
  | .inl (x,y,z) => (.inl x,.inl y,.inl z)
  | .inr (.inl (x,y,z)) => (.inr x,.inl y,.inl z)
  | .inr (.inr (.inl (x,y,z))) => (.inl x,.inr y,.inl z)
  | .inr (.inr (.inr (x,y,z))) => (.inl x,.inl y,.inr z)

lemma star_full [Fintype F] [Fintype B] [Fintype D]
    {r : D → I → F ⊕ B} (sep : separates r)
    (ord : ∀ d i j x y, r d i = .inr x → r d j = .inr y → i = j)
    (cd : Fintype.card D = Fintype.card F^3 + 3*Fintype.card B*Fintype.card F^2)
    (i j k : I) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∀ t : Targets F B, ∃! d, at3 r i j k (decode t).1 (decode t).2.1 (decode t).2.2 d := by
  have reach (d : D) : ∃ t : Targets F B, decode t = (r d i,r d j,r d k) := by
    rcases hi : r d i with a|a <;> rcases hj : r d j with b|b <;> rcases hk : r d k with c|c
    · exact ⟨.inl (a,b,c),rfl⟩
    · exact ⟨.inr (.inr (.inr (a,b,c))),rfl⟩
    · exact ⟨.inr (.inr (.inl (a,b,c))),rfl⟩
    · exact (jk (ord d j k _ _ hj hk)).elim
    · exact ⟨.inr (.inl (a,b,c)),rfl⟩
    · exact (ik (ord d i k _ _ hi hk)).elim
    · exact (ij (ord d i j _ _ hi hj)).elim
    · exact (ij (ord d i j _ _ hi hj)).elim
  choose f hf using reach
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,?_⟩
    · intro d e h
      have he := (hf d).symm.trans ((congrArg decode h).trans (hf e))
      simp only [Prod.mk.injEq] at he
      exact sep i j k ij ik jk _ _ he.1 he.2.1 he.2.2
    · simp only [Targets,Fintype.card_sum,Fintype.card_prod,cd]
      ring
  intro t
  obtain ⟨d,rfl⟩ := bij.2 t
  rw [hf]
  exact ⟨d,⟨rfl,rfl,rfl⟩,fun e he => sep i j k ij ik jk _ _ he.1 he.2.1 he.2.2⟩

def HaveStars : Prop :=
  ∀ h : ℕ, h = 2 ∨ h = 3 → ∃ (D : Type) (inst : Fintype D), letI := inst;
    Fintype.card D = 11^3 + 3*h*11^2 ∧ ∃ R : D → Fin 5 → ZMod 11 ⊕ Fin h,
    separates R ∧ (∀ d i j x y, R d i = Sum.inr x → R d j = Sum.inr y → i = j)

lemma use_stars (stars : HaveStars) (S : Finset H)
    (size : S.card = 0 ∨ S.card = 2 ∨ S.card = 3) : layout F11 S never := by
  rcases size with z|size
  · rw [Finset.card_eq_zero.mp z]
    apply plain
    rw [show Fintype.card F11 = 11 by rw [ZMod.card]]
    exact OAadditive.array (by decide) (OAadditive.rest 11 (by decide) (by decide))
  obtain ⟨D,inst,cd,r,sep,ord⟩ := stars S.card size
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

lemma small (stars : HaveStars) (S : Finset H) (size : S.card ≤ 3) :
    layout F11 S (single S) := by
  by_cases one : S.card = 1
  · obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp one
    exact one_hole a
  have eq : single S = never := by
    funext i a j b
    apply propext
    exact iff_false_intro fun e => one (e.1 ▸ Finset.card_singleton a)
  rw [eq]
  exact use_stars stars S (by omega)

def Matched (F H : Type) [Fintype H] : Prop :=
  layout F (Finset.univ : Finset H) never ∧ layout F (Finset.univ : Finset H) (fun _ a _ b => a = b)

theorem inner {u : T → I → G} {S S' : T → Finset H}
    (stars : HaveStars) (full : all3 u)
    (one : ∀ j k : I, j ≠ k → ∀ h x y, ∃! t, h ∈ S t ∧ u t j = x ∧ u t k = y)
    (two : ∀ k : I, ∀ h z, ∃! t, S t = {h} ∧ u t k = z)
    (sizes : ∀ t, (S t).card ≤ 3)
    (one' : ∀ j k : I, j ≠ k → ∀ h x y, ∃! t, h ∈ S' t ∧ u t j = x ∧ u t k = y)
    (sizes' : ∀ t, (S' t).card = 0 ∨ (S' t).card = 2 ∨ (S' t).card = 3) :
    Matched (G × F11) H := by
  constructor
  · refine stack full one' ?_ (fun t => use_stars stars _ (sizes' t))
    exact fun _ _ _ _ _ _ _ _ _ => Exact.no (fun _ h => h.1)
  refine stack full one ?_ (fun t => small stars _ (sizes t))
  intro i j k _ _ _ h b z
  refine ⟨fun t e => e.1.2, ?_⟩
  intro hb
  simpa only [single,hb,and_true] using two k b z

lemma all3_array [Fintype X] {v : ℕ} {r : D → I → X} (all : all3 r)
    (hv : 2 ≤ v) (card : Fintype.card X = v) : has_index_one_oa 3 5 v := by
  let e := Fintype.equivFinOfCardEq card
  let W (d : D) (i : I) := e (r d i)
  refine ⟨hv,by decide, Set.range W, ?_⟩
  intro c hc y
  obtain ⟨d,hd,ud⟩ := all (c 0) (c 1) (c 2) (hc.ne (by decide))
    (hc.ne (by decide)) (hc.ne (by decide)) (e.symm (y 0)) (e.symm (y 1)) (e.symm (y 2))
  refine ⟨W d,⟨⟨d,rfl⟩,?_⟩,?_⟩
  · intro a
    fin_cases a
    · exact e.eq_symm_apply.mp hd.1
    · exact e.eq_symm_apply.mp hd.2.1
    · exact e.eq_symm_apply.mp hd.2.2
  rintro _ ⟨⟨p,rfl⟩,hp⟩
  exact congrArg W (ud p ⟨e.eq_symm_apply.mpr (hp 0),
    e.eq_symm_apply.mpr (hp 1),e.eq_symm_apply.mpr (hp 2)⟩)

lemma fill [Fintype F] {v : ℕ} (hv : 2 ≤ v) (cv : Fintype.card F + Fintype.card H = v)
    (ho : has_index_one_oa 3 5 (Fintype.card H))
    (tile : layout F (Finset.univ : Finset H) (fun _ _ _ _ => True)) : has_index_one_oa 3 5 v := by
  obtain ⟨D,r,hr⟩ := tile
  obtain ⟨B,s,hs⟩ := from_array H ho
  let R : D ⊕ B → I → F ⊕ H := Sum.elim r (fun b i => .inr (s b i))
  have normal (i j k : I) (x y : F ⊕ H) (z : F)
      (good : ∃! d, at3 r i j k x y (.inl z) d) :
      ∃! d, at3 R i j k x y (.inl z) d := by
    obtain ⟨d,hd,ud⟩ := good
    refine ⟨.inl d,hd,?_⟩
    rintro (e|e) he
    · exact congrArg Sum.inl (ud _ he)
    · have : Sum.inr (s e k) = (Sum.inl z : F ⊕ H) := he.2.2
      contradiction
  refine all3_array (r := R) ?_ hv (by rw [Fintype.card_sum,cv])
  intro i j k ij ik jk
  have move {i j k : I} {x y z : F ⊕ H} (p : ∃! d, at3 R j k i y z x d) :
      ∃! d, at3 R i j k x y z d := by
    simpa only [at3,and_comm,and_left_comm,and_assoc] using p
  have one {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a : H) (y z : F) :=
    normal i j k (.inr a) (.inl y) z (((hr i j k ij ik jk).2.1 a y z).2 (Finset.mem_univ _))
  have two {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (a b : H) (z : F) :=
    normal i j k (.inr a) (.inr b) z (((hr i j k ij ik jk).2.2.1 a b z).2 trivial)
  rintro (a|a) (b|b) (c|c)
  · exact normal i j k _ _ _ (((hr i j k ij ik jk).1 a b c).2 trivial)
  · exact move (move (one ik.symm jk.symm ij c a b))
  · exact move (one jk ij.symm ik.symm b c a)
  · exact move (two jk ij.symm ik.symm b c a)
  · exact one ij ik jk a b c
  · exact move (move (two ik.symm jk.symm ij c a b))
  · exact two ij ik jk a b c
  · obtain ⟨d,hd,ud⟩ := hs i j k ij ik jk a b c
    refine ⟨.inr d,⟨congrArg Sum.inr hd.1,congrArg Sum.inr hd.2.1,
      congrArg Sum.inr hd.2.2⟩,?_⟩
    rintro (e|e) he
    · exact (((hr i j k ij ik jk).2.2.2 a b c).1 e he).elim
    · exact congrArg Sum.inr (ud e ⟨Sum.inr.inj he.1,Sum.inr.inj he.2.1,Sum.inr.inj he.2.2⟩)

variable [CommRing G] [Fintype G]

def mark (t : I → G) (d : G × G × G) (i : I) := OAweave.poly d (t i)

lemma proj {t : I → G} (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) :
    all3 (mark t) := by
  intro i j k ij ik jk x y z
  let f (d : G × G × G) := (mark t d i, mark t d j, mark t d k)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    intro d e h
    simp only [f,Prod.mk.injEq] at h
    exact OAweave.poly_inj (ht i j ij) (ht i k ik) (ht j k jk) h.1 h.2.1 h.2.2
  simpa only [at3,f,Prod.mk.injEq] using bij.existsUnique (x,y,z)

def select (d : G × G × G) : Finset H :=
  if d.2.2 = 0 then Finset.univ else ∅
lemma proj_one {t : I → G} (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (j k : I) (jk : j ≠ k) (h : H) (x y : G) :
    ∃! d, h ∈ select d ∧ mark t d j = x ∧ mark t d k = y := by
  let f (p : G × G) := (mark t (p.1,p.2,0) j, mark t (p.1,p.2,0) k)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,rfl⟩
    rintro ⟨a,b⟩ ⟨a',b'⟩ h'
    have he : (a,b,(0 : G)) = (a',b',0) :=
      OAweave.poly_pair (ht j k jk) (congrArg Prod.fst h') (congrArg Prod.snd h') rfl
    exact congrArg (fun p : G × G × G => (p.1,p.2.1)) he
  obtain ⟨p,hp⟩ := bij.2 (x,y)
  refine ⟨(p.1,p.2,0),⟨by simp [select],congrArg Prod.fst hp,congrArg Prod.snd hp⟩,?_⟩
  rintro d ⟨hm,hj,hk⟩
  have hz : d.2.2 = 0 := by
    by_contra hn
    simp [select,hn] at hm
  exact OAweave.poly_pair (ht j k jk)
    (hj.trans (congrArg Prod.fst hp).symm) (hk.trans (congrArg Prod.snd hp).symm) hz


variable {J : Type} [Fintype J] [CommRing H]

def shift (s : I → H) (i : I) (d : H) : H ≃ H := Equiv.addRight (s i * d)

lemma pair_shift {s : I → H} (hs : ∀ i j, i ≠ j → IsUnit (s i - s j))
    (i j : I) (hij : i ≠ j) (a b : H) :
    ∃! d, shift s i d a = shift s j d b := by
  have unit := hs i j hij
  obtain ⟨d,hd⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp unit).2 (b - a)
  refine ⟨d,?_,?_⟩
  · change a + s i*d = b + s j*d
    change (s i - s j) * d = b - a at hd
    linear_combination hd
  intro p he
  change a + s i*p = b + s j*p at he
  change (s i - s j) * d = b - a at hd
  apply unit.mul_right_inj.mp
  linear_combination he - hd

def matchRule (P : Finset H) : Rule H := fun _ a _ b => a = b ∧ a ∈ P

def couple (E : J → I → H ≃ H) (P : J → Finset H) (e : J ↪ G) (d : G × G × G) : Rule H :=
  fun i a j b => d.2.2 = 0 ∧ ∃ l, e l = d.2.1 ∧
    E l i a = E l j b ∧ E l i a ∈ P l

def schedule (E : J → I → H ≃ H) (P : J → Finset H) : Prop :=
  ∀ i j, i ≠ j → ∀ a b, ∃! l, E l i a = E l j b ∧ E l i a ∈ P l

lemma proj_two {E : J → I → H ≃ H} {P : J → Finset H}
    (sched : schedule E P) (e : J ↪ G) (t : I → G)
    (i j k : I) (ij : i ≠ j) (a b : H) (z : G) :
    Exact (fun d => couple E P e d i a j b ∧ mark t d k = z) True := by
  obtain ⟨l,hl,ul⟩ := sched i j ij a b
  apply Exact.yes
  refine ⟨(z - t k * e l,e l,0),⟨⟨rfl,l,rfl,hl⟩,?_⟩,?_⟩
  · simp [mark,OAweave.poly]
  rintro ⟨c,x,y⟩ ⟨⟨hy,m,hx,hm⟩,hc⟩
  change y = 0 at hy
  change e m = x at hx
  subst y x
  have he := ul m hm
  subst m
  simp only [mark,OAweave.poly,mul_zero,add_zero] at hc
  exact Prod.ext (eq_sub_iff_add_eq.mpr hc) rfl

lemma blocks {e : J ↪ G} {P : J → Finset H} (E : J → I → H ≃ H) [Fintype F]
    (base : has_index_one_oa 3 5 (Fintype.card F))
    (star : layout F (Finset.univ : Finset H) never)
    (m : ∀ j, layout F Finset.univ (matchRule (P j))) (d : G × G × G) :
    layout F (select d) (couple E P e d) := by
  by_cases z : d.2.2 = 0
  · rw [select,if_pos z]
    by_cases hit : ∃ l, e l = d.2.1
    · obtain ⟨l,hl⟩ := hit
      have eq : couple E P e d =
          (fun i a j b => matchRule (P l) i (E l i a) j (E l j b)) := by
        funext i a j b
        apply propext
        constructor
        · rintro ⟨_,p,hp,h⟩
          rw [e.injective (hp.trans hl.symm)] at h
          exact h
        · exact fun h => ⟨z,l,hl,h⟩
      rw [eq]
      exact reindex (m l) (fun i => E l i) (by simp)
    have eq : couple E P e d = never := by
      funext i a j b
      apply propext
      apply iff_false_intro
      rintro ⟨_,p,hp,_⟩
      exact hit ⟨p,hp⟩
    rw [eq]
    exact star
  have eq : couple E P e d = never := by
    funext i a j b
    exact propext (iff_false_intro fun h => z h.1)
  rw [select,if_neg z,eq]
  exact plain base

theorem assemble [Fintype F] {P : J → Finset H} {E : J → I → H ≃ H} (sched : schedule E P)
    (star : layout F (Finset.univ : Finset H) never)
    (m : ∀ j, layout F Finset.univ (matchRule (P j)))
    (base : has_index_one_oa 3 5 (Fintype.card F))
    (ho : has_index_one_oa 3 5 (Fintype.card H))
    (hg : Fintype.card J ≤ Fintype.card G)
    (t : I → G) (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    :
    has_index_one_oa 3 5 (Fintype.card F * Fintype.card G + Fintype.card H) := by
  obtain ⟨e⟩ : Nonempty (J ↪ G) := Function.Embedding.nonempty_of_card_le hg
  refine fill (F := G × F) (Nat.le_trans ho.1 (Nat.le_add_left _ _))
    (by rw [Fintype.card_prod,mul_comm]) ho ?_
  exact stack (proj ht) (proj_one ht) (fun i j k ij _ _ => proj_two sched e t i j k ij)
    (blocks (e := e) E base star m)

theorem outer [Fintype F] {P : J → Finset H} (hp : ∀ a, ∃! j, a ∈ P j)
    (star : layout F (Finset.univ : Finset H) never)
    (m : ∀ j, layout F Finset.univ (matchRule (P j)))
    (base : has_index_one_oa 3 5 (Fintype.card F))
    (ho : has_index_one_oa 3 5 (Fintype.card H))
    (hg : Fintype.card H * Fintype.card J ≤ Fintype.card G)
    (t : I → G) (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (s : I → H) (hs : ∀ i j, i ≠ j → IsUnit (s i - s j)) :
    has_index_one_oa 3 5 (Fintype.card F * Fintype.card G + Fintype.card H) := by
  let E (l : H × J) (i : I) := shift s i l.1
  have sched : schedule E (fun l => P l.2) := by
    intro i j ij a b
    obtain ⟨l,hl,ul⟩ := pair_shift hs i j ij a b
    obtain ⟨q,hq,uq⟩ := hp (shift s i l a)
    refine ⟨(l,q),⟨hl,hq⟩,?_⟩
    rintro ⟨p,t⟩ ⟨he,ht'⟩
    have h := ul p he
    subst p
    exact Prod.ext rfl (uq t ht')
  exact assemble sched star (fun l => m l.2) base ho (by rwa [Fintype.card_prod]) t ht

end
end OAcross

namespace OACrossPoints

-- Three independent observations of a finite coefficient space suffice.
private lemma unique_three {Y : Type} [Fintype Y] (A B C : Y × Y × Y → Y)
    (inj : ∀ d e, A d = A e → B d = B e → C d = C e → d = e) (x y z : Y) :
    ∃! d, A d = x ∧ B d = y ∧ C d = z := by
  let f (d : Y × Y × Y) := (A d, B d, C d)
  have bij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    intro d e h
    simp only [f, Prod.mk.injEq] at h
    exact inj d e h.1 h.2.1 h.2.2
  simpa only [f, Prod.mk.injEq] using bij.existsUnique (x,y,z)

end OACrossPoints

open OACrossPoints in
theorem oa_cross_projection {Y : Type} [CommRing Y] [Fintype Y]
    (t : Fin 5 → Y) (hu : ∀ i, IsUnit (t i))
    (ht : ∀ i j, i ≠ j → IsUnit (t i - t j)) :
    ∃ u : Y × Y × Y → Fin 5 → Y,
      (∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → ∀ x y z,
        ∃! d : Y × Y × Y, u d i = x ∧ u d j = y ∧ u d k = z) ∧
      (∀ j k : Fin 5, j ≠ k → ∀ a x y,
        ∃! d : Y × Y × Y, d.1 = a ∧ u d j = x ∧ u d k = y) ∧
      (∀ j k : Fin 5, j ≠ k → ∀ a x y,
        ∃! d : Y × Y × Y, d.2.1 = a ∧ u d j = x ∧ u d k = y) ∧
      (∀ k : Fin 5, ∀ p : Y × Y, ∀ z, ∃! d : Y × Y × Y, (d.1,d.2.1) = p ∧ u d k = z) := by
  let rev (d : Y × Y × Y) := (d.1,d.2.2,d.2.1)
  have inj : Function.Injective rev := by
    intro d e h
    exact congrArg rev h
  let u (d : Y × Y × Y) (i : Fin 5) := OAweave.poly (rev d) (t i)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · intro i j k ij ik jk x y z
    refine unique_three (fun d => u d i) (fun d => u d j) (fun d => u d k) ?_ x y z
    intro d e hi hj hk
    exact inj (OAweave.poly_inj (ht i j ij) (ht i k ik) (ht j k jk) hi hj hk)
  · intro j k jk a x y
    refine unique_three Prod.fst (fun d => u d j) (fun d => u d k) ?_ a x y
    intro d e ha hj hk
    have h0 : OAweave.poly (rev d) 0 = OAweave.poly (rev e) 0 := by
      simpa [OAweave.poly, rev] using ha
    exact inj (OAweave.poly_inj (z := 0) (ht j k jk) (by simpa using hu j)
      (by simpa using hu k) hj hk h0)
  · intro j k jk a x y
    refine unique_three (fun d => d.2.1) (fun d => u d j) (fun d => u d k) ?_ a x y
    intro d e ha hj hk
    exact inj (OAweave.poly_pair (ht j k jk) hj hk ha)
  · rintro k ⟨a,b⟩ z
    simp only [Prod.mk.injEq, and_assoc]
    refine unique_three Prod.fst (fun d => d.2.1) (fun d => u d k) ?_ a b z
    intro d e ha hb hk
    simp only [u, rev, OAweave.poly, ha, hb] at hk
    have hc := (hu k).mul_right_inj.mp (add_left_cancel (add_right_cancel hk))
    exact Prod.ext ha (Prod.ext hb hc)

namespace OACrossPoints

private def Six (m : ℕ) : Prop :=
  ∃ (Y : Type) (r : CommRing Y) (f : Fintype Y), letI := r; letI := f;
    Fintype.card Y = m ∧ ∃ t : Fin 5 → Y,
      (∀ i, IsUnit (t i)) ∧ (∀ i j, i ≠ j → IsUnit (t i - t j))

-- On the factor coprime to 30 use points 1 through 5.
private lemma mod_points (m : ℕ) (co : m.Coprime 6) (h5 : ¬ 5 ∣ m) : Six m := by
  let _ : NeZero m := ⟨fun h => h5 (h ▸ dvd_zero _)⟩
  have diff (i j : Fin 5) (ne : i ≠ j) :
      IsUnit ((i.val : ZMod m) - j.val) := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · rw [← neg_sub, IsUnit.neg_iff]
      exact zmod_diff_isUnit_of_coprime_six_lt m co j i lt
    exact zmod_diff_isUnit_of_coprime_six_lt m co i j gt
  refine ⟨ZMod m, inferInstance, inferInstance, ZMod.card m,
    fun i => (i.val : ZMod m) + 1, ?_, ?_⟩
  · intro i
    change IsUnit ((i.val : ZMod m) + 1)
    rw [← Nat.cast_succ, ZMod.isUnit_iff_coprime]
    have h2 : Nat.Coprime 2 m := (co.coprime_dvd_right (by decide : 2 ∣ 6)).symm
    fin_cases i
    · exact Nat.coprime_one_left m
    · exact h2
    · exact (co.coprime_dvd_right (by decide : 3 ∣ 6)).symm
    · exact (Nat.coprime_pow_left_iff (by decide : 0 < 2) 2 m).mpr h2
    · exact (show Nat.Prime 5 by decide).coprime_iff_not_dvd.mpr h5
  · intro i j hij
    simpa only [add_sub_add_right_eq_sub] using diff i j hij

-- For a nontrivial 3- or 5-power factor use five nonzero field points.
private lemma scale_points (p a m : ℕ) (hp : Nat.Prime p) (large : 3 ≤ p)
    (ha : a = 0 ∨ 2 ≤ a) (hm : Six m) : Six (p^a*m) := by
  rcases ha with rfl | ha
  · simpa using hm
  classical
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let K := GaloisField p a
  let _ : Fintype K := Fintype.ofFinite _
  have ck : Fintype.card K = p^a := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card p a (by omega)
  have hsize : 6 ≤ Fintype.card K := by
    rw [ck]
    exact le_trans (by decide : 6 ≤ 3^2)
      (le_trans (Nat.pow_le_pow_left large 2) (Nat.pow_le_pow_right hp.pos ha))
  have enough : Fintype.card (Fin 5) ≤ Fintype.card {x : K // x ≠ 0} := by
    change Fintype.card (Fin 5) ≤ Fintype.card {x : K // ¬ x = 0}
    rw [Fintype.card_fin, Fintype.card_subtype_compl (fun x : K => x = 0),
      Fintype.card_subtype_eq]
    omega
  obtain ⟨u⟩ : Nonempty (Fin 5 ↪ {x : K // x ≠ 0}) :=
    Function.Embedding.nonempty_of_card_le enough
  obtain ⟨Y,r,f,cy,t,hu,ht⟩ := hm
  let _ := r
  let _ := f
  refine ⟨K × Y, inferInstance, inferInstance, by rw [Fintype.card_prod, ck, cy],
    fun i => ((u i).val, t i), ?_, ?_⟩
  · intro i
    exact Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr (u i).property, hu i⟩
  · intro i j ij
    have ne : (u i).val ≠ (u j).val := fun h => ij (u.injective (Subtype.ext h))
    exact Prod.isUnit_iff.mpr ⟨isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne), ht i j ij⟩

end OACrossPoints

open OACrossPoints in
theorem oa_six_points {y : ℕ} (hy : 7 ≤ y) (oy : Odd y)
    (h3 : ¬ 3 ∣ y ∨ 9 ∣ y) (h5 : ¬ 5 ∣ y ∨ 25 ∣ y) :
    ∃ (Y : Type) (r : CommRing Y) (f : Fintype Y), letI := r; letI := f;
      Fintype.card Y = y ∧ ∃ t : Fin 5 → Y,
        (∀ i, IsUnit (t i)) ∧ (∀ i j, i ≠ j → IsUnit (t i - t j)) := by
  obtain ⟨a,k,h,_,hk3,hk6⟩ := OAweave.split_odd (by omega : 5 ≤ y) oy
  have ha : a = 0 ∨ 2 ≤ a := by
    by_contra! bad
    rw [show a = 1 by omega, pow_one] at h
    rcases h3 with h3 | h3 <;> omega
  have hk5 : ¬ 5 ∣ k ∨ 25 ∣ k := by
    rcases h5 with h5 | h5
    · exact .inl (fun e => h5 (h.symm ▸ dvd_mul_of_dvd_right e _))
    · have cop : Nat.Coprime 25 (3^a) := Nat.Coprime.pow_right a (by decide)
      exact .inr (cop.dvd_of_dvd_mul_left (h ▸ h5))
  obtain ⟨b,m,hm5,hk⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show k ≠ 0 by omega) 5 (by decide)
  have hb : b = 0 ∨ 2 ≤ b := by
    by_contra! bad
    rw [show b = 1 by omega, pow_one] at hk
    rcases hk5 with hk5 | hk5 <;> omega
  have hm6 : m.Coprime 6 := hk6.coprime_dvd_left (by rw [hk]; exact dvd_mul_left _ _)
  change Six y
  rw [h, hk]
  exact scale_points 3 a _ Nat.prime_three (by decide) ha
    (scale_points 5 b m (by decide) (by decide) hb (mod_points m hm6 hm5))

set_option maxHeartbeats 1200000

namespace OABatches
open Finset
noncomputable section

-- Both axes have a distinguished empty line. There are a rows carrying
-- one label each and c further empty rows. The numbers of columns with
-- one, two and three labels are b, d and e, respectively.
private abbrev Row (a c : ℕ) := Option (Fin a ⊕ Fin c)
private abbrev Col (b d e : ℕ) := Option (Fin b ⊕ Fin d ⊕ Fin e)
private abbrev Single (a b : ℕ) := Fin a ⊕ Fin b
private abbrev Multiple (d e : ℕ) := (Fin d ⊕ Fin d) ⊕ (Fin e ⊕ Fin e ⊕ Fin e)
private abbrev Label (a b d e : ℕ) := Single a b ⊕ Multiple d e

variable {a b c d e : ℕ}

private def row : Row a c → Finset (Label a b d e)
  | some (.inl i) => {.inl (.inl i)}
  | _ => ∅

private def col : Col b d e → Finset (Label a b d e)
  | some (.inl j) => {.inl (.inr j)}
  | some (.inr (.inl k)) =>
      {.inr (.inl (.inl k)), .inr (.inl (.inr k))}
  | some (.inr (.inr l)) =>
      {.inr (.inr (.inl l)), .inr (.inr (.inr (.inl l))), .inr (.inr (.inr (.inr l)))}
  | none => ∅

private def grid (x : Row a c) (y : Col b d e) : Finset (Label a b d e) :=
  row x ∪ col y

private def site : Label a b d e → Row a c ⊕ Col b d e
  | .inl (.inl i) => .inl (some (.inl i))
  | .inl (.inr j) => .inr (some (.inl j))
  | .inr (.inl (.inl k)) | .inr (.inl (.inr k)) => .inr (some (.inr (.inl k)))
  | .inr (.inr (.inl l)) | .inr (.inr (.inr (.inl l))) | .inr (.inr (.inr (.inr l))) =>
      .inr (some (.inr (.inr l)))

private lemma mem_row (x : Row a c) (h : Label a b d e) :
    h ∈ row x ↔ site h = .inl x := by
  rcases x with _ | (i | v) <;>
    rcases h with (p | q) | ((r | s) | (t | u | w)) <;>
    simp [row, site]

private lemma mem_col (y : Col b d e) (h : Label a b d e) :
    h ∈ col y ↔ site (c := c) h = .inr y := by
  rcases y with _ | (j | k | l) <;>
    rcases h with (p | q) | ((r | s) | (t | u | w)) <;>
    simp [col, site]

private lemma mem_grid (x : Row a c) (y : Col b d e) (h : Label a b d e) :
    h ∈ grid x y ↔ site (c := c) h = .inl x ∨ site (c := c) h = .inr y := by
  rw [grid, mem_union, mem_row, mem_col (c := c)]

private lemma bound (hae : a = 0 ∨ e = 0) (x : Row a c) (y : Col b d e) :
    (grid x y).card ≤ 3 := by
  rcases x with _ | (i | v) <;> rcases y with _ | (j | k | l) <;>
    simp [grid, row, col, singleton_union]
  have hi := i.isLt
  have hl := l.isLt
  omega

private def spot : Single a b → Row a c × Col b d e
  | .inl i => (some (.inl i), none)
  | .inr j => (none, some (.inl j))

private lemma singleton_iff {α : Type} (s : Finset α) (z : α) :
    s = {z} ↔ s.card = 1 ∧ z ∈ s := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h, hz⟩
    obtain ⟨w, rfl⟩ := card_eq_one.mp h
    rw [mem_singleton.mp hz]

private lemma exposed (hbc : b = 0 ∨ c = 0) (x : Row a c) (y : Col b d e)
    (h : Single a b) :
    grid x y = {.inl h} ↔ (x,y) = spot h := by
  rw [singleton_iff]
  rcases h with p | q <;> rcases x with _ | (i | v) <;> rcases y with _ | (j | k | l) <;>
    simp [grid, row, col, singleton_union, spot, eq_comm]
  have hj := j.isLt
  have hv := v.isLt
  omega

private lemma covered (x : Row a c) (y : Col b d e) (h : Multiple d e) :
    grid x y ≠ {.inr h} := by
  rw [Ne, singleton_iff]
  rcases x with _ | (i | v) <;> rcases y with _ | (j | k | l) <;>
    simp [grid, row, col, singleton_union]

-- In the fourth profile all rows are occupied, so a column with just
-- one label can never expose it. Only the empty column exposes labels.
private abbrev FullCol (b d : ℕ) := Option (Fin b ⊕ Fin d)
private abbrev Rest (b d : ℕ) := Fin b ⊕ Fin d ⊕ Fin d

private def columnOf : Rest b d → FullCol b d
  | .inl i => some (.inl i)
  | .inr (.inl j) | .inr (.inr j) => some (.inr j)

section
variable {Y : Type} [DecidableEq Y]

private def filled (x : Y) : FullCol b d → Finset (Y ⊕ Rest b d)
  | none => {.inl x}
  | some (.inl i) => {.inl x, .inr (.inl i)}
  | some (.inr j) => {.inl x, .inr (.inr (.inl j)), .inr (.inr (.inr j))}

private lemma filled_bound (x : Y) (z : FullCol b d) :
    (filled x z).card ≤ 3 := by
  rcases z with _ | (i | j) <;> simp [filled]

private lemma filled_row (x : Y) (z : FullCol b d) (i : Y) :
    Sum.inl i ∈ filled x z ↔ x = i := by
  rcases z with _ | (j | k) <;> simp [filled, eq_comm]

private lemma filled_col (x : Y) (z : FullCol b d) (h : Rest b d) :
    Sum.inr h ∈ filled x z ↔ z = columnOf h := by
  rcases h with p | q | s <;> rcases z with _ | (j | k) <;>
    simp [filled, columnOf, eq_comm]

private lemma filled_single (x : Y) (z : FullCol b d) (i : Y) :
    filled x z = {.inl i} ↔ x = i ∧ z = none := by
  rw [singleton_iff]
  rcases z with _ | (j | k) <;> simp [filled, eq_comm]

private lemma filled_not_single (x : Y) (z : FullCol b d) (h : Rest b d) :
    filled x z ≠ {.inr h} := by
  rw [Ne, singleton_iff]
  rcases z with _ | (j | k) <;> simp [filled]

end

private lemma full_rows {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {r : ℕ}
    (hr : 1 ≤ r) (hy : r + 2 ≤ Fintype.card Y)
    (hw : Fintype.card H = 2 * (Fintype.card Y - 1) + r) (P : Finset H)
    (hp : P.card = Fintype.card Y) :
    ∃ S : Y → Y → Finset H, (∀ a b, (S a b).card ≤ 3) ∧
      (∀ h, (∃ x, ∀ a b, h ∈ S a b ↔ a = x) ∨ (∃ y, ∀ a b, h ∈ S a b ↔ b = y)) ∧
      (∀ h, if h ∈ P then ∃! p : Y × Y, S p.1 p.2 = {h} else ∀ a b, S a b ≠ {h}) := by
  classical
  let b := Fintype.card Y - r
  let d := r - 1
  let Z : Y ≃ FullCol b d := Fintype.equivOfCardEq (by
    simp only [FullCol, Fintype.card_option, Fintype.card_sum, Fintype.card_fin, b, d]
    omega)
  have cp : Fintype.card {h : H // h ∈ P} = P.card := Fintype.card_coe P
  let s : Y ≃ {h : H // h ∈ P} := Fintype.equivOfCardEq (by rw [cp, hp])
  let m : Rest b d ≃ {h : H // h ∉ P} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun h : H => h ∈ P), cp]
    simp only [Rest, Fintype.card_sum, Fintype.card_fin, b, d]
    omega)
  let f : Y ⊕ Rest b d ≃ H := (s.sumCongr m).trans (Equiv.sumCompl (fun h => h ∈ P))
  let S (x y : Y) := (filled x (Z y)).map f.toEmbedding
  have member (x y : Y) (z : Y ⊕ Rest b d) : f z ∈ S x y ↔ z ∈ filled x (Z y) :=
    Finset.mem_map' f.toEmbedding
  have eq (x y : Y) (z : Y ⊕ Rest b d) : S x y = {f z} ↔ filled x (Z y) = {z} := by
    change (filled x (Z y)).map f.toEmbedding = ({f.toEmbedding z} : Finset H) ↔ _
    rw [← Finset.map_singleton, Finset.map_inj]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x y
    simpa only [S, Finset.card_map] using filled_bound x (Z y)
  · intro h
    obtain ⟨z,rfl⟩ := f.surjective h
    rcases z with i | j
    · exact Or.inl ⟨i, fun x y => (member x y _).trans (filled_row x (Z y) i)⟩
    · refine Or.inr ⟨Z.symm (columnOf j), ?_⟩
      intro x y
      rw [member, filled_col, Z.eq_symm_apply]
  · intro h
    obtain ⟨z,rfl⟩ := f.surjective h
    rcases z with i | j
    · have hi : f (.inl i) ∈ P := (s i).property
      rw [if_pos hi]
      simp only [eq, filled_single]
      refine ⟨(i, Z.symm none), ⟨rfl, Z.apply_symm_apply _⟩, ?_⟩
      intro p h
      exact Prod.ext h.1 (Z.eq_symm_apply.mpr h.2)
    · have hj : f (.inr j) ∉ P := (m j).property
      rw [if_neg hj]
      intro x y hxy
      exact filled_not_single _ _ j ((eq x y _).mp hxy)

end
end OABatches

open OABatches in
theorem oa_cross_batches {Y H : Type} [Fintype Y] [Fintype H] [DecidableEq H] {r : ℕ}
    (hr : 1 ≤ r) (hy : r + 2 ≤ Fintype.card Y)
    (hw : Fintype.card H = 2 * (Fintype.card Y - 1) + r) (P : Finset H)
    (hp : P.card = 0 ∨ P.card = r ∨ P.card = Fintype.card H - 2*r ∨ P.card = Fintype.card Y) :
    ∃ S : Y → Y → Finset H, (∀ a b, (S a b).card ≤ 3) ∧
      (∀ h, (∃ x, ∀ a b, h ∈ S a b ↔ a = x) ∨ (∃ y, ∀ a b, h ∈ S a b ↔ b = y)) ∧
      (∀ h, if h ∈ P then ∃! p : Y × Y, S p.1 p.2 = {h} else ∀ a b, S a b ≠ {h}) := by
  classical
  by_cases hfull : P.card = Fintype.card Y
  · exact full_rows hr hy hw P hfull
  have hp : P.card = 0 ∨ P.card = r ∨ P.card = Fintype.card H - 2*r := by omega
  have sizes : ∃ a b c d e : ℕ, a + c + 1 = Fintype.card Y ∧
      b + d + e + 1 = Fintype.card Y ∧ a + b = P.card ∧
      2*d + 3*e = Fintype.card H - P.card ∧ (a = 0 ∨ e = 0) ∧ (b = 0 ∨ c = 0) := by
    rcases hp with hp | hp | hp
    · exact ⟨0,0,Fintype.card Y - 1,Fintype.card Y - 1 - r,r,by omega⟩
    · exact ⟨r,0,Fintype.card Y - 1 - r,Fintype.card Y - 1,0,by omega⟩
    · exact ⟨Fintype.card Y - 1,Fintype.card Y - 1 - r,0,r,0,by omega⟩
  obtain ⟨a,b,c,d,e,hx,hy',hs,hm,hae,hbc⟩ := sizes
  let X : Y ≃ Row a c := Fintype.equivOfCardEq (by
    simp only [Row, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega)
  let Z : Y ≃ Col b d e := Fintype.equivOfCardEq (by
    simp only [Col, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega)
  have cp : Fintype.card {h : H // h ∈ P} = P.card := Fintype.card_coe P
  let s : Single a b ≃ {h : H // h ∈ P} := Fintype.equivOfCardEq (by
    rw [cp]
    simp [Single, hs])
  let m : Multiple d e ≃ {h : H // h ∉ P} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl (fun h : H => h ∈ P), cp]
    simp only [Multiple, Fintype.card_sum, Fintype.card_fin]
    omega)
  let f : Label a b d e ≃ H := (s.sumCongr m).trans (Equiv.sumCompl (fun h => h ∈ P))
  let S (x y : Y) := (grid (X x) (Z y)).map f.toEmbedding
  have member (x y : Y) (z : Label a b d e) : f z ∈ S x y ↔
      site (c := c) z = .inl (X x) ∨ site (c := c) z = .inr (Z y) :=
    (Finset.mem_map' f.toEmbedding).trans (mem_grid _ _ _)
  have eq (x y : Y) (z : Label a b d e) : S x y = {f z} ↔ grid (X x) (Z y) = {z} := by
    change (grid (X x) (Z y)).map f.toEmbedding = ({f.toEmbedding z} : Finset H) ↔ _
    rw [← Finset.map_singleton, Finset.map_inj]
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x y
    simpa only [S, Finset.card_map] using bound hae (X x) (Z y)
  · intro h
    obtain ⟨z,rfl⟩ := f.surjective h
    cases hz : site (c := c) z with
    | inl i =>
      refine Or.inl ⟨X.symm i, ?_⟩
      intro x y
      rw [member, hz]
      simpa [eq_comm] using (X.eq_symm_apply (x := i) (y := x)).symm
    | inr j =>
      refine Or.inr ⟨Z.symm j, ?_⟩
      intro x y
      rw [member, hz]
      simpa [eq_comm] using (Z.eq_symm_apply (x := j) (y := y)).symm
  · intro h
    obtain ⟨z,rfl⟩ := f.surjective h
    rcases z with i | j
    · have hi : f (.inl i) ∈ P := (s i).property
      rw [if_pos hi]
      simp only [eq, exposed hbc]
      exact (X.prodCongr Z).bijective.existsUnique (spot i)
    · have hj : f (.inr j) ∉ P := (m j).property
      rw [if_neg hj]
      intro x y hxy
      exact covered _ _ j ((eq x y _).mp hxy)

namespace OAcross
open scoped Classical
noncomputable section

variable {H Y : Type} [Fintype H] [DecidableEq H] [Fintype Y] [CommRing Y]

omit [DecidableEq H] in
lemma partition {r : ℕ} (hle : 2*r ≤ Fintype.card H) :
    ∃ P : Fin 3 → Finset H, (∀ a, ∃! j, a ∈ P j) ∧
      (∀ j, (P j).card = r ∨ (P j).card = Fintype.card H - 2*r) := by
  let n := Fintype.card H - 2*r
  let D := Fin r ⊕ Fin r ⊕ Fin n
  let e : D ≃ H := Fintype.equivOfCardEq (by
    simp only [D,n,Fintype.card_sum,Fintype.card_fin]
    omega)
  let group : D → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 2))
  let P (i : Fin 3) := Finset.univ.filter fun h => group (e.symm h) = i
  have mem (a : H) (j : Fin 3) : a ∈ P j ↔ group (e.symm a) = j := by simp [P]
  refine ⟨P,fun a => ⟨_, (mem _ _).mpr rfl, fun j hj => ((mem _ _).mp hj).symm⟩,?_⟩
  intro j
  have count {n : ℕ} (f : Fin n → D) (hi : Function.Injective f)
      (h : ∀ x, group x = j ↔ ∃ i, f i = x) : (P j).card = n := by
    let l : Fin n ↪ H := ⟨e ∘ f, e.injective.comp hi⟩
    have eq : P j = Finset.univ.map l := by
      ext a
      simp only [mem,h,Finset.mem_map,Finset.mem_univ,true_and]
      simp only [l,Function.Embedding.coeFn_mk,Function.comp_apply,← Equiv.eq_symm_apply]
    rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]
  fin_cases j
  · left
    apply count (n := r) (fun i => Sum.inl i) Sum.inl_injective
    rintro (a|b|c) <;> simp [group]
  · left
    apply count (n := r) (fun i => Sum.inr (Sum.inl i)) (Sum.inr_injective.comp Sum.inl_injective)
    rintro (a|b|c) <;> simp [group]
    grind
  · right
    apply count (n := n) (fun i => Sum.inr (Sum.inr i)) (Sum.inr_injective.comp Sum.inr_injective)
    rintro (a|b|c) <;> simp [group]
    grind

lemma cross {r : ℕ} (hr : 1 ≤ r) (hy : r + 2 ≤ Fintype.card Y)
    (hw : Fintype.card H = 2 * (Fintype.card Y - 1) + r)
    (t : I → Y) (hu : ∀ i, IsUnit (t i)) (ht : ∀ i j, i ≠ j → IsUnit (t i - t j))
    (P : Finset H) (hp : P.card = 0 ∨ P.card = r ∨ P.card = Fintype.card H - 2*r ∨ P.card = Fintype.card Y) :
    layout (Y × F11) Finset.univ (matchRule P) := by
  obtain ⟨u,h0,ha,hb,hc⟩ := oa_cross_projection t hu ht
  obtain ⟨S,sc,line,alone⟩ := oa_cross_batches (Y := Y) hr hy hw P hp
  let W (d : Y × Y × Y) := S d.1 d.2.1
  refine stack (u := u) (S := W) (L := fun d => single (W d)) h0 ?_ ?_
    (fun d => small oa_eleven_stars (W d) (sc _ _))
  · intro j k jk a x y
    rcases line a with ⟨c,hc⟩|⟨c,hc⟩
    · simp only [W,hc]
      exact ha j k jk c x y
    · simp only [W,hc]
      exact hb j k jk c x y
  intro i j k _ _ _ h b z
  have eh : ∀ d, W d = {h} → h ∈ P := by
    intro d he
    by_contra hn
    have ha := alone h
    rw [if_neg hn] at ha
    exact ha d.1 d.2.1 he
  refine ⟨fun d h' => ⟨h'.1.2,eh d h'.1.1⟩,?_⟩
  rintro ⟨rfl,hh⟩
  have singleton := alone h
  rw [if_pos hh] at singleton
  obtain ⟨p,hp,up⟩ := singleton
  have iff' (d : Y × Y × Y) : W d = {h} ↔ (d.1,d.2.1) = p := by
    refine ⟨fun h => up _ h,?_⟩
    intro he
    change (fun t : Y × Y => S t.1 t.2 = {h}) (d.1,d.2.1)
    rw [he]
    exact hp
  simp only [single,and_true,iff']
  exact hc k p z

end
end OAcross

theorem oa_three_five_three_batches {y g w : ℕ} (hy : 7 ≤ y) (oy : Odd y)
    (y3 : ¬ 3 ∣ y ∨ 9 ∣ y) (y5 : ¬ 5 ∣ y ∨ 25 ∣ y)
    (low : 2*y-1 ≤ w) (high : w ≤ 3*y-4) (ow : Odd w) (w3 : ¬ 3 ∣ w ∨ 9 ∣ w)
    (hg : 3*w ≤ g) (og : Odd g) (g3 : ¬ 3 ∣ g ∨ 9 ∣ g) :
    has_index_one_oa 3 5 (11*y*g+w) := by
  classical
  obtain ⟨Y,cY,fY,cy,t,hu,ht⟩ := oa_six_points hy oy y3 y5
  obtain ⟨H,cH,fH,ch,s,hs⟩ := OAweave.oddLabels (by omega) ow w3
  obtain ⟨G,cG,fG,cg,v,hv⟩ := OAweave.oddLabels (by omega) og g3
  let _ := cY
  let _ := fY
  let _ := cH
  let _ := fH
  let _ := cG
  let _ := fG
  let r := w - 2*(y-1)
  have hr : 1 ≤ r := by unfold r; omega
  have ry : r + 2 ≤ Fintype.card Y := by unfold r; omega
  have hw : Fintype.card H = 2 * (Fintype.card Y - 1) + r := by unfold r; omega
  obtain ⟨P,hp,sizes⟩ := OAcross.partition (H := H) (r := r) (by omega)
  have star : OAcross.layout (Y × OAcross.F11) (Finset.univ : Finset H) OAcross.never := by
    have eq : OAcross.matchRule (∅ : Finset H) = OAcross.never := by
      funext i a j b
      simp [OAcross.matchRule,OAcross.never]
    rw [← eq]
    exact OAcross.cross hr ry hw t hu ht _ (Or.inl rfl)
  have cf : Fintype.card (Y × OAcross.F11) = 11*y := by rw [Fintype.card_prod,cy,ZMod.card,mul_comm]
  have base : has_index_one_oa 3 5 (Fintype.card (Y × OAcross.F11)) := by
    rw [cf]
    exact has_index_one_oa_three_five_odd (by omega) ((by decide : Odd 11).mul oy)
  have ho : has_index_one_oa 3 5 (Fintype.card H) := by
    rw [ch]
    exact has_index_one_oa_three_five_odd (by omega) ow
  have result := OAcross.outer hp star
    (fun j => OAcross.cross hr ry hw t hu ht _ (by have := sizes j; tauto)) base ho
    (by rw [ch,cg,Fintype.card_fin]; omega) v hv s hs
  rwa [cf,cg,ch] at result
