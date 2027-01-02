import AFTD.Prelude
import AFTD.Kb.Tcs.UlamAnchorGapCoupling
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamOrderedGapSupport
import AFTD.Kb.Tcs.UlamUnitShiftEmbedding

/-!
# ulam_marker_embedding

Topic: combinatorics   Node: fac4cf3f629c

Provenance: helper lemma. IN-3959, toward ulam_three_regular_slices for OP-4544, arXiv:2403.02276. See state/campaigns/ulam_anticode_conjecture/deterministic-3959.md and cells-3959.md.

For any two-color partition of the anchors into opposite orders, all the selected gap pairs of UGapBlock.support can be represented at once with one marker per colored pair. There are injective rational ties on the union of anchors and markers and nonnegative integer rows below the enlarged size. Sorting by row plus tie gives the first order and sorting by row plus a zero-one shift plus tie gives the reflected second order, with each marker in its prescribed gaps.
-/

set_option maxHeartbeats 1700000
namespace UInsert
open UBound UGap Finset
open scoped Classical
noncomputable section
variable {n d : ℕ} {a b : Word n} {r : Fin n → ℕ}


abbrev Marker (a b : Word n) (r : Fin n → ℕ) (d : ℕ) :=
  {z : Gap n × Gap n × Fin d // UGapBlock.support a b r d z.1 z.2.1 z.2.2.val}

def left (a b : Word n) (r : Fin n → ℕ) (d : ℕ) :
    Fin n ⊕ Marker a b r d → ℕ ×ₗ ℕ ×ₗ ℕ
  | .inl x => toLex (2 * pos a x + 1, toLex (0, 0))
  | .inr z => toLex (2 * z.val.1.val, toLex (n - z.val.2.1.val, z.val.2.2.val))

def right (a b : Word n) (r : Fin n → ℕ) (d : ℕ) :
    Fin n ⊕ Marker a b r d → ℕ ×ₗ ℕ ×ₗ ℕ
  | .inl x => toLex (2 * pos b x + 1, toLex (0, 0))
  | .inr z => toLex (2 * z.val.2.1.val, toLex (n - z.val.1.val, z.val.2.2.val))

lemma left_inj : Function.Injective (left a b r d) := by
  rintro (x | z) (y | w) h
  · have e : 2 * pos a x + 1 = 2 * pos a y + 1 :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    have p : pos a x = pos a y := by omega
    exact congrArg Sum.inl (a.symm.injective (Fin.ext p))
  · have e : 2 * pos a x + 1 = 2 * w.val.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    omega
  · have e : 2 * z.val.1.val = 2 * pos a y + 1 :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    omega
  · have ei : 2 * z.val.1.val = 2 * w.val.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    have ej : n - z.val.2.1.val = n - w.val.2.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex k).2).1) h
    have ec : z.val.2.2.val = w.val.2.2.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex k).2).2) h
    have hz := z.val.2.1.isLt
    have hw := w.val.2.1.isLt
    apply congrArg Sum.inr
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ec)) <;> omega

lemma right_inj : Function.Injective (right a b r d) := by
  rintro (x | z) (y | w) h
  · have e : 2 * pos b x + 1 = 2 * pos b y + 1 :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    have p : pos b x = pos b y := by omega
    exact congrArg Sum.inl (b.symm.injective (Fin.ext p))
  · have e : 2 * pos b x + 1 = 2 * w.val.2.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    omega
  · have e : 2 * z.val.2.1.val = 2 * pos b y + 1 :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    omega
  · have ej : 2 * z.val.2.1.val = 2 * w.val.2.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex k).1) h
    have ei : n - z.val.1.val = n - w.val.1.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex k).2).1) h
    have ec : z.val.2.2.val = w.val.2.2.val :=
      congrArg (fun k : ℕ ×ₗ ℕ ×ₗ ℕ => (ofLex (ofLex k).2).2) h
    have hz := z.val.1.isLt
    have hw := w.val.1.isLt
    apply congrArg Sum.inr
    apply Subtype.ext
    refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ec)) <;> omega

def shade (a b : Word n) (r : Fin n → ℕ) (d : ℕ) :
    Fin n ⊕ Marker a b r d → ℕ
  | .inl x => r x
  | .inr z => z.val.2.2.val

lemma opp (hr : Ranked a b d r) (x y : Fin n ⊕ Marker a b r d)
    (h : shade a b r d x = shade a b r d y) (lt : left a b r d x < left a b r d y) :
    right a b r d y < right a b r d x := by
  rcases x with x | z <;> rcases y with y | w <;>
    simp only [shade, left, right, Prod.Lex.toLex_lt_toLex] at h lt ⊢
  · have ax : pos a x < pos a y := by omega
    have byx := hr.2 x y h ax
    omega
  · have legal := w.property.2.1 x h
    omega
  · have legal := z.property.2.1 y h.symm
    omega
  · have hw : UGapBlock.support a b r d w.val.1 w.val.2.1 z.val.2.2.val := by
      rw [h]
      exact w.property
    by_cases hi : z.val.1.val < w.val.1.val
    · have hj : w.val.2.1.val ≤ z.val.2.1.val := UGapBlock.ordered z.property hw hi
      have bound := w.val.1.isLt
      omega
    omega


lemma sortBy {X : Type} [Fintype X] {m : ℕ} (f : X ≃ Fin m)
    (s : X → ℕ ×ₗ ℕ ×ₗ ℕ) (hs : Function.Injective s) :
    ∃ a : Word m, ∀ x y, pos a (f x) < pos a (f y) ↔ s x < s y := by
  let z := s ∘ f.symm
  have hz : Function.Injective z := hs.comp f.symm.injective
  refine ⟨Tuple.sort z, ?_⟩
  intro x y
  have h := (Tuple.monotone_sort z).strictMono_of_injective
    (hz.comp (Tuple.sort z).injective)
  simpa only [UBound.pos, z, Function.comp_apply, Equiv.apply_symm_apply,
    Equiv.symm_apply_apply, Fin.lt_def] using
    (h.lt_iff_lt (a := (Tuple.sort z).symm (f x)) (b := (Tuple.sort z).symm (f y))).symm

lemma short {X : Type} [Fintype X] {m d : ℕ} (f : X ≃ Fin m)
    (a b : Word m) (r : X → ℕ) (hr : ∀ x, r x < d)
    (opp : ∀ x y, r x = r y → pos a (f x) < pos a (f y) → pos b (f y) < pos b (f x)) :
    ulam_lcs m a b ≤ d := by
  unfold ulam_lcs
  apply Finset.sup_le
  intro S hS
  have same : Same a b S := (mem_filter.mp hS).2
  let c (i : Fin m) := r (f.symm i)
  have rev (i j : Fin m) (eq : c i = c j) : pos a i < pos a j → pos b j < pos b i := by
    simpa only [Equiv.apply_symm_apply] using opp (f.symm i) (f.symm j) eq
  have inj : Set.InjOn c (S : Set (Fin m)) := by
    intro i hi j hj eq
    rcases lt_trichotomy (pos a i) (pos a j) with lt | e | gt
    · exact (lt_asymm ((same i hi j hj).mp lt) (rev i j eq lt)).elim
    · exact a.symm.injective (Fin.ext e)
    · exact (lt_asymm ((same j hj i hi).mp gt) (rev j i eq.symm gt)).elim
  have sub : S.image c ⊆ range d :=
    image_subset_iff.mpr fun i _ => mem_range.mpr (hr (f.symm i))
  simpa only [card_image_of_injOn inj, card_range] using card_le_card sub


abbrev Letters (a b : Word n) (r : Fin n → ℕ) (d : ℕ) :=
  Fin n ⊕ Marker a b r d

lemma realize (hr : Ranked a b d r) :
    ∃ (m : ℕ) (f : Letters a b r d ≃ Fin m) (a' b' : Word m),
      ulam_lcs m a' b' ≤ d ∧
      (∀ x y, pos a' (f x) < pos a' (f y) ↔ left a b r d x < left a b r d y) ∧
      ∀ x y, pos b' (f x) < pos b' (f y) ↔ right a b r d x < right a b r d y := by
  let f := Fintype.equivFin (Letters a b r d)
  obtain ⟨a',ha⟩ := sortBy f (left a b r d) left_inj
  obtain ⟨b',hb⟩ := sortBy f (right a b r d) right_inj
  refine ⟨_,f,a',b',short f a' b' (shade a b r d) ?_ ?_,ha,hb⟩
  · rintro (x | e)
    · exact hr.1 x
    exact e.val.2.2.isLt
  exact fun x y eq lt => (hb _ _).2 (opp hr x y eq ((ha _ _).1 lt))

end
end UInsert
open UInsert UBound UGap
open scoped Classical

theorem ulam_marker_embedding {n : ℕ} {a b : UBound.Word n} {r : Fin n → ℕ}
    (hr : UGap.Ranked a b 2 r) :
    ∃ (s e : UInsert.Letters a b r 2 → ℕ) (u : UInsert.Letters a b r 2 → ℚ),
      let X := fun i => (s i:ℚ)+u i
      let Y := fun i => ((s i+e i : ℕ):ℚ)+u i
      (∀ i, s i < Fintype.card (UInsert.Letters a b r 2) ∧ e i ≤ 1 ∧ 0 < u i ∧ u i < 1) ∧
      Function.Injective u ∧
      (∀ x y : Fin n, (UBound.pos a x < UBound.pos a y ↔ X (.inl x) < X (.inl y)) ∧
        (UBound.pos b x < UBound.pos b y ↔ Y (.inl y) < Y (.inl x))) ∧
      ∀ (x : Fin n) (z : UInsert.Marker a b r 2),
        (UBound.pos a x < z.val.1.val ↔ X (.inl x) < X (.inr z)) ∧
        (UBound.pos b x < z.val.2.1.val ↔ Y (.inr z) < Y (.inl x)) := by
  obtain ⟨m,f,v,w,h,ha,hb⟩ := UInsert.realize hr
  obtain ⟨s,e,u,hs,hu,hv,hw⟩ := ulam_unit_shift_embedding v w h
  refine ⟨s ∘ f,e ∘ f,u ∘ f,?_,hu.comp f.injective,?_,?_⟩
  · intro i
    refine ⟨?_,(hs (f i)).2⟩
    rw [Fintype.card_congr f, Fintype.card_fin]
    exact lt_of_le_of_lt (hs (f i)).1 (v.symm (f i)).isLt
  · intro i j
    constructor
    · refine Iff.trans ?_ ((ha (.inl i) (.inl j)).symm.trans (hv _ _))
      simp only [UInsert.left, Prod.Lex.toLex_lt_toLex]
      omega
    refine Iff.trans ?_ ((hb (.inl i) (.inl j)).symm.trans (hw _ _))
    simp only [UInsert.right, Prod.Lex.toLex_lt_toLex]
    omega
  intro i z
  constructor
  · refine Iff.trans ?_ ((ha (.inl i) (.inr z)).symm.trans (hv _ _))
    simp only [UInsert.left, Prod.Lex.toLex_lt_toLex]
    omega
  refine Iff.trans ?_ ((hb (.inl i) (.inr z)).symm.trans (hw _ _))
  simp only [UInsert.right, Prod.Lex.toLex_lt_toLex]
  omega
