import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity

/-!
# ef1_four_active_spare_alternation

Topic: fair_division   Node: 27af4772be1c

Provenance: helper lemma. Section 8, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. The source treats three agents and asks about four or more. The two covered seats test is an intermediate step toward ef1_four_vacancy_second_round with three independent observers. Intersection and union of possible spare-label sets over active refinements, using ef1_four_two_erasure_flags. The presence of all labels alone is insufficient in experiment 87192 and the lack of a common label is insufficient in 87195.

For n any natural number consider partial assignments of n+7 items to four slots. Let L be a coloring by slots equivariant under translations of the slots by the four-element group on assignments with at least one filled item. Let Active be any translation-invariant property of partial assignments. For every complete assignment F and six distinct items a,b,c,d,e,f for which the EfCycle coefficient of F on their set and the weighted parity EfTests.oddLower of L at F in that order are both nonzero, assume the partial assignment left by erasing a,b,c is active. On active partial assignments r let S r be a nonempty proper set of colors that translates equivariantly. Then there exist such six distinct items in order and such a complete F with both quantities nonzero so that, for each color i, some active refinement r of the partial assignment left by erasing all six has i in S r and some active refinement omits i from its S set. A refinement preserves all filled entries.
-/

namespace EfAlt
open EfTests EfCycle EfBox Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

variable {n : ℕ}

/-- Refinement preserves all already filled entries. -/
def Refines (r p : B n) := ∀ j x, p j = some x → r j = some x

lemma Refines.refl (p : B n) : Refines p p := fun _ _ h => h

lemma Refines.trans {r p q : B n} (rp : Refines r p) (pq : Refines p q) :
    Refines r q := fun j x h => rp j x (pq j x h)

lemma Refines.shifted {r p : B n} (rp : Refines r p) (g : Col) :
    Refines (shift g r) (shift g p) := by
  intro j x hx
  have e : r j = p j := by
    cases h : p j with
    | none => simp [shift,h] at hx
    | some y => exact rp j y h
  simpa only [shift,e] using hx

lemma mark_refines (F : Pos n) (s : Finset (Item n)) (a : Item n) :
    Refines (mark F s) (mark F (insert a s)) := by
  intro j x h
  by_cases e : j ∈ insert a s
  · rw [mark,if_pos e] at h
    cases h
  have ne : j ∉ s := fun hj => e (mem_insert_of_mem hj)
  simpa only [mark,if_neg e,if_neg ne] using h

lemma shift_twice (g : Col) (p : B n) : shift g (shift g p) = p := by
  funext j
  change ((p j).map (move g)).map (move g) = p j
  cases p j <;> simp [invol]

/-- The union taken over all active refinements. -/
def occurs (A : B n → Prop) (S : B n → Col → Prop) (p : B n) (i : Col) :=
  ∃ r, A r ∧ Refines r p ∧ S r i

variable {A : B n → Prop} {S : B n → Col → Prop}

lemma occurs_mono {p q : B n} (pq : Refines p q) {i : Col}
    (h : occurs A S p i) : occurs A S q i := by
  obtain ⟨r,hr,rp,hi⟩ := h
  exact ⟨r,hr,rp.trans pq,hi⟩

lemma occurs_shift (stable : ∀ g p, A (shift g p) ↔ A p)
    (eqv : ∀ g p, A p → ∀ i, S (shift g p) (move g i) ↔ S p i)
    (g : Col) (p : B n) (i : Col) :
    occurs A S (shift g p) (move g i) ↔ occurs A S p i := by
  have forward (q : B n) (j : Col) (h : occurs A S q j) :
      occurs A S (shift g q) (move g j) := by
    obtain ⟨r,hr,rq,hj⟩ := h
    exact ⟨shift g r,(stable g r).mpr hr,rq.shifted g,(eqv g r hr j).mpr hj⟩
  refine ⟨fun h => ?_,forward p i⟩
  simpa only [shift_twice,invol] using forward _ _ h

/-- For a nonempty family take its union while proper, then its intersection.
The intersection is expressed by absence from the union of the complements. -/
def eligible (A : B n → Prop) (S : B n → Col → Prop) (p : B n) (i : Col) :=
  (occurs A S p i ∧ ∃ j, ¬ occurs A S p j) ∨
    ¬ occurs A (fun r j => ¬ S r j) p i

lemma eligible_shift (stable : ∀ g p, A (shift g p) ↔ A p)
    (eqv : ∀ g p, A p → ∀ i, S (shift g p) (move g i) ↔ S p i)
    (g : Col) (p : B n) (i : Col) :
    eligible A S (shift g p) (move g i) ↔ eligible A S p i := by
  have gap : (∃ j, ¬ occurs A S (shift g p) j) ↔ ∃ j, ¬ occurs A S p j := by
    constructor
    · rintro ⟨j,hj⟩
      refine ⟨move g j,fun h => hj ?_⟩
      simpa only [invol] using (occurs_shift stable eqv g p (move g j)).mpr h
    rintro ⟨j,hj⟩
    exact ⟨move g j,fun h => hj ((occurs_shift stable eqv g p j).mp h)⟩
  have neg := occurs_shift (S := fun r j => ¬ S r j) stable
    (fun u r hr j => not_congr (eqv u r hr j)) g p i
  unfold eligible
  rw [gap,occurs_shift stable eqv g p i,neg]

/-- Choose the least relative label, defaulting to zero if none is present.
A full set also gives zero, hence both degenerate cases use the reference color. -/
noncomputable def leastRel (T : Col → Prop) : Col := by
  classical
  exact if h : (univ.filter T).Nonempty then (univ.filter T).min' h else 0

lemma leastRel_mem (T : Col → Prop) (h : ∃ i, T i) : T (leastRel T) := by
  classical
  obtain ⟨i,hi⟩ := h
  have ex : (univ.filter T).Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩
  rw [leastRel,dif_pos ex]
  exact (mem_filter.mp (min'_mem _ ex)).2

noncomputable def hue (A : B n → Prop) (S : B n → Col → Prop) (p : B n) : Col :=
  move (refColor p) (leastRel (fun i => eligible A S p (move (refColor p) i)))

lemma hue_mem {p : B n} (h : ∃ i, eligible A S p i) : eligible A S p (hue A S p) := by
  obtain ⟨i,hi⟩ := h
  unfold hue
  apply leastRel_mem (fun j => eligible A S p (move (refColor p) j))
  exact ⟨move (refColor p) i,by simpa only [invol] using hi⟩

lemma hue_paints (stable : ∀ g p, A (shift g p) ↔ A p)
    (eqv : ∀ g p, A p → ∀ i, S (shift g p) (move g i) ↔ S p i) :
    Paints (hue A S) := by
  intro g p hp
  have rel : (fun i => eligible A S (shift g p) (move (refColor (shift g p)) i)) =
      (fun i => eligible A S p (move (refColor p) i)) := by
    funext i
    apply propext
    rw [refPaints g p hp,← EfCycle.compose]
    exact eligible_shift stable eqv _ _ _
  unfold hue
  rw [rel,refPaints g p hp,EfCycle.compose]

/-- If alternation fails at the final board, each intermediate choice is
either in the fixed active root's set or in a proper union. -/
lemma hue_bounds {r p t : B n}
    (bad : ¬ ∀ i, occurs A S t i ∧ occurs A (fun q j => ¬ S q j) t i)
    (hr : A r) (nz : ∃ i, S r i) (rp : Refines r p) (pt : Refines p t) :
    S r (hue A S p) ∨ (occurs A S p (hue A S p) ∧ ∃ j, ¬ occurs A S p j) := by
  have ex : ∃ i, eligible A S p i := by
    by_cases miss : ∃ j, ¬ occurs A S p j
    · obtain ⟨i,hi⟩ := nz
      exact ⟨i,.inl ⟨⟨r,hr,rp,hi⟩,miss⟩⟩
    by_contra empty
    apply bad
    intro i
    constructor
    · apply occurs_mono pt
      by_contra no
      exact miss ⟨i,no⟩
    apply occurs_mono pt
    by_contra no
    exact empty ⟨i,.inr no⟩
  rcases hue_mem ex with h|h
  · exact .inr h
  left
  by_contra no
  exact h ⟨r,hr,rp,no⟩

/-- A rainbow cannot fit inside the last proper union. Starting from
the end of the flag forces all four choices into the root's own set. -/
lemma no_rainbow {G U V W Z : Col → Prop} {a b c d : Col}
    (gu : ∀ {i}, G i → U i) (uv : ∀ {i}, U i → V i)
    (vw : ∀ {i}, V i → W i) (wz : ∀ {i}, W i → Z i)
    (miss : ∃ i, ¬ G i)
    (ha : G a ∨ (U a ∧ ∃ i, ¬ U i)) (hb : G b ∨ (V b ∧ ∃ i, ¬ V i))
    (hc : G c ∨ (W c ∧ ∃ i, ¬ W i)) (hd : G d ∨ (Z d ∧ ∃ i, ¬ Z i))
    (rain : full a b c d = 1) : False := by
  have cover : ∀ x y z t : Col, full x y z t = 1 →
      ∀ i : Col, i = x ∨ i = y ∨ i = z ∨ i = t := by decide +kernel
  have dense (T : Col → Prop) (ta : T a) (tb : T b) (tc : T c) (td : T d)
      (gap : ∃ i, ¬ T i) : False := by
    obtain ⟨i,hi⟩ := gap
    rcases cover a b c d rain i with rfl|rfl|rfl|rfl
    · exact hi ta
    · exact hi tb
    · exact hi tc
    exact hi td
  have ua : U a := ha.elim (fun h => gu h) (fun h => h.1)
  have vb : V b := hb.elim (fun h => uv (gu h)) (fun h => h.1)
  have wc : W c := hc.elim (fun h => vw (uv (gu h))) (fun h => h.1)
  have gd : G d := hd.resolve_right fun h =>
    dense Z (wz (vw (uv ua))) (wz (vw vb)) (wz wc) h.1 h.2
  have gc : G c := hc.resolve_right fun h =>
    dense W (vw (uv ua)) (vw vb) h.1 (vw (uv (gu gd))) h.2
  have gb : G b := hb.resolve_right fun h =>
    dense V (uv ua) h.1 (uv (gu gc)) (uv (gu gd)) h.2
  have ga : G a := ha.resolve_right fun h =>
    dense U h.1 (gu gb) (gu gc) (gu gd) h.2
  exact dense G ga gb gc gd miss

end EfAlt

open EfTests EfCycle EfBox EfAlt in
theorem ef1_four_active_spare_alternation {n : ℕ}
    (L : B n → Col) (Active : B n → Prop) (S : B n → Col → Prop)
    (hl : Paints L) (stable : ∀ g p, Active (shift g p) ↔ Active p)
    (roots : ∀ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 →
      coeff F {f,e,d,c,b,a} ≠ 0 → oddLower L F a b c d e f ≠ 0 →
      Active (mark F {c,b,a}))
    (eqv : ∀ g p, Active p → ∀ i, S (shift g p) (move g i) ↔ S p i)
    (proper : ∀ r, Active r → (∃ i, S r i) ∧ ∃ i, ¬ S r i) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧ oddLower L F a b c d e f ≠ 0 ∧
      ∀ i : Col,
        (∃ r, Active r ∧ Refines r (mark F {f,e,d,c,b,a}) ∧ S r i) ∧
        (∃ r, Active r ∧ Refines r (mark F {f,e,d,c,b,a}) ∧ ¬ S r i) := by
  obtain ⟨a,b,c,d,e,f,F,card,nz,up,odd⟩ := EfTests.simultaneous hl (hue_paints stable eqv)
  refine ⟨a,b,c,d,e,f,F,card,nz,odd,?_⟩
  by_contra bad
  let r := mark F {c,b,a}
  let p := mark F {d,c,b,a}
  let q := mark F {e,d,c,b,a}
  let t := mark F {f,e,d,c,b,a}
  have hr : Active r := roots a b c d e f F card nz odd
  obtain ⟨someLabel,gap⟩ := proper r hr
  have rp : Refines r p := mark_refines F {c,b,a} d
  have pq : Refines p q := mark_refines F {d,c,b,a} e
  have qt : Refines q t := mark_refines F {e,d,c,b,a} f
  have bound {y : B n} (ry : Refines r y) (yt : Refines y t) :=
    hue_bounds (A := Active) (S := S) (t := t) bad hr someLabel ry yt
  exact no_rainbow (G := S r) (U := occurs Active S r) (V := occurs Active S p)
    (W := occurs Active S q) (Z := occurs Active S t)
    (a := hue Active S r) (b := hue Active S p) (c := hue Active S q) (d := hue Active S t)
    (fun {_} h => ⟨r,hr,Refines.refl r,h⟩)
    (fun {_} h => occurs_mono rp h) (fun {_} h => occurs_mono pq h)
    (fun {_} h => occurs_mono qt h) gap
    (bound (Refines.refl r) (rp.trans (pq.trans qt))) (bound rp (pq.trans qt))
    (bound (rp.trans pq) qt) (bound ((rp.trans pq).trans qt) (Refines.refl t)) up
