import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteHexagonHalfWidth
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteFreeHexagonSlide

/-!
# bipartite_maximum_hexagon_separation

Topic: graphs   Node: fe8bee0a0a1f

Provenance: helper lemma. OP-3897, arXiv:2612.27174 section 6. IN-3425. Original free-hexagon exchange argument for arbitrary bipartite tournaments, see the session 5 half-width note.

Orient every cell of any m by n Boolean matrix from row to column for true and in reverse for false. A packing consists of arc-disjoint directed four-cycles, given as alternating rectangles. Suppose a directed six-cycle a,p,b,q,x,y,a or its reverse is uncovered, with row vertices a,b,x and column vertices p,q,y. Fix any symmetric irreflexive row relation M of degree at most one. Suppose the packing has maximum size and among such packings contains as many rectangles on pairs of M as possible. Then a and b are not paired by M. Applied around the cycle, this excludes both ends of any pair from any free hexagon at that optimum.
-/

namespace LinkSquare.Paving.Stride
open DistantSwitch Finset LinkSquare.Paving.Slide
variable {m n : ℕ} {A : Fin m → Fin n → Bool} {a b : Fin m}
  {L G : Layout m n} {k : ℕ}

lemma keep (ok : Lawful A L) (steps : Trail A a b L G k) :
    Lawful A G ∧ L.card = G.card ∧ Safe a b L G := by
  obtain ⟨f,h0,hk,h⟩ := steps
  subst L G
  induction k with
  | zero => exact ⟨ok,rfl,fun _ l _ => l⟩
  | succ j ih =>
    have endstep := h j (by omega)
    have pre := ih (fun i hi => h i (by omega))
    exact ⟨endstep.1,pre.2.1.trans endstep.2.2.1,
      fun T l e => endstep.2.1 _ (pre.2.2 T l e) e⟩

def RowMatching (M : Fin m → Fin m → Prop) :=
  ∀ i j, M i j → (i ≠ j ∧ M j i ∧ ∀ k, M i k → k = j)

open scoped Classical in
noncomputable def Selected (M : Fin m → Fin m → Prop) (L : Layout m n) :=
  L.filter (fun T => M T.1 T.2.1)

lemma chosen (M : Fin m → Fin m → Prop) {T : Pane m n} :
    T ∈ Selected M L ↔ T ∈ L ∧ M T.1 T.2.1 := by
  classical
  exact mem_filter

lemma avoided (M : Fin m → Fin m → Prop) (md : RowMatching M) (ab : M a b)
    {i j : Fin m} (ij : M i j) :
    (a = i ∨ a = j) ↔ (b = i ∨ b = j) := by
  have ba := (md _ _ ab).2.1
  have ji := (md _ _ ij).2.1
  have ha := (md _ _ ab).2.2
  have hb := (md _ _ ba).2.2
  constructor
  · rintro (rfl|rfl)
    · exact .inr (ha _ ij).symm
    · exact .inl (ha _ ji).symm
  · rintro (rfl|rfl)
    · exact .inr (hb _ ij).symm
    · exact .inl (hb _ ji).symm

end LinkSquare.Paving.Stride

open LinkSquare.Paving LinkSquare.Paving.Slide LinkSquare.Paving.Stride Finset in
theorem bipartite_maximum_hexagon_separation {m n : ℕ} {A : Fin m → Fin n → Bool}
    {L : Layout m n} {a b x : Fin m} {p q y : Fin n} {g : Bool}
    (M : Fin m → Fin m → Prop) (md : RowMatching M) (ok : Lawful A L)
    (opt : ∀ G, Lawful A G → G.card ≤ L.card ∧
      (G.card = L.card → (Selected M G).card ≤ (Selected M L).card))
    (hx : Six A L g a b x p q y) : ¬ M a b := by
  intro ab
  obtain ⟨G,k,_,steps,d⟩ := bipartite_hexagon_half_width ok hx
  obtain ⟨law,eq,safe⟩ := LinkSquare.Paving.Stride.keep ok steps
  have le := (opt G law).2 eq.symm
  have sub : Selected M L ⊆ Selected M G := by
    intro T mT
    have t := (chosen M).mp mT
    exact (chosen M).mpr ⟨safe _ t.1 (avoided M md ab t.2),t.2⟩
  have same := eq_of_subset_of_card_le sub le
  rcases d with ⟨v,l|l⟩|⟨B,f,w⟩
  · have key : (a,b,v,p) ∈ Selected M G := (chosen M).mpr ⟨l,ab⟩
    rw [← same] at key
    exact hx.fap _ ((chosen M).mp key).1 ⟨.inl rfl,.inr rfl⟩
  · have key : (b,a,v,p) ∈ Selected M G := (chosen M).mpr ⟨l,(md _ _ ab).2.1⟩
    rw [← same] at key
    exact hx.fap _ ((chosen M).mp key).1 ⟨.inr rfl,.inr rfl⟩
  · have bad := (opt _ w).1
    rw [card_insert_of_notMem f] at bad
    omega
