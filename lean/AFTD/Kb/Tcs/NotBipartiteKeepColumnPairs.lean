import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteSixLinkRepairOfTwelveCells
import AFTD.Kb.Tcs.BipartiteTilingOfOverlappingExtensions

/-!
# not_bipartite_keep_column_pairs

Topic: graphs   Node: be6f431f19a1

Provenance: helper lemma. OP-3897, IN-3425. Experiment 92955 on fixing vertical matches during the packing argument for arXiv:2612.27174 section 6.

Consider a positive-size Boolean matrix with half-true rows and columns and disjoint alternating rectangles covering all but at most four true cells. Choose a column containing an uncovered position. One might require a full packing to preserve the row pairs of all the original rectangles meeting this column, allowing their other columns to change. This is not always possible, even if one allows a completely different final packing with no intermediate restrictions.
-/

namespace LinkSquare.Paving.Star
open DistantSwitch Finset
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

def board : Fin 6 → Fin 4 → Bool :=
  ![![true,false,true,false],![false,true,true,false],
    ![false,false,true,true],![true,false,false,true],
    ![true,true,false,false],![false,true,false,true]]
def left : Pane 6 4 := (0,4,1,2)
def right : Pane 6 4 := (3,5,0,1)
def start : Layout 6 4 := {left,right,(1,5,2,3),(2,4,0,3)}

lemma covered {G : Layout 6 4} (z : uncovered board G = 0)
    (x : Fin 6) (j : Fin 4) (e : board x j = true) : ∃ B ∈ G, Appears B x j := by
  classical
  by_contra! h
  have f : FreeSite G x j := h
  let w (u : Fin 6) (t : Fin 4) := if board u t = true ∧ FreeSite G u t then 1 else 0
  have s1 := single_le_sum (f := fun u => ∑ t, w u t) (fun _ _ => Nat.zero_le _) (mem_univ x)
  have s2 := single_le_sum (f := w x) (fun _ _ => Nat.zero_le _) (mem_univ j)
  have u : w x j ≤ uncovered board G := s2.trans s1
  simp [z,w,e,f] at u

def Valid (T : Pane 6 4) :=
  Alt board T.1 T.2.1 T.2.2.1 T.2.2.2
def Avoids (T : Pane 6 4) : Prop :=
  ∀ x j, Appears T x j → ¬ Appears left x j ∧ ¬ Appears right x j

lemma legal : Lawful board start ∧ left ∈ start ∧ right ∈ start ∧ FreeSite start 1 1 := by
  simp only [start,Lawful,FreeSite,Appears,DistantSwitch.Alt,forall_mem_insert,mem_singleton,forall_eq]
  decide +kernel

lemma size : uncovered board start = 4 := by
  unfold LinkSquare.Paving.uncovered
  simp only [Fin.sum_univ_succ]
  simp [board,FreeSite,Appears,start,left,right]

lemma first : ∀ T : Pane 6 4, Valid T → Appears T 1 1 → Avoids T →
    Appears T 1 3 ∧ Appears T 2 3 ∧ ¬ Appears T 0 0 := by
  unfold LinkSquare.Paving.Star.Valid DistantSwitch.Alt Avoids Appears
  simp only [Pane,Prod.forall]
  decide +kernel

lemma second : ∀ T : Pane 6 4, Valid T → Appears T 0 0 → Avoids T →
    Appears T 1 3 ∨ Appears T 2 3 := by
  unfold LinkSquare.Paving.Star.Valid DistantSwitch.Alt Avoids Appears
  simp only [Pane,Prod.forall]
  decide +kernel

lemma fixL : ∀ T : Pane 6 4, Valid T → Appears T 0 1 → Appears T 4 1 →
    ∀ x j, Appears T x j ↔ Appears left x j := by
  unfold LinkSquare.Paving.Star.Valid DistantSwitch.Alt Appears
  simp only [Pane,Prod.forall]
  decide +kernel

lemma fixR : ∀ T : Pane 6 4, Valid T → Appears T 3 1 → Appears T 5 1 →
    ∀ x j, Appears T x j ↔ Appears right x j := by
  unfold LinkSquare.Paving.Star.Valid DistantSwitch.Alt Appears
  simp only [Pane,Prod.forall]
  decide +kernel

lemma no_full {G : Layout 6 4} (law : Lawful board G) (z : uncovered board G = 0)
    {P Q : Pane 6 4} (l : P ∈ G) (r : Q ∈ G)
    (el : ∀ x j, Appears P x j ↔ Appears left x j)
    (er : ∀ x j, Appears Q x j ↔ Appears right x j) : False := by
  have avoid (B : Pane 6 4) (mB : B ∈ G) (x : Fin 6) (j : Fin 4) (f : Appears B x j)
      (d : ¬ Appears left x j ∧ ¬ Appears right x j) : Avoids B := by
    intro u v e
    constructor
    · intro h
      exact d.1 ((el x j).mp ((law.2 B mB P l u v e ((el u v).mpr h)) ▸ f))
    · intro h
      exact d.2 ((er x j).mp ((law.2 B mB Q r u v e ((er u v).mpr h)) ▸ f))
  obtain ⟨B,b,f⟩ := covered z 1 1 (by decide)
  obtain ⟨C,c,k⟩ := covered z 0 0 (by decide)
  have t := first B (law.1 _ b) f (avoid B b _ _ f (by unfold LinkSquare.Paving.Appears; decide))
  have w := second C (law.1 _ c) k (avoid C c _ _ k (by unfold LinkSquare.Paving.Appears; decide))
  have eq : C = B := w.elim (fun h => law.2 _ c _ b _ _ h t.1)
    (fun h => law.2 _ c _ b _ _ h t.2.1)
  exact t.2.2 (eq ▸ k)

end LinkSquare.Paving.Star

open LinkSquare.Paving LinkSquare.Paving.Star DistantSwitch in
theorem not_bipartite_keep_column_pairs :
    ¬ (∀ m n : ℕ, 0 < m → 0 < n → ∀ A : Fin m → Fin n → Bool, Regular A →
      ∀ L, Lawful A L → uncovered A L ≤ 4 → ∀ p, (∃ x, FreeSite L x p) →
        ∃ G, Lawful A G ∧ uncovered A G = 0 ∧
          ∀ T ∈ L, (p = T.2.2.1 ∨ p = T.2.2.2) →
            ∃ B ∈ G, Appears B T.1 p ∧ Appears B T.2.1 p) := by
  intro always
  have reg : DistantSwitch.Regular LinkSquare.Paving.Star.board := by unfold DistantSwitch.Regular DistantSwitch.half; decide +kernel
  obtain ⟨G,ok,z,h⟩ := always 6 4 (by decide) (by decide) LinkSquare.Paving.Star.board reg LinkSquare.Paving.Star.start LinkSquare.Paving.Star.legal.1
    LinkSquare.Paving.Star.size.le 1 ⟨1,LinkSquare.Paving.Star.legal.2.2.2⟩
  obtain ⟨P,l,h1,h2⟩ := h _ LinkSquare.Paving.Star.legal.2.1 (.inl rfl)
  obtain ⟨Q,r,h3,h4⟩ := h _ LinkSquare.Paving.Star.legal.2.2.1 (.inr rfl)
  exact LinkSquare.Paving.Star.no_full ok z l r (LinkSquare.Paving.Star.fixL _ (ok.1 _ l) h1 h2) (LinkSquare.Paving.Star.fixR _ (ok.1 _ r) h3 h4)
