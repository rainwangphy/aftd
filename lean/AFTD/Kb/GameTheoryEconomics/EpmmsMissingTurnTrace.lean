import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsMissingTurnOrdered
import AFTD.Kb.GameTheoryEconomics.EpmmsPairedStrictPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue

/-!
# epmms_missing_turn_trace

Topic: fair_division   Node: 49a483dff90b

Provenance: helper lemma. OP-3130, IN-2742. Structural step in the two-voter obstruction, state/campaigns/exact_epmms_all_additive_goods.md. Original helper for arXiv:2612.06515 Section 6.

Partition the goods into A,B,X,Y with B at least as valuable as X. Suppose a voter cannot split B with X into two approvals or divide outside X into three parts all reaching X. In any mutually satisfactory recut of B with X where both halves reach X, some rejected half fails its pairwise test against exactly the subsets of A with Y costing strictly more than X.
-/

set_option maxHeartbeats 1800000
open E3130 Finset E3130.Spare E3130.Obstacle E3130.Ordering E3130.Joint
namespace E3130.Joint
variable {m : ℕ} {u : Fin 4 → Fin m → ℝ} {a : Fin 4}
  {A B X Y C D S : Goods m} {v : Fin m → ℝ}

def testsHigh (v : Fin m → ℝ) (X Z C : Goods m) : Prop :=
  ∀ S ⊆ Z, (worth v X < worth v S ↔ ¬ ok v C S)

lemma testsHigh.price (q : testsHigh v X (A ∪ Y) C) (h : four C D A Y)
    (ss : S ⊆ A ∪ Y) (gt : worth v X < worth v S) :
    worth v C < worth v S := by
  have z : Disjoint C (A ∪ Y) := disjoint_union_right.mpr ⟨h.bc.dj,h.cd.bc.dj⟩
  exact lt_of_not_ge (fun k =>
    (q S ss).mp gt (epmms_ok_of_value v C S k (Disjoint.mono_right ss z)))

lemma rejectsHigh (hu : ∀ k j, 0 ≤ u k j) (p : four A B X Y)
    (mm : missing (u a) X) (bx : worth (u a) X ≤ worth (u a) B)
    (h : four C D A Y) (xc : worth (u a) X ≤ worth (u a) C)
    (cd : ok (u a) C D) (nc : ¬takes u a C) :
    testsHigh (u a) X (A ∪ Y) C := by
  intro S ss
  have box : four C D S ((A ∪ Y) \ S) := by
    intro j
    have h' := h j
    have s : j ∈ S → j ∈ A ∪ Y := @ss j
    simp only [mem_union,mem_sdiff] at s ⊢
    grind
  constructor
  · intro hi yes
    have z : four B S ((A ∪ Y) \ S) X := by
      intro j
      have h' := p j
      have s : j ∈ S → j ∈ A ∪ Y := @ss j
      simp only [mem_union,mem_sdiff] at s ⊢
      grind
    have small := lt_of_not_ge (fun t => mm ⟨_,_,_,z,bx,hi.le,t⟩)
    exact nc (E3130.Sieve.bid (hu a) box.ab.bc (small.le.trans xc) cd yes)
  · exact fun bad => lt_of_not_ge (fun t =>
      bad (epmms_ok_of_value _ _ _ (t.trans xc) box.bc.dj))
end E3130.Joint

theorem epmms_missing_turn_trace {m : ℕ} (u : Fin 4 → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a : Fin 4) (A B X Y : Goods m) (p : four A B X Y)
    (mm : missing (u a) X) (bx : worth (u a) X ≤ worth (u a) B)
    (no : ¬ double u a (B ∪ X)) (C D : Goods m) (dj : Disjoint C D) (w : C ∪ D = B ∪ X)
    (xc : worth (u a) X ≤ worth (u a) C) (xd : worth (u a) X ≤ worth (u a) D)
    (cd : ok (u a) C D) (dc : ok (u a) D C) :
    (¬ takes u a C ∧ testsHigh (u a) X (A ∪ Y) C) ∨
    (¬ takes u a D ∧ testsHigh (u a) X (A ∪ Y) D) := by
  have z := p.ab.bc.replace dj w
  by_cases ac : takes u a C
  · have nd : ¬ takes u a D := fun t => no ⟨C,D,dj,w,ac,t⟩
    exact Or.inr ⟨nd,rejectsHigh hu p mm bx z.ab xd dc nd⟩
  exact Or.inl ⟨ac,rejectsHigh hu p mm bx z xc cd ac⟩
