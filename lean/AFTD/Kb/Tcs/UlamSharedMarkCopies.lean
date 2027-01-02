import AFTD.Prelude
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_shared_mark_copies

Topic: combinatorics   Node: 8d1812c1822a

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

Given a mark set S on n labels and an embedding i identifying the ordinary labels with its complement, one can embed any r copies of the n labels into a common larger alphabet. The marks of each copy map onto one shared mark set T of the same size as S. The embedded ordinary alphabets of distinct copies are disjoint.
-/

namespace UGapRestrict
open UBound Finset

lemma twice {d n N : ℕ} (e : Fin n ↪ Fin N) (i : Fin d ↪ Fin n) (w : Word N) :
    proj i (proj e w) = proj (i.trans e) w := by
  apply UBound.fill _ _ ∅
  · intro x _ y _
    exact (proj_lt i (proj e w) x y).trans
      ((proj_lt e w (i x) (i y)).trans (proj_lt (i.trans e) w x y).symm)
  · simp

end UGapRestrict
open UBound Finset

theorem ulam_shared_mark_copies {n d : ℕ} (S : Pool n) (i : Fin d ↪ Fin n)
    (hi : univ.image i = univ \ S) (r : ℕ) :
    ∃ (N : ℕ) (T : Pool N) (e : Fin r → Fin n ↪ Fin N),
      T.card = S.card ∧ (∀ j, S.image (e j) = T) ∧
      ∀ j l, j ≠ l → ∀ x y, (i.trans (e j)) x ≠ (i.trans (e l)) y := by
  classical
  let A := ↥S ⊕ (Fin r × Fin n)
  let N := Fintype.card A
  let code : A ≃ Fin N := Fintype.equivFin A
  let mark : ↥S → Fin N := fun x => code (Sum.inl x)
  let T : Pool N := univ.image mark
  let send (j : Fin r) (x : Fin n) : A :=
    if h : x ∈ S then Sum.inl ⟨x,h⟩ else Sum.inr (j,x)
  let read : A → Fin n := Sum.elim Subtype.val Prod.snd
  have undo (j : Fin r) (x : Fin n) : read (send j x) = x := by
    by_cases h : x ∈ S <;> simp [read,send,h]
  let e (j : Fin r) : Fin n ↪ Fin N :=
    ⟨fun x => code (send j x),by
      intro x y h
      exact (undo j x).symm.trans ((congrArg read (code.injective h)).trans (undo j y))⟩
  have kept (j : Fin r) (x : Fin n) (hx : x ∈ S) : e j x = mark ⟨x,hx⟩ := by
    change code (send j x) = code (Sum.inl ⟨x,hx⟩)
    simp only [send,dif_pos hx]
  have out (x : Fin d) : i x ∉ S := by
    have h : i x ∈ univ.image i := mem_image_of_mem i (mem_univ x)
    rw [hi] at h
    exact (mem_sdiff.mp h).2
  refine ⟨N,T,e,?_,?_,?_⟩
  · have inj : Function.Injective mark := fun _ _ h => Sum.inl.inj (code.injective h)
    unfold T
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
  · intro j
    unfold T
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨⟨x,hx⟩,mem_univ _,(kept j x hx).symm⟩
    · intro hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨x.val,x.property,kept j x.val x.property⟩
  · intro j l ne x y h
    change code (send j (i x)) = code (send l (i y)) at h
    have eq := code.injective h
    simp only [send,dif_neg (out x),dif_neg (out y)] at eq
    exact ne (congrArg Prod.fst (Sum.inr.inj eq))
