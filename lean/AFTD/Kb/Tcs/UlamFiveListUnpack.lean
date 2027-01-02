import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiveBlocks
import AFTD.Kb.Tcs.UlamFiveListTarget
import AFTD.Kb.Tcs.UlamFiveListEncode
import AFTD.Kb.Tcs.UlamFiveListPlacement
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_five_list_unpack

Topic: combinatorics   Node: 4a3512f7e2f5

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

Fix the merger, the layout representing the four output lists, and the relative comparison table of their separator symbols. Then the list membership and the orders within the four lists are uniquely determined.
-/

set_option maxHeartbeats 900000
namespace UGapFive
open UBound UPacket UFourGaps Finset
variable {n t m : ℕ} {S : Pool n} {P : Plan t} {e : Fin 4}
  {E : Book S P m} {c d : Fin m → Fin 4} {r s : Fin m → ℕ} {q : Word n}

def code (E : Book S P m) (r : Fin m → ℕ) : Flag P → Flag P → Bool :=
  fun b b' => decide (r (E (.inr b)) < r (E (.inr b')))

lemma from_gap (a : Represents E e c r q) (b : Represents E e d s q)
    (x : Outside S) : c (E (.inl x)) = d (E (.inl x)) ∧
      (keys E e c r x).card = (keys E e d s x).card := by
  have eq := (a.gap x).symm.trans (b.gap x)
  unfold slot at eq
  have g : c (E (.inl x)) = d (E (.inl x)) := by
    by_contra ne
    exact P.apart _ _ _ _ _ ne (key_le E e c r x) (key_le E e d s x) eq
  rw [g] at eq
  refine ⟨g,?_⟩
  rcases lt_trichotomy (keys E e c r x).card (keys E e d s x).card with h|h|h
  · exact ((P.strict _ _ _ _ h).ne eq).elim
  · exact h
  exact ((P.strict _ _ _ _ h).ne eq.symm).elim

lemma from_keys (a : Represents E e c r q) (b : Represents E e c s q)
    (same : code E r = code E s) (x : Outside S) : keys E e c r x = keys E e c s x := by
  have eq := (from_gap a b x).2
  refine eq_of_subset_of_card_le ?_ eq.ge
  intro z hz
  by_contra bad
  obtain ⟨zv,zr⟩ := mem_filter.mp hz
  have zs : s (E (.inl x)) ≤ s (E (.inr z)) := le_of_not_gt
    fun lt => bad (mem_filter.mpr ⟨zv,lt⟩)
  have sub : keys E e c s x ⊆ keys E e c r x := by
    intro y hy
    obtain ⟨yv,ys⟩ := mem_filter.mp hy
    have h := congrFun (congrFun same y) z
    simp only [code,decide_eq_decide] at h
    exact mem_filter.mpr ⟨yv,(h.mpr (ys.trans_le zs)).trans zr⟩
  apply bad
  rw [eq_of_subset_of_card_le sub eq.le]
  exact mem_filter.mpr ⟨zv,zr⟩

lemma flag_ord (a : Represents E e c r q) (b : Represents E e c s q)
    (ok : Sound E e c r) (same : code E r = code E s)
    (z : Flag P) (x : Outside S) (eq : c (E (.inr z)) = c (E (.inl x))) :
    r (E (.inr z)) < r (E (.inl x)) ↔ s (E (.inr z)) < s (E (.inl x)) := by
  have hz : z ∈ flags P e (c (E (.inl x))) :=
    mem_filter.mpr ⟨mem_univ _,(ok.fixed _).symm.trans eq⟩
  have h : z ∈ keys E e c r x ↔ z ∈ keys E e c s x := by rw [from_keys a b same x]
  simpa only [keys,mem_filter,hz,true_and] using h

end UGapFive
open UBound UFourGaps UGapFive Finset

theorem ulam_five_list_unpack {n t m : ℕ} {S : Pool n} {P : UGapFive.Plan t} (E : UGapFive.Book S P m)
    {e : Fin 4} {q : Word n} {c d : Fin m → Fin 4} {r s : Fin m → ℕ}
    (a : UGapFive.Represents E e c r q) (b : UGapFive.Represents E e d s q) (u : UGapFive.Sound E e c r)
    (v : UGapFive.Sound E e d s) (same : UGapFive.code E r = UGapFive.code E s) :
    liftCode c r = liftCode d s := by
  have eq : c = d := by
    funext i
    obtain ⟨x,rfl⟩ := E.surjective i
    rcases x with x|z
    · exact (UGapFive.from_gap a b x).1
    exact (u.fixed z).trans (v.fixed z).symm
  subst d
  unfold liftCode
  apply congrArg (Prod.mk c)
  funext i j
  apply propext
  refine and_congr_right fun h => ?_
  obtain ⟨x,rfl⟩ := E.surjective i
  obtain ⟨y,rfl⟩ := E.surjective j
  rcases x with x|z <;> rcases y with y|w
  · exact (a.order _ _ h).symm.trans (b.order _ _ h)
  · have l := UGapFive.flag_ord a b u same w x h.symm
    have ne : E (.inl x) ≠ E (.inr w) := E.injective.ne (by simp)
    constructor
    · exact fun lt => lt_of_le_of_ne (le_of_not_gt fun bad => lt.asymm (l.mpr bad))
        (fun e => ne (v.tie _ _ h e))
    exact fun lt => lt_of_le_of_ne (le_of_not_gt fun bad => lt.asymm (l.mp bad))
      (fun e => ne (u.tie _ _ h e))
  · exact UGapFive.flag_ord a b u same z y h
  have m := congrFun (congrFun same z) w
  simpa only [UGapFive.code,decide_eq_decide] using m
