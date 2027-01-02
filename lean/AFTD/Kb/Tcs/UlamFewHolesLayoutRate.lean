import AFTD.Prelude
import AFTD.Kb.Tcs.UlamFiniteProgram
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamRankTail

/-!
# ulam_few_holes_layout_rate

Topic: combinatorics   Node: 2ef8319d6dd7

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/grouping-3959.md

Let F be a t-sharing family and S a mark set of size t. Assume UGapNeighbors.Expansion t (2 t!) M. If fewer than one M-th of the layouts at S are empty then twice the size of F plus the number of empty layouts is at most twice n!/t!.
-/

set_option maxHeartbeats 750000
namespace UGapNeighbors
open Finset UBound UGapSpin
variable {n : ℕ}

noncomputable def holes (S : Pool n) (F : Fam n) : Fam n := by
  classical
  exact (reps S).filter (Hole S F)

lemma missing {S : Pool n} {F : Fam n} {p : Word n} :
    p ∈ holes S F ↔ p ∈ reps S ∧ Hole S F p := by
  classical
  exact mem_filter

lemma cap (S : Pool n) (F : Fam n) (p : Word n) :
    (line S F p).card ≤ S.card.factorial := by
  classical
  let enc : Equiv.Perm ↥S → Word n := fun e => (p.symm * Equiv.Perm.ofSubtype e).symm
  have sub : line S F p ⊆ univ.image enc := by
    intro a ha
    have agree := (mem_line.mp ha).2
    have fixed : ∀ i ∉ S, (p * a.symm) i = i := by
      intro i hi
      change p (a.symm i) = i
      rw [← show p.symm i = a.symm i from Fin.ext (agree i hi),p.apply_symm_apply]
    obtain ⟨e,he⟩ := (Equiv.Perm.subtypeEquivSubtypePerm
      (fun i : Fin n => i ∈ S)).surjective ⟨p * a.symm,fixed⟩
    have eq := congrArg Subtype.val he
    change Equiv.Perm.ofSubtype e = p * a.symm at eq
    refine mem_image.mpr ⟨e,mem_univ _,?_⟩
    change (p.symm * Equiv.Perm.ofSubtype e).symm = a
    have cancel : p.symm * (p * a.symm) = a.symm := by
      apply Equiv.ext
      intro i
      exact p.symm_apply_apply (a.symm i)
    rw [eq,cancel]
    rfl
  have h := (card_le_card sub).trans card_image_le
  rwa [card_univ,Fintype.card_perm,Fintype.card_coe] at h

lemma select (S : Pool n) (F : Fam n) :
    ∃ G ⊆ F, G.card + (holes S F).card = n.descFactorial (n-S.card) ∧
      ∀ a ∈ G, ∀ b ∈ G, Agree S a b → a = b := by
  classical
  let P := reps S \ holes S F
  have nh (p) (hp : p ∈ P) : (line S F p).Nonempty := by
    obtain ⟨hs,h⟩ := mem_sdiff.mp hp
    by_contra bad
    exact h (missing.mpr ⟨hs,not_nonempty_iff_eq_empty.mp bad⟩)
  choose g hg using fun p : ↥P => nh p p.property
  have hg' (p : ↥P) : g p ∈ F ∧ Agree S p.val (g p) := mem_line.mp (hg p)
  have eq (x y : ↥P) (h : Agree S (g x) (g y)) : x = y := by
    have ax := rep_iff.mp (mem_sdiff.mp x.property).1
    have ay := rep_iff.mp (mem_sdiff.mp y.property).1
    exact Subtype.ext (((hg' x).2.trans (h.trans (hg' y).2.symm)).fill (ax.trans ay.symm))
  have inj : Function.Injective g := by
    intro x y e
    exact eq x y (by rw [e]; exact fun _ _ => rfl)
  refine ⟨univ.image g,image_subset_iff.mpr (fun p _ => (hg' p).1),?_,?_⟩
  · have sub : holes S F ⊆ reps S := fun _ hx => (missing.mp hx).1
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe]
    unfold P
    rw [card_sdiff_add_card_eq_card sub,size_reps]
  intro a ha b hb e
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  exact congrArg g (eq x y e)

end UGapNeighbors
open Finset UBound UGapSpin UGapNeighbors

theorem ulam_few_holes_layout_rate {n t M : ℕ} (S : Pool n) (st : S.card = t)
    (F : Fam n) (ha : Anti F (n-t)) (expand : UGapNeighbors.Expansion t (2*t.factorial) M)
    (small : M * (UGapNeighbors.holes S F).card < n.descFactorial (n-t)) :
    2 * F.card + (UGapNeighbors.holes S F).card ≤ 2 * n.descFactorial (n-t) := by
  classical
  let D := (reps S).filter (Double S F)
  have below : UGapNeighbors.holes S F ⊆ reps S := fun _ hx => (UGapNeighbors.missing.mp hx).1
  have e : 2*t.factorial*D.card ≤ (UGapNeighbors.holes S F).card := by
    apply expand n S st D (filter_subset _ _) (UGapNeighbors.holes S F) below _ small
    intro p hp q hq link
    refine UGapNeighbors.missing.mpr ⟨hq,UGapSpin.exclude (mem_filter.mp hp).2 ?_⟩
    intro a hh b bb
    obtain ⟨af,ap⟩ := mem_line.mp hh
    obtain ⟨bf,bq⟩ := mem_line.mp bb
    have lt := ha a af b bf
    have sn : S.card ≤ n := by simpa using card_le_univ S
    exact link a b ap bq (by omega)
  have count (P : Word n → Prop) : ((reps S).filter P).card =
      ∑ p ∈ reps S, if P p then (1:ℕ) else 0 := by simp
  have pay : F.card + (UGapNeighbors.holes S F).card ≤ (reps S).card + t.factorial*D.card := by
    unfold UGapNeighbors.holes D
    have units : (reps S).card = ∑ _p ∈ reps S, (1:ℕ) := by simp
    rw [← UGapSpin.total S F,count (Hole S F),count (Double S F),units,
      mul_sum,← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro p _
    have lim := UGapNeighbors.cap S F p
    rw [st] at lim
    by_cases h1 : Hole S F p <;> by_cases h2 : Double S F p <;>
      simp only [h1,h2,if_true,if_false,mul_one,mul_zero] <;>
      simp only [Hole,Double,← card_eq_zero] at h1 h2 <;> omega
  rw [size_reps,st] at pay
  rw [mul_assoc] at e
  omega
