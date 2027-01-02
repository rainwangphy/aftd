import AFTD.Prelude
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ulam_cut_path_bound

Topic: combinatorics   Node: f80dfce36d9a

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For every number t of cuts there exists a positive integer C uniform in d and any finite type α. Profiles are nondecreasing t-tuples with entries from 0 through d. Let A,B be sets of pairs consisting of a label of α and a profile. Suppose every one-coordinate change of profile from inside A to outside it lands in B, holding the label fixed. The number of triples of a label and two profiles with its first pair in A and its second pair outside A is at most C times the size of B times the number of profiles.
-/

set_option maxHeartbeats 1200000

namespace UGapCuts
open Finset
open scoped Classical
noncomputable section

abbrev Profile (d t : ℕ) := {x : Fin t → Fin (d+1) // Monotone x}

variable {d t : ℕ} {α : Type} [Fintype α]

def Near (x y : Profile d t) : Prop :=
  ∃ i : Fin t, ∀ j : Fin t, j ≠ i → x.val j = y.val j

def Cross (A : Finset (α × Profile d t)) : Finset (α × Profile d t × Profile d t) :=
  univ.filter fun p => (p.1,p.2.1) ∈ A ∧ (p.1,p.2.2) ∉ A

def Between (x y z : Profile d t) : Prop :=
  ∀ i, z.val i = x.val i ∨ z.val i = y.val i

-- Lower the first k entries to their minima. At the cut the left entry
-- has decreased and the right entry still has its original value.
def lower (x y : Profile d t) (k : ℕ) : Profile d t :=
  ⟨fun i => if i.val < k then min (x.val i) (y.val i) else x.val i, by
    intro i j hij
    dsimp only
    have le : i.val ≤ j.val := hij
    by_cases hj : j.val < k
    · rw [if_pos (le.trans_lt hj), if_pos hj]
      exact min_le_min (x.property hij) (y.property hij)
    rw [if_neg hj]
    by_cases hi : i.val < k
    · rw [if_pos hi]
      exact (min_le_left _ _).trans (x.property hij)
    rw [if_neg hi]
    exact x.property hij⟩

lemma lower_start (x y : Profile d t) : lower x y 0 = x := by
  apply Subtype.ext
  funext i
  simp [lower]

lemma lower_end (x y : Profile d t) : lower x y t = lower y x t := by
  apply Subtype.ext
  funext i
  simp only [lower, if_pos i.isLt]
  exact min_comm _ _

lemma lower_between (x y : Profile d t) (k : ℕ) : Between x y (lower x y k) := by
  intro i
  by_cases hi : i.val < k
  · simp only [lower, if_pos hi]
    rcases le_total (x.val i) (y.val i) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  exact Or.inl (if_neg hi)

lemma lower_near (x y : Profile d t) {k : ℕ} (hk : k < t) :
    Near (lower x y k) (lower x y (k+1)) := by
  refine ⟨⟨k,hk⟩,?_⟩
  intro j hj
  have ne : j.val ≠ k := fun e => hj (Fin.ext e)
  have same : j.val < k ↔ j.val < k+1 := by omega
  simp only [lower, same]

lemma Near.symm {x y : Profile d t} (h : Near x y) : Near y x := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, fun j hj => (hi j hj).symm⟩

section
variable {A B : Finset (α × Profile d t)}
    (rule : ∀ a x y, (a,x) ∈ A → (a,y) ∉ A → Near x y → (a,y) ∈ B)
include rule

omit [Fintype α] in
lemma along (a : α) (x y : Profile d t)
    (avoid : ∀ z, Between x y z → (a,z) ∉ B) :
    (a,x) ∈ A ↔ (a,lower x y t) ∈ A := by
  suffices ∀ k ≤ t, (a,x) ∈ A ↔ (a,lower x y k) ∈ A from this t le_rfl
  intro k hk
  induction k with
  | zero => rw [lower_start]
  | succ k ih =>
    have h := lower_near x y (show k < t from hk)
    refine (ih (by omega)).trans ?_
    constructor
    · intro ha
      by_contra hn
      exact avoid _ (lower_between x y (k+1)) (rule a _ _ ha hn h)
    · intro ha
      by_contra hn
      exact avoid _ (lower_between x y k) (rule a _ _ ha hn h.symm)

lemma exit (a : α) (x y : Profile d t) (hx : (a,x) ∈ A) (hy : (a,y) ∉ A) :
    ∃ z, (a,z) ∈ B ∧ Between x y z := by
  by_contra h
  have out (z) (hz : Between x y z) : (a,z) ∉ B := fun hb => h ⟨z,hb,hz⟩
  have hm := (along rule a x y out).mp hx
  rw [lower_end] at hm
  exact hy ((along rule a y x (fun z hz => out z (fun i => (hz i).symm))).mpr hm)

end

abbrev Raw (d t : ℕ) := Fin t → Fin (d+1)

-- Store an arbitrary tuple as a monotone quotient and t small remainders.
def address (u : Raw d t) (i : Fin t) := i.val * (d+1) + (u i).val

lemma upper (u : Raw d t) (i : Fin t) : address u i < (i.val+1)*(d+1) := by
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_left (u i).isLt _

def quotient (u : Raw d t) : Profile d t :=
  ⟨fun i => ⟨address u i / (t+1), by
    apply (Nat.div_lt_iff_lt_mul (Nat.succ_pos t)).mpr
    rw [Nat.mul_comm (d+1) (t+1)]
    exact (upper u i).trans_le (Nat.mul_le_mul_right _ (by omega))⟩, by
    intro i j hij
    change address u i / (t+1) ≤ address u j / (t+1)
    apply Nat.div_le_div_right
    rcases lt_or_eq_of_le hij with lt | eq
    · have inc := Nat.mul_le_mul_right (d+1) (show i.val+1 ≤ j.val from lt)
      exact (upper u i).le.trans (inc.trans (Nat.le_add_right _ _))
    rw [eq]⟩

def remainder (u : Raw d t) : Fin t → Fin (t+1) :=
  fun i => ⟨address u i % (t+1), Nat.mod_lt _ (Nat.succ_pos t)⟩

lemma raw_bound (d t : ℕ) :
    Fintype.card (Raw d t) ≤ Fintype.card (Profile d t) * Fintype.card (Fin t → Fin (t+1)) := by
  let f (u : Raw d t) := (quotient u, remainder u)
  have inj : Function.Injective f := by
    intro u v e
    funext i
    have eq : address u i / (t+1) = address v i / (t+1) :=
      congrArg (fun x : Profile d t => (x.val i).val) (congrArg Prod.fst e)
    have rem : address u i % (t+1) = address v i % (t+1) :=
      congrArg (fun g : Fin t → Fin (t+1) => (g i).val) (congrArg Prod.snd e)
    have h := Nat.mod_add_div (address u i) (t+1)
    rw [rem, eq, Nat.mod_add_div] at h
    apply Fin.ext
    exact Nat.add_left_cancel (show i.val*(d+1) + (u i).val =
      i.val*(d+1) + (v i).val from h.symm)
  simpa only [Fintype.card_prod] using Fintype.card_le_of_injective f inj

-- The boundary point supplies one value at each index. One bit specifies
-- its source, so the other values and these bits recover both profiles.
def view (p : α × Profile d t × Profile d t) : α × Raw d t × Raw d t :=
  (p.1, p.2.1.val, p.2.2.val)

lemma view_inj : Function.Injective (view (α := α) (d := d) (t := t)) := by
  rintro ⟨a,x,y⟩ ⟨b,x',y'⟩ h
  simp only [view,Prod.mk.injEq] at h
  exact Prod.ext h.1 (Prod.ext (Subtype.ext h.2.1) (Subtype.ext h.2.2))

abbrev Code (B : Finset (α × Profile d t)) := ↥B × (Fin t → Bool) × Raw d t

def decode (B : Finset (α × Profile d t)) (c : Code B) : α × Raw d t × Raw d t :=
  (c.1.val.1, (fun i => if c.2.1 i then c.1.val.2.val i else c.2.2 i),
    fun i => if c.2.1 i then c.2.2 i else c.1.val.2.val i)

lemma capacity (A B : Finset (α × Profile d t))
    (rule : ∀ a x y, (a,x) ∈ A → (a,y) ∉ A → Near x y → (a,y) ∈ B) :
    (Cross A).card ≤ B.card * (Fintype.card (Fin t → Bool) * Fintype.card (Raw d t)) := by
  have pick (p : ↥(Cross A)) : ∃ c : Code B, view p.val = decode B c := by
    obtain ⟨⟨a,x,y⟩,mem⟩ := p
    obtain ⟨hx,hy⟩ := (mem_filter.mp mem).2
    obtain ⟨z,hb,hz⟩ := exit rule a x y hx hy
    let bits (i : Fin t) : Bool := if z.val i = x.val i then true else false
    let u (i : Fin t) := if z.val i = x.val i then y.val i else x.val i
    refine ⟨(⟨(a,z),hb⟩,bits,u),?_⟩
    dsimp only [view, decode]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i
      by_cases h : z.val i = x.val i <;> simp [bits, u, h]
    · funext i
      by_cases h : z.val i = x.val i
      · simp [bits, u, h]
      · have hy' : z.val i = y.val i := (hz i).resolve_left h
        simpa only [bits, u, if_neg h, Bool.false_eq_true, if_false] using hy'.symm
  choose f hf using pick
  have inj : Function.Injective f := by
    intro p q eq
    apply Subtype.ext
    apply view_inj
    exact (hf p).trans ((congrArg (decode B) eq).trans (hf q).symm)
  simpa only [Code, Fintype.card_prod, Fintype.card_coe] using
    Fintype.card_le_of_injective f inj

end
end UGapCuts

open UGapCuts
open scoped Classical

theorem ulam_cut_path_bound :
    ∀ t : ℕ, ∃ C : ℕ, 0 < C ∧
    ∀ (d : ℕ) (α : Type) [Fintype α] (A B : Finset (α × Profile d t)),
    (∀ a x y, (a,x) ∈ A → (a,y) ∉ A → Near x y → (a,y) ∈ B) →
    (Cross A).card ≤ C * B.card * Fintype.card (Profile d t) := by
  intro t
  refine ⟨Fintype.card (Fin t → Bool) * Fintype.card (Fin t → Fin (t+1)),
    Nat.mul_pos Fintype.card_pos Fintype.card_pos, ?_⟩
  intro d α _ A B rule
  refine (UGapCuts.capacity A B rule).trans ?_
  refine (Nat.mul_le_mul_left B.card
    (Nat.mul_le_mul_left (Fintype.card (Fin t → Bool)) (UGapCuts.raw_bound d t))).trans ?_
  exact le_of_eq (by ring)
