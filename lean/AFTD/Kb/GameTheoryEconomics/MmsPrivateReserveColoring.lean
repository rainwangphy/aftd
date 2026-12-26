import AFTD.Prelude

/-!
# mms_private_reserve_coloring

Topic: fair_division   Node: d4a54d213bc7

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

For finite types of players and labels with decidable equality, fix a subset M of players, a Boolean color per player, sets of labels S x and H x and a nonnegative integer s x per player. Write k for the total number of players. Fix natural numbers d,w and a map tag from the two colors to Fin d. Suppose d ≥ 2 and k times ((d−1)^w + choose(k+w,w)) is strictly less than d^w. If every player x in M satisfies s x ≤ k and s x + 2w ≤ |S x| + 1, some labeling by Fin d satisfies every player in M. Each such x either has a label in S x intersect H x tagged with its own color's tag, or has strictly more than s x labels in S x minus H x that avoid the other color's tag.
-/

set_option maxHeartbeats 1000000
namespace MmsRareSlots
open Finset
open scoped Classical
noncomputable section
variable {ι β : Type} [DecidableEq ι] [DecidableEq β] [Fintype ι] [Fintype β]
variable {d w : ℕ}

def box (S : Finset β) (L : Finset (Fin d)) : Finset (β → Fin d) :=
  Fintype.piFinset fun h => if h ∈ S then L else univ

lemma boxMem {S : Finset β} {L : Finset (Fin d)} {f : β → Fin d} :
    f ∈ box S L ↔ ∀ h ∈ S, f h ∈ L := by
  rw [box,Fintype.mem_piFinset]
  exact ⟨fun v h m => by simpa [m] using v h,
    fun v h => by split <;> first | exact v _ ‹_› | exact mem_univ _⟩

lemma boxSize (S : Finset β) (L : Finset (Fin d)) :
    (box S L).card * d^S.card = L.card^S.card * d^(Fintype.card β) := by
  have factor (m : ℕ) : (∏ h : β, if h ∈ S then m else 1) = m^S.card := by
    rw [← prod_filter]
    simp
  rw [box,Fintype.card_piFinset,← factor d,← factor L.card,← card_univ (α:=β),
    ← prod_const,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl ?_
  intro h _
  by_cases k : h ∈ S
  · simp [k]
  simp [k]

def usable (S H : Finset β) (own opp : Fin d) (s : ℕ) (f : β → Fin d) :=
  (∃ h ∈ S ∩ H, f h = own) ∨ s < ((S \ H).filter fun h => f h ≠ opp).card

lemma rare (S H : Finset β) (own opp : Fin d) (k s : ℕ)
    (small : s ≤ k) (deg : s + 2*w ≤ S.card + 1) :
    (univ.filter fun f => ¬ usable S H own opp s f).card * d^w ≤
      ((d-1)^w + (k+w).choose w) * d^(Fintype.card β) := by
  by_cases high : w ≤ (S ∩ H).card
  · obtain ⟨T,sub,c⟩ := exists_subset_card_eq high
    let L := univ.erase own
    have le : (univ.filter fun f => ¬ usable S H own opp s f) ⊆ box T L := by
      intro f m
      apply boxMem.mpr
      exact fun h n => mem_erase.mpr
        ⟨fun e => (mem_filter.mp m).2 (.inl ⟨h,sub n,e⟩),mem_univ _⟩
    have sz := boxSize T L
    have q : L.card = d-1 := by simp [L]
    rw [c,q] at sz
    exact (Nat.mul_le_mul_right _ (card_le_card le)).trans
      (sz.le.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  have enough : s+w ≤ (S \ H).card := by
    have t := card_sdiff_add_card_inter S H
    omega
  obtain ⟨T,sub,c⟩ := exists_subset_card_eq enough
  let J := powersetCard w T
  let B := fun W : Finset β => box W ({opp} : Finset (Fin d))
  have le : (univ.filter fun f => ¬ usable S H own opp s f) ⊆ J.biUnion B := by
    intro f m
    have t := le_of_not_gt (show ¬ s < ((S \ H).filter fun h => f h ≠ opp).card from
      fun e => (mem_filter.mp m).2 (.inr e))
    have l := (card_le_card (filter_subset_filter (fun h => f h ≠ opp) sub)).trans t
    have v : w ≤ (T.filter fun h => f h = opp).card := by
      have sum := card_filter_add_card_filter_not (s:=T) (fun h => f h = opp)
      change (T.filter fun h => ¬ f h = opp).card ≤ s at l
      omega
    obtain ⟨W,r,a⟩ := exists_subset_card_eq v
    exact mem_biUnion.mpr ⟨W,mem_powersetCard.mpr ⟨r.trans (filter_subset _ _),a⟩,
      boxMem.mpr (fun h u => mem_singleton.mpr (mem_filter.mp (r u)).2)⟩
  refine (Nat.mul_le_mul_right (d^w) ((card_le_card le).trans card_biUnion_le)).trans ?_
  rw [Finset.sum_mul]
  have eq (W) (m : W ∈ J) : (B W).card * d^w = d^(Fintype.card β) := by
    simpa only [B,(mem_powersetCard.mp m).2,card_singleton,one_pow,one_mul] using
      boxSize W ({opp} : Finset (Fin d))
  rw [sum_congr rfl eq,sum_const,smul_eq_mul]
  have m : J.card = (s+w).choose w := by simp [J,c]
  rw [m]
  exact Nat.mul_le_mul_right _
    ((Nat.choose_le_choose w (Nat.add_le_add_right small w)).trans (Nat.le_add_left _ _))

end
end MmsRareSlots

open scoped Classical in
theorem mms_private_reserve_coloring {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] (M : Finset ι) (c : ι → Bool)
    (S H : ι → Finset β) (s : ι → ℕ) (d w : ℕ) (tag : Bool → Fin d) :
    2 ≤ d →
    Fintype.card ι * ((d-1)^w + (Fintype.card ι + w).choose w) < d^w →
    (∀ x ∈ M, s x ≤ Fintype.card ι) →
    (∀ x ∈ M, s x + 2*w ≤ (S x).card + 1) →
    ∃ f : β → Fin d, ∀ x ∈ M,
      (∃ h ∈ S x ∩ H x, f h = tag (c x)) ∨
      s x < ((S x \ H x).filter fun h => f h ≠ tag (!c x)).card := by
  classical
  intro hd low small deg
  let B := fun x => Finset.univ.filter fun f =>
    ¬ MmsRareSlots.usable (S x) (H x) (tag (c x)) (tag (!c x)) (s x) f
  let K := (d-1)^w + (Fintype.card ι + w).choose w
  have cap : (M.biUnion B).card * d^w ≤ Fintype.card ι * K * d^(Fintype.card β) := by
    refine (Nat.mul_le_mul_right _ Finset.card_biUnion_le).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (fun x m => MmsRareSlots.rare (S x) (H x) (tag (c x))
      (tag (!c x)) _ _ (small x m) (deg x m))).trans ?_
    rw [Finset.sum_const,smul_eq_mul,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Finset.card_le_univ _))
  have l : (M.biUnion B).card < (Finset.univ : Finset (β → Fin d)).card := by
    rw [Finset.card_univ,Fintype.card_fun,Fintype.card_fin]
    have u := cap.trans_lt (Nat.mul_lt_mul_of_pos_right low (by positivity))
    rw [mul_comm (d^w)] at u
    exact lt_of_mul_lt_mul_right u (by omega)
  obtain ⟨f,_,n⟩ := Finset.not_subset.mp
    (show ¬ Finset.univ ⊆ M.biUnion B from fun z => l.not_ge (Finset.card_le_card z))
  exact ⟨f,fun x m => Classical.byContradiction fun v =>
    n (Finset.mem_biUnion.mpr ⟨x,m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v⟩⟩)⟩
