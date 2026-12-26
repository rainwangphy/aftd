import AFTD.Prelude

/-!
# mms_seventh_price_obstruction

Topic: fair_division   Node: df12ed16a3f6

Provenance: original. Related work: OP-4106, IN-2760. Refutes a proposed local price comparison for improving Corollary 1.2 of arXiv:2612.31277 via two stages. See state/campaigns/subadditive_half_mms/seventh.md and experiment 79860. Only the auxiliary comparison is refuted.

There exist finite types of goods and indices, a family C of subsets of the goods indexed by the indices, and nonnegative real prices p of total 7. Every two goods, including equal ones, lie together in some member of C. Any seven members of C leave some good uncovered. Any set S from which the union of any four members of C leaves at least three goods has p-price at least 3. For every other nonnegative price vector q, allowing q equal to p, one can remove two members of C and one good so that seven times the q-price of the remaining goods is at most twice the q-price of all goods. Choices of members may repeat.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 2200
namespace MmsSeventh
open Finset
open scoped Classical
noncomputable section
abbrev Dir := Fin 7 × Fin 4
abbrev Slot := (Fin 7 × Fin 7) ⊕ Fin 4
abbrev G := Fin 7 ⊕ (Fin 4 × (Fin 7 → Dir))
abbrev L := Slot × Dir
abbrev Place := Fin 7 ⊕ (Fin 4 × Bool)

def takes : L → G → Prop
  | (.inl i,_), .inl j => i.1 = j ∨ i.2 = j
  | (.inl _,d), .inr u => ∀ l, u.2 l ≠ d
  | (.inr _,_), .inl _ => False
  | (.inr i,_), .inr u => i = u.1

def mask (l : L) : Finset G := univ.filter (takes l)
lemma mem (l : L) (z : G) : z ∈ mask l ↔ takes l z := by simp [mask]

def dir (z : G) : Fin 7 → Dir := Sum.elim (fun _ _ => (0,0)) Prod.snd z
def tag (z : G) : Fin 7 := Sum.elim id (fun _ => 0) z

lemma pairs (z y : G) : ∃ i, z ∈ mask i ∧ y ∈ mask i := by
  let u : Fin 7 × Bool → Dir := fun e => if e.2 then dir y e.1 else dir z e.1
  have no : ¬Function.Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Dir] at this
  unfold Function.Surjective at no
  push Not at no
  obtain ⟨d,hd⟩ := no
  refine ⟨(.inl (tag z,tag y),d), (mem _ _).mpr ?_, (mem _ _).mpr ?_⟩
  · cases z with
    | inl j => exact Or.inl rfl
    | inr a => exact fun k => hd (k,false)
  · cases y with
    | inl j => exact Or.inr rfl
    | inr a => exact fun k => hd (k,true)

def place : L → Bool → Place
  | (.inl a,_), false => .inl a.1
  | (.inl a,_), true => .inl a.2
  | (.inr i,_), b => .inr (i,b)

lemma rank (f : Fin 7 → L) : ∃ z, ∀ j, z ∉ mask (f j) := by
  let u : Fin 7 × Bool → Place := fun e => place (f e.1) e.2
  have fail : ¬Function.Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Place] at this
  unfold Function.Surjective at fail
  push Not at fail
  obtain ⟨i,hi⟩ := fail
  have avoid (j b) : place (f j) b ≠ i := hi (j,b)
  cases i with
  | inl i =>
    refine ⟨.inl i,fun j => ?_⟩
    rw [mem]
    have t := avoid j false
    have r := avoid j true
    rcases e : f j with ⟨b,d⟩
    rw [e] at t r
    cases b <;> simp [takes,place] at t r ⊢
    exact ⟨t,r⟩
  | inr a =>
    refine ⟨.inr (a.1,fun k => (f k).2),fun j => ?_⟩
    rw [mem]
    have t := avoid j a.2
    rcases e : f j with ⟨b,d⟩
    rw [e] at t
    cases b with
    | inl u => exact fun h => h j (congrArg Prod.snd e)
    | inr u => exact fun h => t (congrArg Sum.inr (Prod.ext h rfl))

def K (i : Fin 4) : L := (.inr i,(0,0))
def tags : Finset G := univ.image (fun i : Fin 7 => (Sum.inl i : G))

lemma tag_mem (z : G) : z ∈ tags ↔ ∀ i, z ∉ mask (K i) := by
  cases z with
  | inl j => simp [tags,K,mem,takes]
  | inr u => simp [tags,K,mem,takes]

def A (d : Dir) : L := (.inl (d.1+1,d.1+2),d)
def B (d : Dir) : L := (.inl (d.1+3,d.1+4),d)
def hole (d : Dir) : G := .inl (d.1+5)
def left (d : Dir) := univ \ (mask (A d) ∪ mask (B d) ∪ {hole d})

lemma occurs (z : G) : (univ.filter fun d => z ∈ left d).card ≤ 8 := by
  cases z with
  | inl i =>
    let u : Bool × Fin 4 → Dir := fun e => (if e.1 then i else i+1, e.2)
    refine le_trans (b:=(univ.image u).card) (card_le_card ?_)
      (card_image_le.trans (by simp))
    rintro ⟨k,j⟩ h
    simp only [mem_filter, left, mem_sdiff,mem_union,mem_singleton,mem,A,B,hole,takes,
      Sum.inl.injEq] at h
    have same : ∀ a b : Fin 7, ¬(((a+1=b ∨ a+2=b) ∨ a+3=b ∨ a+4=b) ∨ a+5=b) →
        b=a ∨ b+1=a := by decide
    rcases same k i (by tauto) with h|h
    · exact mem_image.mpr ⟨(true,j),mem_univ _,Prod.ext h rfl⟩
    · exact mem_image.mpr ⟨(false,j),mem_univ _,Prod.ext h rfl⟩
  | inr u =>
    refine le_trans (b:=(univ.image u.2).card) (card_le_card ?_)
      (card_image_le.trans (by simpa only [card_univ,Fintype.card_fin] using (show 7 ≤ 8 by decide)))
    intro d h
    have t : ¬takes (A d) (.inr u) := by
      intro a
      exact (mem_sdiff.mp (mem_filter.mp h).2).2 (mem_union.mpr
        (.inl (mem_union.mpr (.inl ((mem _ _).mpr a)))))
    change ¬∀ l, u.2 l ≠ d at t
    push Not at t
    obtain ⟨j,hj⟩ := t
    exact mem_image.mpr ⟨j,mem_univ _,hj⟩

lemma avg (p : G → ℝ) (hp : ∀ z, 0 ≤ p z) : ∃ d, 7 * (∑ z ∈ left d, p z) ≤ 2 * ∑ z, p z := by
  let t (d : Dir) := ∑ z ∈ left d, p z
  have eq (d : Dir) : t d = ∑ z, if z ∈ left d then p z else 0 := by
    rw [← sum_filter]
    simp [t]
  have b : ∑ d, t d ≤ 8 * ∑ z, p z := by
    simp only [eq]
    rw [sum_comm,mul_sum]
    refine sum_le_sum fun z _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast occurs z) (hp z)
  by_contra! bad
  have gt : (∑ _d : Dir, 2 * ∑ z, p z) < ∑ d, 7*t d :=
    sum_lt_sum_of_nonempty univ_nonempty (fun d _ => bad d)
  rw [sum_const,card_univ,← mul_sum,nsmul_eq_mul] at gt
  have sz : Fintype.card Dir = 28 := by simp [Dir]
  rw [sz] at gt
  norm_num only at gt
  linarith only [gt,b]
end
end MmsSeventh

open Finset MmsSeventh in
theorem mms_seventh_price_obstruction :
    ∃ (α ι : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Fintype ι)
      (C : ι → Finset α) (p : α → ℝ),
      (∀ z y, ∃ i, z ∈ C i ∧ y ∈ C i) ∧ (∀ f : Fin 7 → ι, ∃ z, ∀ j, z ∉ C (f j)) ∧
      (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 7 ∧
      (∀ S : Finset α, (∀ f : Fin 4 → ι, 3 ≤ (S \ univ.biUnion (fun j => C (f j))).card) →
        3 ≤ ∑ z ∈ S, p z) ∧
      ∀ q : α → ℝ, (∀ z, 0 ≤ q z) → ∃ i j : ι, ∃ z : α,
        7 * (∑ e ∈ univ \ (C i ∪ C j ∪ {z}), q e) ≤ 2 * ∑ e, q e := by
  classical
  let p (z : G) : ℝ := if z ∈ tags then 1 else 0
  have ps (S : Finset G) : (∑ z ∈ S, p z) = ((S.filter fun z => z ∈ tags).card:ℝ) := by
    unfold p
    rw [← sum_filter]
    simp
  refine ⟨G,L,inferInstance,inferInstance,inferInstance,mask,p,pairs,rank,
    fun z => by unfold p; split <;> norm_num,?_,?_,?_⟩
  · have tc : tags.card = 7 := by
      rw [tags,card_image_of_injective]
      · simp
      exact fun _ _ => Sum.inl.inj
    rw [ps,show (univ.filter fun z => z ∈ tags) = tags by ext; simp,tc]
    norm_num
  · intro S h
    have st : S \ univ.biUnion (fun j => mask (K j)) = S.filter fun z => z ∈ tags := by
      ext z
      simp only [mem_sdiff,mem_biUnion,mem_univ,true_and,mem_filter,tag_mem,not_exists]
    have e := h K
    rw [st] at e
    rw [ps]
    exact_mod_cast e
  · intro q hq
    obtain ⟨d,hd⟩ := avg q hq
    exact ⟨A d,B d,hole d,hd⟩
