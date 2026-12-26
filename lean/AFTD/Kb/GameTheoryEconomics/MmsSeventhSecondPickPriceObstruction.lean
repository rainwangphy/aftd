import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPickAgainstMatching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_seventh_second_pick_price_obstruction

Topic: fair_division   Node: db84cdd23733

Provenance: helper lemma. OP-4106, IN-2833. Modified the seven-tag masks from IN-2760, state/campaigns/subadditive_half_mms/seventh.md, to test the stronger criterion using actual second-player strategies in both stages of the approach to arXiv:2612.31277.

There is a finite monotone winning family where every pair loses and no seven losing sets cover the board. Nonnegative prices totaling seven give price at least three to every bundle having a second-player win on one side of each cut. Yet for any nonnegative prices some second-player losing bundle has complement worth at most two sevenths of the total.
-/

set_option maxHeartbeats 2400000
set_option maxRecDepth 3200
namespace MmsGamePrice
open Finset
open scoped Classical
noncomputable section
abbrev Dir := Fin 7 × Fin 4
abbrev Word := Fin 7 → Dir
abbrev Slot := (Fin 7 × Fin 7) ⊕ (Word → Fin 4)
abbrev G := Fin 7 ⊕ (Fin 4 × (Fin 7 → Dir))
abbrev L := Slot × Dir
abbrev Place := Fin 7 ⊕ (Fin 4 × Bool)

def takes : L → G → Prop
  | (.inl i,_), .inl j => i.1 = j ∨ i.2 = j
  | (.inl _,d), .inr u => ∀ l, u.2 l ≠ d
  | (.inr _,_), .inl _ => False
  | (.inr i,_), .inr u => i u.2 = u.1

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

def place (w : Word) : L → Bool → Place
  | (.inl a,_), false => .inl a.1
  | (.inl a,_), true => .inl a.2
  | (.inr i,_), b => .inr (i w,b)

lemma rank (f : Fin 7 → L) : ∃ z, ∀ j, z ∉ mask (f j) := by
  let w : Word := fun k => (f k).2
  let u : Fin 7 × Bool → Place := fun e => place w (f e.1) e.2
  have fail : ¬Function.Surjective u := by
    intro h
    have := Fintype.card_le_of_surjective _ h
    simp [Place] at this
  unfold Function.Surjective at fail
  push Not at fail
  obtain ⟨i,hi⟩ := fail
  have avoid (j b) : place w (f j) b ≠ i := hi (j,b)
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
    refine ⟨.inr (a.1,w),fun j => ?_⟩
    rw [mem]
    have t := avoid j a.2
    rcases e : f j with ⟨b,d⟩
    rw [e] at t
    cases b with
    | inl u => exact fun h => h j (congrArg Prod.snd e)
    | inr u => exact fun h => t (congrArg Sum.inr (Prod.ext h rfl))

def K (i : Fin 4) : L := (.inr (fun _ => i),(0,0))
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

def Win (S : Finset G) := ∀ l, ¬ S ⊆ mask l

lemma mono : Monotone Win := by
  intro S T st w l h
  exact w l (st.trans h)

def side : G → Bool
  | .inl _ => false
  | .inr x => decide (x.1.val < 2)

lemma word_block (V : Finset G) (e : G) (b : Bool)
    (h : ∀ z ∈ V.erase e, z ∉ tags ∧ side z = b) :
    ¬ MmsPicking.play V Win false := by
  intro win
  have form (z : G) (hz : z ∈ V.erase e) :
      ∃ i : Fin 4, z = .inr (i,dir z) ∧ decide (i.val < 2) = b := by
    obtain ⟨a,c⟩ := h z hz
    cases z with
    | inl j => exact (a (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).elim
    | inr u => exact ⟨u.1,rfl,c⟩
  obtain ⟨S,ss,w,indS⟩ := mms_pick_against_matching V Win mono e (fun x y => dir x = dir y)
    (fun _ _ k => k.symm)
    (by
      intro x hx y hy z hz xy xz ry rz
      obtain ⟨i,ex,bi⟩ := form x hx
      obtain ⟨j,ey,bj⟩ := form y hy
      obtain ⟨k,ez,bk⟩ := form z hz
      rw [← ry] at ey
      rw [← rz] at ez
      have a : i ≠ j := fun g => xy (ex.trans (by rw [g,← ey]))
      have c : i ≠ k := fun g => xz (ex.trans (by rw [g,← ez]))
      have uniq : ∀ i j k : Fin 4, ∀ b : Bool,
          decide (i.val < 2) = b → decide (j.val < 2) = b → decide (k.val < 2) = b →
          i ≠ j → i ≠ k → j=k := by decide
      have eq := uniq i j k b bi bj bk a c
      exact ey.trans (by rw [eq,← ez])) win
  have sel (u : Word) : ∃ i : Fin 4, ∀ j : Fin 4, (.inr (j,u) : G) ∈ S → i=j := by
    by_cases k : ∃ i : Fin 4, (.inr (i,u) : G) ∈ S
    · obtain ⟨i,t⟩ := k
      exact ⟨i,fun j hj => congrArg Prod.fst (Sum.inr.inj (indS _ t _ hj rfl))⟩
    exact ⟨0,fun j hj => (k ⟨j,hj⟩).elim⟩
  choose f hf using sel
  apply w (.inr f,(0,0))
  intro z hz
  obtain ⟨i,ex,_⟩ := form z (ss hz)
  have k := hf (dir z) i (ex ▸ hz : (Sum.inr (i,dir z) : G) ∈ S)
  exact ex.symm ▸ (mem _ _).mpr k

lemma split (S : Finset G) (h : (S.filter fun z => z ∈ tags).card ≤ 2) :
    ∃ T ⊆ S, ¬ MmsPicking.play T Win false ∧ ¬ MmsPicking.play (S \ T) Win false := by
  let A := S.filter fun z => z ∈ tags
  have small : ∃ g h : G, ∀ z ∈ A, z = g ∨ z = h := by
    by_cases n : A.Nonempty
    · obtain ⟨g,hg⟩ := n
      have a : (A.erase g).card ≤ 1 := by
        rw [card_erase_of_mem hg]
        exact Nat.sub_le_iff_le_add.mpr h
      obtain ⟨u,hu⟩ := card_le_one_iff_subset_singleton.mp a
      exact ⟨g,u,fun z hz => or_iff_not_imp_left.mpr fun k =>
        mem_singleton.mp (hu (mem_erase.mpr ⟨k,hz⟩))⟩
    exact ⟨.inl 0,.inl 0,fun z hz => (n ⟨z,hz⟩).elim⟩
  obtain ⟨g,u,sz⟩ := small
  let T := S.filter fun z => z=g ∨ (z ∉ tags ∧ side z = true)
  refine ⟨T,filter_subset _ _,word_block T g true ?_,word_block _ u false ?_⟩
  · intro z hz
    obtain ⟨ne,t⟩ := mem_erase.mp hz
    exact (mem_filter.mp t).2.resolve_left ne
  intro z hz
  obtain ⟨ne,t⟩ := mem_erase.mp hz
  obtain ⟨zs,zt⟩ := mem_sdiff.mp t
  have a : z ∉ tags := fun m => zt (mem_filter.mpr
    ⟨zs,Or.inl ((sz z (mem_filter.mpr ⟨zs,m⟩)).resolve_right ne)⟩)
  exact ⟨a,Bool.eq_false_iff.mpr fun k => zt (mem_filter.mpr ⟨zs,Or.inr ⟨a,k⟩⟩)⟩


lemma block (d : Dir) :
    ¬ MmsPicking.play (mask (A d) ∪ mask (B d) ∪ {hole d}) Win false := by
  intro win
  let P : Finset G := {.inl (d.1+1), .inl (d.1+2)}
  let Q : Finset G := {.inl (d.1+3), .inl (d.1+4)}
  have dj : Disjoint P Q := by
    simp [P,Q]
  let R := fun x y => (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q)
  have unique (a b x y z : G) (h : x ∈ ({a,b} : Finset G)) (i : y ∈ ({a,b} : Finset G))
      (j : z ∈ ({a,b} : Finset G)) (ne : x ≠ y) (ne' : x ≠ z) : y = z := by
    simp only [mem_insert,mem_singleton] at h i j
    grind
  obtain ⟨S,ss,w,indS⟩ := mms_pick_against_matching _ Win mono (hole d) R
    (by unfold R; tauto)
    (by
      intro x _ y _ z _ a b h k
      rcases h with h|h <;> rcases k with k|k
      · exact unique _ _ x y z h.1 h.2 k.2 a b
      · exact (disjoint_left.mp dj h.1 k.1).elim
      · exact (disjoint_left.mp dj k.1 h.1).elim
      · exact unique _ _ x y z h.1 h.2 k.2 a b) win
  have choose (T : Finset G) (sub : T=P ∨ T=Q) :
      ∃ i : Fin 7, ∀ j : Fin 7, (.inl j : G) ∈ S → (.inl j : G) ∈ T → i=j := by
    by_cases n : ∃ i : Fin 7, (.inl i : G) ∈ S ∧ (.inl i : G) ∈ T
    · obtain ⟨i,is,it⟩ := n
      refine ⟨i,fun j js jt => Sum.inl.inj (indS _ is _ js ?_)⟩
      rcases sub with rfl|rfl
      · exact Or.inl ⟨it,jt⟩
      exact Or.inr ⟨it,jt⟩
    exact ⟨0,fun j a b => (n ⟨j,a,b⟩).elim⟩
  obtain ⟨i,hi⟩ := choose P (Or.inl rfl)
  obtain ⟨j,hj⟩ := choose Q (Or.inr rfl)
  apply w (.inl (i,j),d)
  intro z hz
  obtain ⟨ne,h⟩ := mem_erase.mp (ss hz)
  have k := (mem_union.mp h).resolve_right (fun t => ne (mem_singleton.mp t))
  rw [mem_union,mem,mem] at k
  rw [mem]
  cases z with
  | inl u =>
    rcases k with a|a
    · have r : d.1+1=u ∨ d.1+2=u := a
      exact Or.inl (hi u hz (by simp only [P,mem_insert,mem_singleton,Sum.inl.injEq]; tauto))
    have r : d.1+3=u ∨ d.1+4=u := a
    exact Or.inr (hj u hz (by simp only [Q,mem_insert,mem_singleton,Sum.inl.injEq]; tauto))
  | inr u => exact k.elim (fun t => t) (fun t => t)

end
end MmsGamePrice

open MmsGamePrice

open Finset in
theorem mms_seventh_second_pick_price_obstruction :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (W : Finset α → Prop) (p : α → ℝ),
      Monotone W ∧ (∀ a b : α, ¬ W {a,b}) ∧
      (∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ z, ∀ j, z ∉ f j) ∧
      (∀ z, 0 ≤ p z) ∧ (∑ z, p z) = 7 ∧
      (∀ S : Finset α, (∀ T ⊆ S,
        MmsPicking.play T W false ∨ MmsPicking.play (S \ T) W false) →
        3 ≤ ∑ z ∈ S, p z) ∧
      ∀ q : α → ℝ, (∀ z, 0 ≤ q z) → ∃ K : Finset α,
        ¬ MmsPicking.play K W false ∧ 7 * (∑ e ∈ univ \ K, q e) ≤ 2 * ∑ e, q e := by
  classical
  let p (z : G) : ℝ := if z ∈ tags then 1 else 0
  have ps (S : Finset G) : (∑ z ∈ S, p z) = ((S.filter fun z => z ∈ tags).card:ℝ) := by
    unfold p
    rw [← sum_filter]
    simp
  refine ⟨G,inferInstance,inferInstance,Win,p,MmsGamePrice.mono,?_,?_,
    fun z => by unfold p; split <;> norm_num,?_,?_,?_⟩
  · intro a b w
    obtain ⟨i,h,k⟩ := pairs a b
    exact w i (insert_subset h (singleton_subset_iff.mpr k))
  · intro f h
    have bad (j : Fin 7) : ∃ i, f j ⊆ mask i := by
      by_contra! n
      exact h j n
    choose i hi using bad
    obtain ⟨z,hz⟩ := rank i
    exact ⟨z,fun j a => hz j (hi j a)⟩
  · have tc : tags.card = 7 := by
      rw [tags,card_image_of_injective]
      · simp
      exact fun _ _ => Sum.inl.inj
    rw [ps,show (univ.filter fun z => z ∈ tags) = tags by ext; simp,tc]
    norm_num
  · intro S h
    rw [ps]
    suffices 3 ≤ (S.filter fun z => z ∈ tags).card by exact_mod_cast this
    by_contra! k
    obtain ⟨T,ss,a,b⟩ := MmsGamePrice.split S (by omega)
    exact b ((h T ss).resolve_left a)
  intro q hq
  obtain ⟨d,hd⟩ := avg q hq
  exact ⟨_,block d,hd⟩
