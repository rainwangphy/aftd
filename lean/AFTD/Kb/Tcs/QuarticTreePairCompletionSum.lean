import AFTD.Prelude
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.G

/-!
# quartic_tree_pair_completion_sum

Topic: graphs   Node: eba787643b9d

Provenance: helper lemma. OP-3798, AFTD question from op3440_pinned_tour_parity, with the tree count from arXiv:2304.05299, Theorem 5.17. Write a and b for the two counts of supported even sets. The indicator of a=b=1 is 2ab−a²b² modulo eight. Expand a² and b² around 3a−2 and 3b−2. The residuals multiply to a multiple of four and complementary splits cancel their contributions. Count completions of one pair, then of a triple. Swapping the first two sets cancels the case of just one uncovered edge.

Let E be a finite set with at least three elements. Let C be a family of subsets for which every X contains either one or an even number of members, and two disjoint members always miss at least two elements of E. Suppose 2M subsets X have both X and its complement containing exactly one member. Then M modulo four is the number modulo four of ordered pairs a,b in C for which the complement of their union belongs to C.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3400
namespace Q3798
noncomputable section
variable {E : Type*} [Fintype E] [DecidableEq E]

def cnt (C : Finset (Finset E)) (X : Finset E) := (C.filter fun c => c ⊆ X).card

abbrev R := ZMod 8

lemma times8 (k : ℕ) (h : 3 ≤ k) : (2:R)^k=0 := by
  rw [show k=3+(k-3) by omega,pow_add,show (2:R)^3=0 by decide,zero_mul]

lemma four (k : ℕ) (h : 2 ≤ k) : 2*(2:R)^k=0 := by
  rw [←pow_succ',times8 _ (by omega)]

lemma complement (f : Finset E → R) : (∑ X, f Xᶜ) = ∑ X, f X :=
  Equiv.sum_comp (⟨(·ᶜ),(·ᶜ),fun x => compl_compl x,fun x => compl_compl x⟩ : Finset E ≃ Finset E) f

lemma flip {α : Type*} (S : Finset α) (f : α → R) (F : α → α)
    (h : ∀ i ∈ S, F i ∈ S) (inv : ∀ i, F (F i)=i)
    (same : ∀ i ∈ S, f (F i) = f i)
    (twice : ∀ i ∈ S, 2*f i=0)
    (zero : ∀ i ∈ S, F i=i → f i=0) :
    ∑ i ∈ S, f i=0 := by
  apply sum_involution (fun i _ => F i)
  · intro i hi;rw [same i hi,←two_mul,twice i hi]
  · intro i hi ne eq;exact ne (zero i hi eq)
  · exact h
  · exact fun i _ => inv i

def completions (a b : Finset E) : R :=
    if a ⊆ bᶜ then 2^((a ∪ b)ᶜ).card else 0


def bit (a X : Finset E) : R := if a ⊆ X then 1 else 0

lemma comp (a b : Finset E) :
    (∑ X : Finset E, bit a X*bit b Xᶜ)=completions a b := by
  have eq (X : Finset E) : bit a X*bit b Xᶜ =
      if a ⊆ X ∧ X ⊆ bᶜ then (1:R) else 0 := by
    unfold bit
    have h : b ⊆ Xᶜ ↔ X ⊆ bᶜ := Finset.subset_compl_comm
    split_ifs <;> simp <;> tauto
  simp_rw [eq]
  rw [sum_boole]
  have e : (univ.filter fun X : Finset E => a ⊆ X ∧ X ⊆ bᶜ)=Icc a bᶜ := by
    ext; simp
  rw [e,completions]
  split
  · next h =>
    have he : (a ∪ b)ᶜ=bᶜ \ a := by ext;simp;tauto
    rw [card_Icc_finset h,he,card_sdiff_of_subset h]
    push_cast;rfl
  next h =>
    have he : Icc a bᶜ=∅ := eq_empty_iff_forall_notMem.mpr fun X hX => h (le_trans (mem_Icc.mp hX).1 (mem_Icc.mp hX).2)
    rw [he,card_empty,Nat.cast_zero]

lemma cntsum (C : Finset (Finset E)) (X : Finset E) :
    (cnt C X : R) = ∑ a ∈ C, bit a X := by simp only [bit,cnt,sum_boole]

lemma sumtwo (C : Finset (Finset E)) (big : 3 ≤ Fintype.card E)
    (miss : ∀ a ∈ C, ∀ b ∈ C, a ⊆ bᶜ → 2 ≤ ((a ∪ b)ᶜ).card) :
    (∑ X : Finset E, (cnt C X:R)*cnt C Xᶜ)=0 := by
  simp_rw [cntsum,sum_mul_sum]
  rw [sum_comm]
  have swap (a : Finset E) : (∑ X : Finset E, ∑ b ∈ C, bit a X*bit b Xᶜ) = ∑ b ∈ C, ∑ X : Finset E, bit a X*bit b Xᶜ := sum_comm
  simp_rw [swap]
  simp_rw [comp]
  rw [←sum_product']
  apply flip _ _ Prod.swap
  · intro i hi;simpa [mem_product,and_comm] using hi
  · exact Prod.swap_swap
  · rintro ⟨a,b⟩ h
    simp only [Prod.swap,completions]
    rw [union_comm b a]
    have e : b ⊆ aᶜ ↔ a ⊆ bᶜ := Finset.subset_compl_comm
    split_ifs <;> tauto
  · rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := mem_product.mp h
    dsimp only [completions]
    split
    · next l => exact four _ (miss _ ha _ hb l)
    rw [mul_zero]
  · rintro ⟨a,b⟩ h he
    have eq : b=a := congrArg Prod.fst he
    subst b
    dsimp only [completions]
    split
    · next l =>
      have empty : a=∅ := disjoint_self.mp (Finset.subset_compl_iff_disjoint_right.mp l)
      simp [empty,times8 _ big]
    rfl

lemma comp3 (C : Finset (Finset E)) (a b : Finset E) :
    (∑ X : Finset E, bit a X*bit b X*(cnt C Xᶜ:R)) =
    ∑ c ∈ C, completions (a∪b) c := by
  have e (X) : bit a X*bit b X=bit (a∪b) X := by
    unfold bit
    have h : a∪b ⊆ X ↔ a ⊆ X ∧ b ⊆ X := union_subset_iff
    split_ifs <;> simp <;> tauto
  simp_rw [e,cntsum,mul_sum]
  rw [sum_comm];simp_rw [comp]

def rem3 (C : Finset (Finset E)) (a b : Finset E) :=
  (∑ c ∈ C, 2*completions (a∪b) c) - (if (a∪b)ᶜ ∈ C then 2 else 0)

lemma remterm (s c : Finset E) :
    2*completions s c-(if c=sᶜ then 2 else 0) =
    if s ⊆ cᶜ ∧ ((s∪c)ᶜ).card=1 then 4 else 0 := by
  have z : s ⊆ cᶜ → ((s∪c)ᶜ).card=0 → c=sᶜ := by
    intro h e
    have empty := card_eq_zero.mp e
    ext i
    have y : i ∉ (s∪c)ᶜ := by simp [empty]
    have l : i ∈ s → i ∈ cᶜ := fun g => h g
    simp only [mem_compl,mem_union] at y l ⊢
    tauto
  by_cases same : c=sᶜ
  · subst c
    simp [completions]
  rw [if_neg same,sub_zero,completions]
  by_cases h : s ⊆ cᶜ
  · simp only [h,if_true,true_and]
    split
    · next e => rw [e,pow_one];decide
    next e => exact four _ (by have := mt (z h) same;omega)
  simp [h]

lemma remform (C : Finset (Finset E)) (a b : Finset E) :
    rem3 C a b = ∑ c ∈ C, if (a∪b) ⊆ cᶜ ∧ (((a∪b)∪c)ᶜ).card=1 then 4 else 0 := by
  simp_rw [←remterm,sum_sub_distrib]
  simp [rem3]

lemma sumthree (C : Finset (Finset E))
    (miss : ∀ a ∈ C, ∀ b ∈ C, a ⊆ bᶜ → 2 ≤ ((a ∪ b)ᶜ).card) :
    (∑ X : Finset E, 2*((cnt C X:R)^2*cnt C Xᶜ)) =
    ∑ a ∈ C, ∑ b ∈ C, if (a∪b)ᶜ ∈ C then (2:R) else 0 := by
  have zz : (∑ i ∈ C ×ˢ C, rem3 C i.1 i.2) = 0 := by
    apply flip _ _ Prod.swap
    · intro i hi;simpa [mem_product,and_comm] using hi
    · exact Prod.swap_swap
    · intro i hi
      simp only [Prod.fst_swap,Prod.snd_swap,rem3,union_comm i.2 i.1]
    · intro i hi
      rw [remform,mul_sum]
      exact sum_eq_zero fun c _ => by split <;> decide
    · rintro ⟨a,b⟩ h he
      have e : b=a := congrArg Prod.fst he
      subst b
      rw [remform,union_idempotent]
      refine sum_eq_zero fun c hc => if_neg fun e => ?_
      have t := miss a (mem_product.mp h).1 c hc e.1
      exact (by omega : 2 ≤ (1:ℕ) → False) (e.2 ▸ t)
  rw [sum_product] at zz
  have eq (X : Finset E) : (cnt C X:R)^2*cnt C Xᶜ =
      ∑ a ∈ C, ∑ b ∈ C, bit a X*bit b X*(cnt C Xᶜ:R) := by
    rw [sq,cntsum C X,sum_mul_sum,sum_mul]
    simp_rw [sum_mul]
  have swap (a : Finset E) : (∑ X : Finset E, ∑ b ∈ C, bit a X*bit b X*(cnt C Xᶜ:R)) =
      ∑ b ∈ C, ∑ c ∈ C, completions (a∪b) c := by
    rw [sum_comm];simp_rw [comp3]
  rw [←mul_sum]
  simp_rw [eq]
  rw [sum_comm]
  simp_rw [swap,mul_sum]
  simp only [rem3,sum_sub_distrib] at zz
  exact sub_eq_zero.mp zz


def residual (a : R) := (a-1)*(a-2)
def first (a b : R) := -3*a^2*b+2*a^2-6*a
def last (a b : R) := 4-residual a*residual b
lemma iden (a b : ℕ) (ha : a=1 ∨ Even a) (hb : b=1 ∨ Even b) :
    (if a=1 ∧ b=1 then (1:R) else 0) =
    first a b + first b a + 11*(a:R)*b + last a b := by
  have e (i j : R) : first i j + first j i + 11*i*j + last i j = 2*i*j-i^2*j^2 := by
    unfold first last residual;ring
  rw [e]
  rcases ha with rfl|⟨i,rfl⟩ <;> rcases hb with rfl|⟨j,rfl⟩
  · norm_num
  · rw [if_neg (by omega)]
    push_cast
    exact (by decide : ∀ j : R, 0=2*1*(j+j)-1^2*(j+j)^2) j
  · rw [if_neg (by omega)]
    push_cast
    exact (by decide : ∀ i : R, 0=2*(i+i)*1-(i+i)^2*1^2) i
  rw [if_neg (by omega)]
  push_cast
  exact (by decide : ∀ i j : R, 0=2*(i+i)*(j+j)-(i+i)^2*(j+j)^2) i j

lemma master (E : Type*) [Fintype E] [DecidableEq E] (big : 3 ≤ Fintype.card E)
    (C : Finset (Finset E)) (powers : ∀ X, cnt C X=1 ∨ Even (cnt C X))
    (miss : ∀ a ∈ C, ∀ b ∈ C, a ⊆ bᶜ → 2 ≤ ((a ∪ b)ᶜ).card) :
    (∑ X : Finset E, if cnt C X=1 ∧ cnt C Xᶜ=1 then (1:R) else 0) =
    ∑ a ∈ C, ∑ b ∈ C, if (a∪b)ᶜ ∈ C then (2:R) else 0 := by
  have z : (∑ X : Finset E, last (cnt C X) (cnt C Xᶜ))=0 := by
    apply flip _ _ (fun X => Xᶜ)
    · exact fun _ _ => mem_univ _
    · exact fun _ => compl_compl _
    · intro i _
      rw [compl_compl];unfold last;ring
    · intro i _
      exact (by decide : ∀ a b : R, 2*last a b=0) _ _
    · intro X _ h
      have ne := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card E)
      obtain ⟨e⟩ := ne
      have bad : e ∈ Xᶜ ↔ e ∈ X := by rw [h]
      simp only [mem_compl] at bad;tauto
  have c := complement (fun X => first (cnt C X) (cnt C Xᶜ))
  simp only [compl_compl] at c
  simp_rw [fun X : Finset E => iden _ _ (powers X) (powers Xᶜ),sum_add_distrib]
  rw [c,z,add_zero,show (∑ X, 11*(cnt C X:R)*cnt C Xᶜ) = 0 by
    simp_rw [mul_assoc,←mul_sum,sumtwo C big miss,mul_zero],add_zero,←two_mul,mul_sum]
  rw [←sumthree C miss]
  refine sum_congr rfl fun X _ => ?_
  exact (by decide : ∀ a b : R, 2*first a b = 2*(a^2*b)) _ _
end
end Q3798

theorem quartic_tree_pair_completion_sum {E : Type*} [Fintype E] [DecidableEq E]
    (big : 3 ≤ Fintype.card E) (C : Finset (Finset E))
    (powers : ∀ X : Finset E, (C.filter fun c => c ⊆ X).card=1 ∨
      Even (C.filter fun c => c ⊆ X).card)
    (miss : ∀ a ∈ C, ∀ b ∈ C, a ⊆ bᶜ → 2 ≤ ((a ∪ b)ᶜ).card) (M : ℕ)
    (pairs : 2*M = (Finset.univ.filter fun X : Finset E =>
      (C.filter fun c => c ⊆ X).card=1 ∧ (C.filter fun c => c ⊆ Xᶜ).card=1).card) :
    M % 4 = (∑ a ∈ C, ∑ b ∈ C, if (a∪b)ᶜ ∈ C then 1 else 0) % 4 := by
  let N := ∑ a ∈ C, ∑ b ∈ C, if (a∪b)ᶜ ∈ C then (1:ℕ) else 0
  have eq : ((2*M:ℕ):ZMod 8) = ((2*N:ℕ):ZMod 8) := by
    rw [pairs,←sum_boole]
    apply (Q3798.master E big C powers miss).trans
    unfold N
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sum,mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    split <;> simp
  have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mp eq
  change 2*M%8=2*N%8 at hh
  change M%4=N%4
  omega
