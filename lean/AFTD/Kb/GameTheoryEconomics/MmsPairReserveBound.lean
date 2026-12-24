import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve

/-!
# mms_pair_reserve_bound

Topic: fair_division   Node: d4d35223c233

Provenance: original. Related work: OP-4106, session 7 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/branches.md. Compare the known-agent mixed allocations in arXiv:2502.05141, and the two-label obstructions with four or five tests in mms_pair_reserve_matching and mms_pair_reserve_obstruction.

Take any type of goods with decidable equality and two finite label types β, γ. The classes A i within the first row are pairwise disjoint finite sets, as are B j within the second. There are monotone self-dual rules X i on A i and Y j on B j. For each i choose any finite set s i of second-row labels. For every j in s i there exists a third row of three pairwise disjoint finite classes with monotone self-dual rules on them, allowed to depend on i and j, such that no three pairwise disjoint sets win for X i, Y j and one of the third-row rules respectively. Then four times the sum over i of the cardinalities of s i is at most three times the sum of the cardinalities of β and γ.
-/

namespace MmsBranch
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {x y z : Player α}
variable {D E : Fin 3 → Finset α} {i : Fin 3} {H K S T : Finset α}

structure Shut (x y : Player α) (D : Fin 3 → Finset α) : Prop where
  dis : Pairwise fun i j => Disjoint (D i) (D j)
  meet : ∀ i A B G H, x.W A → y.W B → Disjoint A B → x.W G → y.W H → Disjoint G H →
    ¬ Disjoint ((A ∪ B) ∩ D i) (G ∪ H)

lemma Shut.turn (h : Shut x y D) : Shut y x D where
  dis := h.dis
  meet := by
    intro i A B G H a b d c e f
    rw [union_comm A B, union_comm G H]
    exact h.meet i B A H G b a d.symm e c f.symm

lemma except_one (x : Player α) (d : Pairwise fun i j => Disjoint (D i) (D j))
    (a : Fin 3) : ∃ i, i ≠ a ∧ ¬ x.W (D i) := by
  have ex : ∀ a : Fin 3, ∃ i j : Fin 3, i ≠ a ∧ j ≠ a ∧ i ≠ j := by decide
  obtain ⟨i,j,e,f,n⟩ := ex a
  by_cases r : x.W (D i)
  · exact ⟨j,f,fun s => clash x r s (d n)⟩
  exact ⟨i,e,r⟩

lemma good_pair (x : Player α) (d : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ i j, i ≠ j ∧ ¬ x.W (D i) ∧ ¬ x.W (D j) := by
  obtain ⟨j,_,a⟩ := except_one x d 0
  obtain ⟨i,n,b⟩ := except_one x d j
  exact ⟨i,j,n,b,a⟩

lemma both (x y : Player α) (d : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ i, ¬ x.W (D i) ∧ ¬ y.W (D i) := by
  obtain ⟨i,j,e,f,g⟩ := good_pair x d
  by_cases r : y.W (D i)
  · exact ⟨j,g,fun s => clash y r s (d e)⟩
  exact ⟨i,f,r⟩

lemma avoid (x : Player α) (h : ¬ x.W S) : x.W (x.C \ S) :=
  not_not.mp (mt (x.dual.2 _).mpr h)

lemma Shut.charge (h : Shut x y D) (a : x.W H) (e : Disjoint H y.C)
    (b : ¬ y.W (D i)) (c : y.W T) : x.W ((H ∩ D i) ∪ T) := by
  by_contra bad
  apply h.meet i H _ _ (y.C ∩ T) a (avoid y b) (e.mono_right sdiff_subset)
    (avoid x bad) ((mms_self_dual_local y.dual _).mpr c)
  all_goals
    simp only [disjoint_left,mem_union,mem_inter,mem_sdiff] at e ⊢
    grind

lemma Shut.hit (h : Shut x y D) (g : Shut x z E) (yz : Disjoint y.C z.C) :
    x.W (y.C ∪ z.C) := by
  by_contra bad
  have w := avoid x bad
  obtain ⟨p,q,n,b,c⟩ := good_pair y h.dis
  obtain ⟨j,e,f⟩ := both y z g.dis
  have d := h.dis n
  have r := avoid y e
  have s := avoid z f
  have u : Disjoint (x.C \ (y.C ∪ z.C)) y.C := by
    simp only [disjoint_left,mem_sdiff,mem_union]
    grind
  refine g.meet j _ _ _ _ (h.charge w u b r) s ?_ (h.charge w u c r) s ?_ ?_
  all_goals
    simp only [disjoint_left,mem_inter,mem_union,mem_sdiff] at yz d ⊢
    grind

lemma Shut.target (h : Shut x y D) (g : Shut x z E) (yz : Disjoint y.C z.C) :
    y.W x.C := by
  by_contra bad
  have w := avoid y bad
  have v : x.W y.C := by
    by_contra no
    obtain ⟨i,b,c⟩ := both x y h.dis
    refine h.meet i _ _ _ _ (avoid x no) (avoid y c) ?_ (avoid x b) w ?_ ?_
    all_goals
      simp only [disjoint_left,mem_inter,mem_sdiff,mem_union]
      grind
  obtain ⟨i,j,n,b,c⟩ := good_pair z g.dis
  obtain ⟨p,q,m,e,f⟩ := good_pair x h.dis
  have a := g.charge v yz b (avoid z c)
  have l := g.charge v yz c (avoid z b)
  have t := h.turn.charge w (by simp only [disjoint_left,mem_sdiff]; grind) e
    ((mms_self_dual_local x.dual _).mpr a)
  have r := h.turn.charge w (by simp only [disjoint_left,mem_sdiff]; grind) f
    ((mms_self_dual_local x.dual _).mpr l)
  have u := g.dis n
  have k := h.dis m
  apply clash y ((mms_self_dual_local y.dual _).mpr t) r
  simp only [disjoint_left,mem_inter,mem_union,mem_sdiff] at yz u k ⊢
  grind

def bad (x y : Player α) : Prop := ∃ D, Shut x y D

lemma bad.rev (h : bad x y) : bad y x := by
  obtain ⟨d,p⟩ := h
  exact ⟨d,p.turn⟩

variable {β γ : Type}

def fee (x y : Player α) (n : ℕ) : ℕ :=
  if n ≤ 1 then 3 else 1 + if x.W y.C then 1 else 0

lemma forced (Y : β → Player α) (A : Finset β)
    (d : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (h : ∀ i ∈ A, bad x (Y i)) (u : 1 < A.card) (a : β) (v : a ∈ A) :
    (Y a).W x.C := by
  obtain ⟨b,bA,n⟩ := exists_mem_ne u a
  obtain ⟨_,p⟩ := h a v
  obtain ⟨_,q⟩ := h b bA
  exact p.target q (d n.symm)

lemma budget (Y : β → Player α) (A : Finset β)
    (d : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (h : ∀ i ∈ A, bad x (Y i)) : ∑ i ∈ A, fee x (Y i) A.card ≤ 3 := by
  classical
  have hit (a b : β) (aa : a ∈ A) (bb : b ∈ A) (n : a ≠ b) :
      x.W ((Y a).C ∪ (Y b).C) := by
    obtain ⟨_,p⟩ := h a aa
    obtain ⟨_,q⟩ := h b bb
    exact p.hit q (d n)
  have three : A.card ≤ 3 := by
    by_contra! big
    obtain ⟨a,b,c,e,aa,bb,cc,ee,ab,ac,ae,bc,be,ce⟩ := three_lt_card_iff.mp big
    apply clash x (hit a b aa bb ab) (hit c e cc ee ce)
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨d ac,d ae⟩,
      disjoint_union_right.mpr ⟨d bc,d be⟩⟩
  by_cases low : A.card ≤ 1
  · simp only [fee,if_pos low,sum_const,smul_eq_mul]
    omega
  have one : (A.filter fun i => x.W (Y i).C).card ≤ 1 := by
    by_contra! many
    obtain ⟨a,b,aa,bb,n⟩ := one_lt_card_iff.mp many
    exact clash x (mem_filter.mp aa).2 (mem_filter.mp bb).2 (d n)
  have two : 2 < A.card → (A.filter fun i => x.W (Y i).C).card = 0 := by
    intro big
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro a va
    obtain ⟨aa,w⟩ := mem_filter.mp va
    obtain ⟨b,c,bb,cc,n⟩ := one_lt_card_iff.mp
      (show 1 < (A.erase a).card by rw [card_erase_of_mem aa]; omega)
    obtain ⟨e,f⟩ := mem_erase.mp bb
    obtain ⟨g,l⟩ := mem_erase.mp cc
    exact clash x (hit b c f l n) w (disjoint_union_left.mpr ⟨d e,d g⟩)
  simp only [fee,if_neg low,sum_add_distrib,sum_const,smul_eq_mul,mul_one]
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  omega

lemma count [Fintype β] [Fintype γ] (X : β → Player α) (Y : γ → Player α)
    (s : β → Finset γ) (t : γ → Finset β) (e : ∀ i j, j ∈ s i ↔ i ∈ t j)
    (a : Pairwise fun i j => Disjoint (X i).C (X j).C)
    (b : Pairwise fun i j => Disjoint (Y i).C (Y j).C)
    (h : ∀ i, ∀ j ∈ s i, bad (X i) (Y j)) :
    4 * (∑ i, (s i).card) ≤ 3 * (Fintype.card β + Fintype.card γ) := by
  classical
  have g (j) (i) (p : i ∈ t j) : bad (Y j) (X i) := (h i j ((e i j).mpr p)).rev
  let f (i : β) (j : γ) := fee (X i) (Y j) (s i).card
  let k (i : β) (j : γ) := fee (Y j) (X i) (t j).card
  have bound (i) (j) (ij : j ∈ s i) : 4 ≤ f i j + k i j := by
    by_cases u : (s i).card ≤ 1
    · unfold f k fee
      simp only [if_pos u]
      split_ifs <;> omega
    by_cases v : (t j).card ≤ 1
    · unfold f k fee
      simp only [if_neg u,if_pos v]
      split_ifs <;> omega
    have p := forced Y (s i) b (h i) (lt_of_not_ge u) j ij
    have q := forced X (t j) a (g j) (lt_of_not_ge v) i ((e i j).mp ij)
    simp [f,k,fee,u,v,p,q]
  have sw : ∑ i, ∑ j ∈ s i, k i j = ∑ j, ∑ i ∈ t j, k i j := by
    calc
      _ = ∑ i, ∑ j, if j ∈ s i then k i j else 0 := by simp [← sum_filter]
      _ = _ := by
        rw [sum_comm]
        simp_rw [e]
        simp [← sum_filter]
  calc
    _ = ∑ i, ∑ _j ∈ s i, (4 : ℕ) := by simp [mul_sum,mul_comm]
    _ ≤ ∑ i, ∑ j ∈ s i, (f i j + k i j) :=
      sum_le_sum fun i _ => sum_le_sum fun j ij => bound i j ij
    _ = (∑ i, ∑ j ∈ s i, f i j) + ∑ j, ∑ i ∈ t j, k i j := by
      simp only [sum_add_distrib,sw]
    _ ≤ (∑ _i : β, (3 : ℕ)) + ∑ _j : γ, (3 : ℕ) :=
      Nat.add_le_add (sum_le_sum fun i _ => budget Y (s i) b (h i))
        (sum_le_sum fun j _ => budget X (t j) a (g j))
    _ = _ := by simp [mul_add,add_mul,mul_comm]

lemma closed {R : Fin 3 → Finset α → Prop}
    (d : Pairwise fun i j => Disjoint (D i) (D j)) (r : ∀ i, mms_self_dual (D i) (R i))
    (h : ¬ ∃ i S T U, x.W S ∧ y.W T ∧ R i U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U) :
    Shut x y D := by
  refine ⟨d,?_⟩
  have occ (i) (A B) (a : x.W A) (b : y.W B) (q : Disjoint A B) : R i (A ∪ B) := by
    apply ((r i).2 _).mpr
    intro w
    refine h ⟨i,A,B,_,a,b,w,q,?_,?_⟩
    all_goals
      simp only [disjoint_left,mem_sdiff,mem_union]
      grind
  intro i A B G H a b q e f t g
  apply ((r i).2 _).mp (occ i G H e f t)
  refine (r i).1 _ _ ?_ ((mms_self_dual_local (r i) _).mpr (occ i A B a b q))
  simp only [subset_iff,disjoint_left,mem_sdiff,mem_inter] at g ⊢
  grind

end
end MmsBranch


open MmsAnchor MmsBranch

theorem mms_pair_reserve_bound {α β γ : Type} [DecidableEq α] [Fintype β] [Fintype γ]
    (A : β → Finset α) (B : γ → Finset α)
    (X : β → Finset α → Prop) (Y : γ → Finset α → Prop)
    (s : β → Finset γ) :
    (Pairwise fun i j => Disjoint (A i) (A j)) →
    (Pairwise fun i j => Disjoint (B i) (B j)) →
    (∀ i, mms_self_dual (A i) (X i)) → (∀ j, mms_self_dual (B j) (Y j)) →
    (∀ i, ∀ j ∈ s i, ∃ (D : Fin 3 → Finset α) (R : Fin 3 → Finset α → Prop),
      (Pairwise fun k l => Disjoint (D k) (D l)) ∧ (∀ k, mms_self_dual (D k) (R k)) ∧
      ¬ ∃ k S T U, X i S ∧ Y j T ∧ R k U ∧ Disjoint S T ∧ Disjoint S U ∧ Disjoint T U) →
    4 * (∑ i, (s i).card) ≤ 3 * (Fintype.card β + Fintype.card γ) := by
  classical
  intro a b c d h
  let x (i) : Player α := ⟨A i,X i,c i⟩
  let y (j) : Player α := ⟨B j,Y j,d j⟩
  let t (j) := Finset.univ.filter fun i => j ∈ s i
  apply MmsBranch.count x y s t (by simp [t]) a b
  intro i j v
  obtain ⟨D,R,e,f,g⟩ := h i j v
  exact ⟨D,MmsBranch.closed e f g⟩
