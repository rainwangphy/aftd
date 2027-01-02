import AFTD.Prelude

/-!
# rank_walk_cyclic

Topic: social_choice   Node: fd3e0b7b1ef2

Provenance: formalization of a published result. Source: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Cyclic case of the theorem in A combinatorial problem on abelian groups, §2, Proc. AMS 3 (1952), 584–587, https://doi.org/10.1090/S0002-9939-1952-0050579-7. See also https://arxiv.org/abs/2605.16478.

For every nonzero natural m and natural list h indexed by Fin m with sum divisible by m, there is a permutation P of Fin m such that i ↦ (i+h(P(i))) mod m is injective.
-/

open Finset

namespace RankWalk

variable {G : Type} [AddCommGroup G] [DecidableEq G]

/-- In row order A and column order B the labels in K have prescribed differences. -/
def Assigned (d : G → G) (K : Finset G) :=
  ∃ A B : Equiv.Perm G, ∀ k ∈ K, A k + d k = B k

/-- The pending label i wants row B i - d i. Pair that row with the
    reserved column B r. Their sum stays fixed at each eviction.
    V contains the labels not yet placed along this path, including i and r.
    A column in V other than B i pairs only with a row still in V. -/
def Fresh (d : G → G) (V : Finset G) (r i : G) (A B : Equiv.Perm G) :=
  ∀ y ∈ V, y ≠ i → ∀ k, A k + B y = (B i - d i) + B r → k ∈ V

lemma swap_fresh {d : G → G} {V : Finset G} {r i j : G} {A B : Equiv.Perm G}
    (hy : Fresh d V r i A B) (vj : j ∈ V)
    (ji : j ≠ i)
    (target : A j = B i - d i) (old : A j + d j = B j) :
    Fresh d (V.erase i) r j ((Equiv.swap i j).trans A) ((Equiv.swap j r).trans B) := by
  intro y vy yj k eq
  simp only [Equiv.trans_apply,Equiv.swap_apply_left,Equiv.swap_apply_right] at eq
  have constant : B r - d j + B j = (B i - d i) + B r := by
    rw [← old,target]
    abel
  rw [constant] at eq
  have nv : Equiv.swap j r y ∈ V ∧ Equiv.swap j r y ≠ i := by
    by_cases yr : y = r
    · subst y
      rw [Equiv.swap_apply_right]
      exact ⟨vj,ji⟩
    rw [Equiv.swap_apply_of_ne_of_ne yj yr]
    exact ⟨(mem_erase.mp vy).2,(mem_erase.mp vy).1⟩
  have vk := hy _ nv.1 nv.2 _ eq
  have ki : k ≠ i := by
    intro h
    subst k
    rw [Equiv.swap_apply_left,target] at eq
    have e := B.injective (add_left_cancel eq)
    exact yj ((Equiv.swap j r).injective (e.trans (Equiv.swap_apply_left j r).symm))
  apply mem_erase.mpr
  refine ⟨ki,?_⟩
  by_cases kj : k = j
  · exact kj.symm ▸ vj
  rw [Equiv.swap_apply_of_ne_of_ne ki kj] at vk
  exact vk

lemma extend (d : G → G) (K : Finset G) (r : G) (hr : r ∉ K) (V : Finset G) :
    ∀ (i : G) (A B : Equiv.Perm G), i ∈ K → i ∈ V → r ∈ V →
      (∀ k ∈ K, k ≠ i → A k + d k = B k) →
      Fresh d V r i A B → Assigned d K := by
  refine Finset.strongInductionOn V ?_
  intro V ih i A B hi vi vr fixed fresh
  have ir : i ≠ r := fun e => hr (e ▸ hi)
  let j := A.symm (B i - d i)
  have target : A j = B i - d i := A.apply_symm_apply _
  have vj : j ∈ V := fresh r vr ir.symm j (congrArg (· + B r) target)
  let A' := (Equiv.swap i j).trans A
  have placed : A' i + d i = B i := by
    simp only [A',Equiv.trans_apply,Equiv.swap_apply_left,target,sub_add_cancel]
  have other (k) (hk : k ∈ K) (ki : k ≠ i) (kj : k ≠ j) : A' k + d k = B k := by
    simp only [A',Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ki kj,fixed k hk ki]
  by_cases again : j ∈ K ∧ j ≠ i
  · obtain ⟨hj,ji⟩ := again
    let B' := (Equiv.swap j r).trans B
    refine ih (V.erase i) (erase_ssubset vi) j A' B' hj (mem_erase.mpr ⟨ji,vj⟩)
      (mem_erase.mpr ⟨ir.symm,vr⟩) ?_
      (swap_fresh fresh vj ji target (fixed _ hj ji))
    intro k hk kj
    have kr : k ≠ r := fun e => hr (e ▸ hk)
    have b : B' k = B k := congrArg B (Equiv.swap_apply_of_ne_of_ne kj kr)
    rw [b]
    by_cases ki : k = i
    · exact ki.symm ▸ placed
    exact other k hk ki kj
  · refine ⟨A',B,fun k hk => ?_⟩
    by_cases ki : k = i
    · exact ki.symm ▸ placed
    exact other k hk ki (by intro e; subst k; exact again ⟨hk,ki⟩)

lemma partial_assignment (d : G → G) (r : G) (K : Finset G) (hr : r ∉ K)
    [Fintype G] : Assigned d K := by
  induction K using Finset.induction_on with
  | empty =>
    exact ⟨Equiv.refl _,Equiv.refl _,fun _ h => (notMem_empty _ h).elim⟩
  | @insert i K hi ih =>
    obtain ⟨A,B,fixed⟩ := ih (fun h => hr (mem_insert_of_mem h))
    refine extend d _ r hr univ i A B (mem_insert_self _ _) (mem_univ _) (mem_univ _)
      (fun k hk ki => fixed k ((mem_insert.mp hk).resolve_left ki)) ?_
    exact fun _ _ _ _ _ => mem_univ _

/-- Once the other differences are fixed, the sum determines the reserved one. -/
lemma differences [Fintype G] (d : G → G) (total : ∑ i, d i = 0) :
    ∃ P Q : Equiv.Perm G, ∀ x, x + d (P x) = Q x := by
  obtain ⟨A,B,h⟩ := partial_assignment d 0 (univ.erase 0) (notMem_erase _ _)
  have sum : ∑ i, (A i + d i - B i) = 0 := by
    have a : ∑ i, A i = ∑ i : G, i := Equiv.sum_comp A id
    have b : ∑ i, B i = ∑ i : G, i := Equiv.sum_comp B id
    rw [sum_sub_distrib,sum_add_distrib,a,b,total,add_zero,sub_self]
  have last : A 0 + d 0 = B 0 := by
    rw [sum_eq_single_of_mem 0 (mem_univ _) _] at sum
    · exact sub_eq_zero.mp sum
    · exact fun i _ hi => sub_eq_zero.mpr (h _ (mem_erase.mpr ⟨hi,mem_univ _⟩))
  refine ⟨A.symm,A.symm.trans B,fun x => ?_⟩
  obtain ⟨i,rfl⟩ := A.surjective x
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  by_cases e : i = 0
  · exact e.symm ▸ last
  exact h i (mem_erase.mpr ⟨e,mem_univ _⟩)

end RankWalk

open scoped Fin.NatCast

theorem rank_walk_cyclic (m : ℕ) [NeZero m] (h : Fin m → ℕ) (total : m ∣ ∑ i, h i) :
    ∃ P : Equiv.Perm (Fin m), Function.Injective (fun i : Fin m => (i.val + h (P i)) % m) := by
  let d : Fin m → Fin m := fun i => h i
  have cast_sum (S : Finset (Fin m)) : ∑ i ∈ S, d i = ((∑ i ∈ S, h i : ℕ) : Fin m) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [sum_insert hi,sum_insert hi,ih,Nat.cast_add]
  have s : ∑ i, d i = 0 :=
    (cast_sum univ).trans (Fin.natCast_eq_zero.mpr total)
  obtain ⟨P,Q,e⟩ := RankWalk.differences d s
  have val (i : Fin m) : (i.val + h (P i)) % m = (Q i).val := by
    rw [← Fin.val_natCast,Nat.cast_add,Fin.cast_val_eq_self]
    exact congrArg Fin.val (e i)
  refine ⟨P,fun i j eq => ?_⟩
  exact Q.injective (Fin.ext ((val i).symm.trans (eq.trans (val j))))
