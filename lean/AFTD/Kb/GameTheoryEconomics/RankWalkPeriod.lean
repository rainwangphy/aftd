import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankWalkCyclic

/-!
# rank_walk_period

Topic: social_choice   Node: 16a36aee6311

Provenance: helper lemma. IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. Intermediate periodic construction for integer permutation displacements, using the cyclic difference theorem from https://doi.org/10.1090/S0002-9939-1952-0050579-7.

For positive m and natural b, let h on Fin m have entries at most 2b and total mb. There is a permutation P on Fin m and finite subsets U(i) of the naturals with U(m)=U(0), each of cardinality b contained in [0,2b) at indices zero through m, and each step i<m inserts h(P(i)) outside U(i), producing exactly zero and the successors of U(i+1).
-/

open Finset
open scoped Classical

namespace RankWalk

def Step (U V : Finset ℕ) (h : ℕ) : Prop :=
  h ∉ U ∧ insert h U = insert 0 (V.image Nat.succ)

end RankWalk

namespace RankWalk.Period

/-- A slot x belongs to the state at k if a throw landing at k+x was
    made strictly before k. Its originating row is taken modulo m. -/
noncomputable def state {m : ℕ} (H : ℕ) (g : Fin m → ℕ) (k : ℕ) : Finset ℕ :=
  (range H).filter fun x => ∃ i : Fin m,
    x < g i ∧ (k+x) % m = (i.val + g i) % m

lemma mem_state {m H : ℕ} {g : Fin m → ℕ} (bound : ∀ i, g i ≤ H) (k x : ℕ) :
    x ∈ state H g k ↔ ∃ i : Fin m, x < g i ∧ (k+x) % m = (i.val + g i) % m := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨i,lt,_⟩ := h
  exact mem_range.mpr (lt.trans_le (bound i))

lemma closed {m H : ℕ} {g : Fin m → ℕ} (bound : ∀ i, g i ≤ H) :
    state H g m = state H g 0 := by
  ext x
  simp only [mem_state bound,Nat.add_mod_left,zero_add]

lemma arrives {m : ℕ} [NeZero m] {g : Fin m → ℕ}
    (inj : Function.Injective (fun i : Fin m => (i.val + g i) % m)) (i : Fin m) :
    ∃ j : Fin m, (i.val + 0) % m = (j.val + g j) % m := by
  let f (j : Fin m) : Fin m := ⟨(j.val + g j) % m,Nat.mod_lt _ (NeZero.pos _)⟩
  have hi : Function.Injective f := fun _ _ e => inj (congrArg Fin.val e)
  obtain ⟨j,hj⟩ := (Finite.injective_iff_bijective.mp hi).surjective i
  rw [add_zero,Nat.mod_eq_of_lt i.isLt]
  exact ⟨j,congrArg Fin.val hj.symm⟩

lemma inserted {m H : ℕ} {g : Fin m → ℕ}
    (bound : ∀ i, g i ≤ H) (i : Fin m) (x : ℕ) :
    x ∈ insert (g i) (state H g i.val) ↔
      ∃ j : Fin m, x ≤ g j ∧ (i.val+x) % m = (j.val + g j) % m := by
  rw [mem_insert,mem_state bound]
  constructor
  · rintro (rfl|⟨j,lt,eq⟩)
    · exact ⟨i,le_rfl,rfl⟩
    · exact ⟨j,lt.le,eq⟩
  · rintro ⟨j,le,eq⟩
    rcases lt_or_eq_of_le le with lt|rfl
    · exact Or.inr ⟨j,lt,eq⟩
    have a : i.val % m = j.val % m := Nat.ModEq.add_right_cancel' (g j) eq
    rw [Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] at a
    exact Or.inl (congrArg g (Fin.ext a).symm)

lemma step {m H : ℕ} [NeZero m] {g : Fin m → ℕ}
    (bound : ∀ i, g i ≤ H)
    (inj : Function.Injective (fun i : Fin m => (i.val + g i) % m)) (i : Fin m) :
    Step (state H g i.val) (state H g (i.val+1)) (g i) := by
  constructor
  · intro h
    obtain ⟨j,lt,eq⟩ := (mem_state bound _ _).mp h
    exact lt.ne (congrArg g (inj eq))
  · ext x
    rw [inserted bound]
    cases x with
    | zero =>
      obtain ⟨j,h⟩ := arrives inj i
      exact iff_of_true ⟨j,Nat.zero_le _,h⟩ (mem_insert_self _ _)
    | succ y =>
      have a : i.val + y.succ = i.val + 1 + y := by omega
      simp only [mem_insert, Nat.succ_ne_zero, false_or, mem_image,
        Nat.succ.injEq, exists_eq_right, mem_state bound, a, Nat.succ_le_iff]

lemma values {U V : Finset ℕ} {h : ℕ} (s : Step U V h) :
    U.card = V.card ∧ h + (∑ x ∈ U, x) = (∑ x ∈ V, x) + V.card := by
  have z : 0 ∉ V.image Nat.succ := by simp
  have eq := congrArg card s.2
  rw [card_insert_of_notMem s.1,card_insert_of_notMem z,
    card_image_of_injective _ Nat.succ_injective] at eq
  have moment := congrArg (fun S : Finset ℕ => ∑ x ∈ S, x) s.2
  rw [sum_insert s.1,sum_insert z,sum_image Nat.succ_injective.injOn] at moment
  simp only [Nat.succ_eq_add_one,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,zero_add] at moment
  exact ⟨Nat.succ.inj eq,moment⟩

lemma telescope {m : ℕ} (f : ℕ → ℕ) (close : f m = f 0) :
    (∑ i : Fin m, f (i.val+1)) = ∑ i : Fin m, f i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1)) m,Fin.sum_univ_eq_sum_range f m]
  have eq := (sum_range_succ' f m).symm.trans (sum_range_succ f m)
  rw [close] at eq
  exact Nat.add_right_cancel eq

lemma constant {m b : ℕ} [NeZero m] {g : Fin m → ℕ} {U : ℕ → Finset ℕ}
    (total : ∑ i, g i = m*b) (close : U m = U 0)
    (st : ∀ i : Fin m, Step (U i.val) (U (i.val+1)) (g i)) :
    ∀ k, k ≤ m → (U k).card = b := by
  have same (k : ℕ) (km : k ≤ m) : (U k).card = (U 0).card := by
    induction k with
    | zero => rfl
    | succ k ih => exact (values (st ⟨k,km⟩)).1.symm.trans (ih (by omega))
  let f (k : ℕ) := ∑ x ∈ U k, x
  have cost (i : Fin m) : g i + f i.val = f (i.val+1) + (U 0).card := by
    have a := (values (st i)).2
    rwa [same (i.val+1) i.isLt] at a
  have eq := sum_congr (s₁ := univ) rfl (fun i _ => cost i)
  rw [sum_add_distrib,sum_add_distrib,total,telescope f (by unfold f; rw [close]),
    sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at eq
  have mul : m * (U 0).card = m*b := by omega
  exact fun k km => (same k km).trans (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) mul)

/-- The bound on each throw can be arbitrary. The mean determines the
    number of occupied slots in every state of the closed walk. -/
lemma build {m b H : ℕ} [NeZero m] (h : Fin m → ℕ)
    (bound : ∀ i, h i ≤ H) (total : ∑ i, h i = m*b)
    (perm : ∃ P : Equiv.Perm (Fin m),
      Function.Injective (fun i : Fin m => (i.val + h (P i)) % m)) :
    ∃ (P : Equiv.Perm (Fin m)) (U : ℕ → Finset ℕ), U m = U 0 ∧
      (∀ i, i ≤ m → (U i).card = b ∧ ∀ x ∈ U i, x < H) ∧
      ∀ i : Fin m, Step (U i.val) (U (i.val+1)) (h (P i)) := by
  obtain ⟨P,inj⟩ := perm
  let g (i : Fin m) := h (P i)
  have gg : ∑ i, g i = m*b := (Equiv.sum_comp P h).trans total
  have ub (i) : g i ≤ H := bound _
  have close := closed ub
  have st := step ub inj
  have qty := constant gg close st
  refine ⟨P,state H g,close,?_,st⟩
  exact fun i hi => ⟨qty i hi,fun x hx => mem_range.mp (mem_filter.mp hx).1⟩

end RankWalk.Period

theorem rank_walk_period (m b : ℕ) [NeZero m] (h : Fin m → ℕ)
    (bound : ∀ i, h i ≤ 2*b) (total : ∑ i, h i = m*b) :
    ∃ (P : Equiv.Perm (Fin m)) (U : ℕ → Finset ℕ), U m = U 0 ∧
      (∀ i, i ≤ m → (U i).card = b ∧ ∀ x ∈ U i, x < 2*b) ∧
      ∀ i : Fin m, RankWalk.Step (U i.val) (U (i.val+1)) (h (P i)) := by
  exact RankWalk.Period.build h bound total (rank_walk_cyclic m h ⟨b,total⟩)
