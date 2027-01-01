import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairCycleAnchor
import AFTD.Kb.GameTheoryEconomics.RankPairProtectedEntry
import AFTD.Kb.GameTheoryEconomics.RankPairSingleAnchor

/-!
# rank_pair_connected_transfer

Topic: social_choice   Node: 1a880e8cae9c

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Component criterion for a unit transfer for binary X-rays.

In two permutations of ranks zero through n−1, suppose zero and n−1 belong to the same connected component of the graph joining the two ranks at each row. Equivalently, every vertex predicate constant across every row takes the same value at zero and n−1. Then the row sums after a unit transfer from any row to any row are still a sum of two rank permutations.
-/

namespace RankTransferConnected
open Finset

private lemma exceptOne {n} (A B : Equiv.Perm (Fin n)) (x : Fin n) (P : Fin n → Prop)
    (h : ∀ i, i ≠ x → (P (A i) ↔ P (B i))) : ∀ i, P (A i) ↔ P (B i) := by
  classical
  let f (a) : ℤ := if P a then 1 else 0
  have t : (∑ i, (f (A i) - f (B i))) = 0 := by
    rw [Finset.sum_sub_distrib,Equiv.sum_comp A f,Equiv.sum_comp B f,sub_self]
  rw [sum_eq_single x] at t
  · intro i
    by_cases e : i = x
    · subst i
      by_cases a : P (A x) <;> by_cases b : P (B x) <;> simp [f,a,b] at t ⊢
    · exact h i e
  · intro i _ ne
    simp [f,h i ne]
  · simp

private lemma orbit {n} (A B : Equiv.Perm (Fin n)) (y z : Fin n)
    (conn : ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R (A y) ↔ R (A z))) :
    ∃ k : ℕ, (fun i => B.symm (A i))^[k] y = z := by
  let v (i) := B.symm (A i)
  let F i := ∃ k : ℕ, v^[k] y = i
  let R r := F (A.symm r)
  have ha (i) : R (A i) ↔ F i := by simp [R]
  have hb (i) : R (B i) ↔ F (A.symm (B i)) := Iff.rfl
  have rs (i) (ne : i ≠ y) : R (A i) ↔ R (B i) := by
    rw [ha,hb]
    constructor
    · rintro ⟨k,hk⟩
      cases k with
      | zero => exact (ne hk.symm).elim
      | succ k =>
        refine ⟨k,?_⟩
        rw [Function.iterate_succ_apply'] at hk
        apply (B.symm.injective.comp A.injective)
        simpa [Function.comp_def,v] using hk
    · rintro ⟨k,hk⟩
      refine ⟨k+1,?_⟩
      rw [Function.iterate_succ_apply',hk]
      simp [v]
  exact (ha z).mp ((conn R (exceptOne A B y R rs)).mp ((ha y).mpr ⟨0,rfl⟩))

private lemma give {n} (C D : Equiv.Perm (Fin n)) (p q b : Fin n)
    (high : b.val+1=n)
    (link : ∀ R : Fin n → Prop, (∀ i, R (C i) ↔ R (D i)) → (R (C p) ↔ R b)) :
    ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = p then 1 else 0) =
      (C i).val + (D i).val + (if i = q then 1 else 0) := by
  let U := C.trans Fin.revPerm
  let V := D.trans Fin.revPerm
  let z := C.symm b
  have cz : C z = b := C.apply_symm_apply _
  have lo : (U z).val = 0 := by
    simp only [U,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev,cz]
    omega
  have path := orbit U V p z (fun R h => by
    have := link (fun i => R (Fin.revPerm i)) h
    simpa only [U,Equiv.trans_apply,cz] using this)
  have u : ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = q then 1 else 0) =
      (U i).val + (V i).val + (if i = p then 1 else 0) := by
    by_cases e : z = p
    · exact rank_pair_single_anchor n U V q p (e ▸ lo)
    exact rank_pair_cycle_anchor n U V z p q lo e path
  obtain ⟨E,F,r⟩ := u
  refine ⟨E.trans Fin.revPerm,F.trans Fin.revPerm,fun i => ?_⟩
  have u := r i
  simp only [U,V,Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev] at u ⊢
  omega

end RankTransferConnected
open RankTransferConnected Finset
set_option maxHeartbeats 1800000

theorem rank_pair_connected_transfer (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y a b : Fin n)
    (low : a.val = 0) (high : b.val+1=n)
    (connected : ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R a ↔ R b)) :
    ∃ E F : Equiv.Perm (Fin n), ∀ i,
      (E i).val + (F i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  classical
  let K r := ∀ R : Fin n → Prop, (∀ i, R (A i) ↔ R (B i)) → (R a ↔ R r)
  have ka : K a := fun _ _ => Iff.rfl
  have kb : K b := connected
  have edge (i) : K (A i) ↔ K (B i) :=
    ⟨fun c R h => (c R h).trans (h i),fun c R h => (c R h).trans (h i).symm⟩
  by_cases mem : K (A x)
  · exact give A B x y b high fun R h => (mem R h).symm.trans (kb R h)
  let Z := univ.filter fun i => K (A i)
  have mark (i) : i ∈ Z ↔ K (A i) := by simp [Z]
  have xy : x ≠ A.symm a := by
    intro e
    apply mem
    rw [e,A.apply_symm_apply]
    exact ka
  have xp : 0 < (A x).val := by
    have := A.injective.ne xy
    rw [A.apply_symm_apply] at this
    omega
  let T i := (A i).val + (B i).val - if i = x then 1 else 0
  have orig (i) : (A i).val + (B i).val = T i + if i = x then 1 else 0 := by
    by_cases e : i = x
    · subst i; simp [T]; omega
    · simp [T,e]
  have fix (i) (hi : i ∈ Z) : (A i).val + (B i).val = T i := by
    have e : i ≠ x := fun h => mem (h ▸ (mark i).mp hi)
    simp [T,e]
  obtain ⟨C,D,p,hit,guard,tot⟩ := rank_pair_protected_entry n T Z
    (fun i => (A i).val) (fun i => (B i).val) fix
    ⟨A,B,x,fun _ _ => .inl rfl,orig⟩
  have link (R : Fin n → Prop) (h : ∀ i, R (C i) ↔ R (D i)) : R (C p) ↔ R b := by
    let P r := K r ∧ R r
    have agree (i) (ne : i ≠ p) : P (A i) ↔ P (B i) := by
      by_cases c : K (A i)
      · have q := (mark i).mpr c
        have g := guard i q
        have old := fix i q
        have new := tot i
        rw [if_neg ne] at new
        have alt : C i = A i ∧ D i = B i ∨ C i = B i ∧ D i = A i := by omega
        have r := h i
        have eq : R (A i) ↔ R (B i) := by
          rcases alt with ⟨e,f⟩|⟨e,f⟩ <;> rw [e,f] at r
          · exact r
          · exact r.symm
        exact and_congr (edge i) eq
      · simp only [P,← edge i,c,false_and]
    have all := exceptOne A B p P agree
    have root (r) (hr : K r) : R r ↔ R b := by
      have e := (hr P all).symm.trans (kb P all)
      simpa only [P,hr,kb,true_and] using e
    rcases hit with m|z
    · have k := (mark p).mp m
      have v := guard p m
      have alt : C p = A p ∨ C p = B p ∨ D p = A p ∨ D p = B p := by omega
      rcases alt with e|e|e|e
      · rw [e]; exact root _ k
      · rw [e]; exact root _ ((edge p).mp k)
      · rw [h p,e]; exact root _ k
      · rw [h p,e]; exact root _ ((edge p).mp k)
    · rw [show C p = a by omega]; exact root _ ka
  obtain ⟨E,F,r⟩ := give C D p y b high link
  refine ⟨E,F,fun i => ?_⟩
  have := r i
  have := tot i
  have := orig i
  omega
