import AFTD.Prelude
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_stable_position_gain

Topic: combinatorics   Node: ac4798dcb30c

Provenance: helper lemma. IN-3731, helper for ulam_anticode_conjecture. OP-4544, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 §6 Problem 2. A condition guaranteeing the best deletion in ulam_no_drop_projection_gain. Experiments 97648 and 97805 locate the obstruction in transitive examples. Uses the position estimate from ulam_distance_witness.

Take a nonempty family F of orders of n letters with diameter at most d, n≥d+3. Suppose one position at distance more than d from some other position has the following property. Whenever two rows put the same letter there, deleting it leaves a common subsequence of length n−d. Then at some letter one can select more than |F|/n distinct projected orders of diameter at most d−1. No symmetry or maximality is required.
-/

namespace USlot
open UBound Finset
variable {n d : ℕ}

def Ready (F : Fam n) (d : ℕ) (i : Fin n) : Prop :=
  ∀ x : Fin n, ∀ a ∈ F, a i = x → ∀ b ∈ F, b i = x →
    UBound.dist a b (univ \ {x}) < d

def Fail (F : Fam n) (d : ℕ) : Prop :=
  ∀ x : Fin n, ∀ G ⊆ F, (∀ a ∈ G, ∀ b ∈ G, a ≠ b →
    0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d) →
    n * G.card ≤ F.card

def Move (F : Fam n) (i j : Fin n) : Prop :=
  ∀ x : Fin n, ∀ a ∈ F, a i = x →
    ∃ b ∈ F, b j = x ∧ Same a b (univ \ {x})

lemma movecomp {F : Fam n} {i j k : Fin n} (h : Move F i j) (t : Move F j k) :
    Move F i k := by
  intro x a ha e
  obtain ⟨b,hb,eb,ab⟩ := h x a ha e
  obtain ⟨c,hc,ec,bc⟩ := t x b hb eb
  exact ⟨c,hc,ec,ab.trans bc⟩

lemma pval {i x : Fin n} {a : Word n} (h : a i = x) : pos a x = i.val := by
  simp [pos,← h]

lemma dsame {S : Pool n} {a b : Word n} (h : Same a b S) :
    UBound.dist a b S = 0 := by
  have e := dist_le (S := S) (U := ∅) (a := a) (b := b) (by simpa using h)
  simpa using e

lemma sdist {S : Pool n} {a b : Word n} (h : UBound.dist a b S = 0) :
    Same a b S := by
  obtain ⟨U,_,e,ok⟩ := deletion a b S
  rw [card_eq_zero.mp (e.trans h),sdiff_empty] at ok
  exact ok

lemma at_one {x i : Fin n} {a b : Word n} (e : a i = x) (f : b i = x)
    (h : Same a b (univ \ {x})) : a = b := by
  apply UBound.fill a b {x} h
  intro z hz
  rw [mem_singleton.mp hz,pval e,pval f]

lemma separated {F : Fam n} (ok : Anti F d) {i j : Fin n} (gap : d < Nat.dist i.val j.val)
    {x : Fin n} {a b : Word n} (ha : a ∈ F) (e : a i = x) (hb : b ∈ F) (f : b j = x) :
    UBound.dist a b (univ \ {x}) < d := by
  obtain ⟨D,_,sz,s⟩ := deletion a b univ
  have small : D.card ≤ d := sz.le.trans (dist_of_lcs (ok _ ha _ hb))
  have hit : x ∈ D := by
    by_contra h
    have u := forced s (d := d) (by simpa using small) (mem_sdiff.mpr ⟨mem_univ x,h⟩)
    rw [pval e,pval f] at u
    exact gap.not_ge u
  have sub : ((univ \ {x}) \ D.erase x : Pool n) ⊆ univ \ D := by
    intro z hz
    simp only [mem_sdiff, mem_singleton, mem_erase, mem_univ] at hz ⊢
    exact ⟨trivial, fun hz' => hz.2 ⟨hz.1.2,hz'⟩⟩
  exact (dist_le (U := D.erase x) (s.mono sub)).trans_lt ((card_erase_lt_of_mem hit).trans_le small)

lemma transfer {F : Fam n} (ok : Anti F d) (bad : Fail F d) {i j : Fin n}
    (gap : d < Nat.dist i.val j.val) (r : Ready F d i) :
    Move F j i ∧ Ready F d j := by
  classical
  let B (x : Fin n) := F.filter fun a => a i = x
  have eq : (∑ x, (B x).card) = F.card := by
    simpa [B] using sum_card_fiberwise_eq_card_filter F univ (fun a => a i)
  have nice (x : Fin n) : ∀ a ∈ B x, ∀ b ∈ B x, a ≠ b →
      0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d := by
    intro a ha b hb ne
    obtain ⟨af,ea⟩ := mem_filter.mp ha
    obtain ⟨bf,eb⟩ := mem_filter.mp hb
    exact ⟨Nat.pos_of_ne_zero fun h => ne (at_one ea eb (sdist h)),r x a af ea b bf eb⟩
  have mv : Move F j i := by
    intro x a ha ea
    by_contra none
    have alone (b : Word n) (hb : b ∈ B x) :
        0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d := by
      obtain ⟨bf,eb⟩ := mem_filter.mp hb
      refine ⟨Nat.pos_of_ne_zero (fun he => none ⟨b,bf,eb,sdist he⟩),?_⟩
      rw [dist_symm]
      exact separated ok gap bf eb ha ea
    have sub : insert a (B x) ⊆ F := insert_subset ha (filter_subset _ _)
    have h := bad x _ sub (by
      intro u hu v hv ne
      by_cases eu : u = a
      · subst u
        exact alone _ ((mem_insert.mp hv).resolve_left (Ne.symm ne))
      have uin := (mem_insert.mp hu).resolve_left eu
      by_cases ev : v = a
      · subst v
        rw [dist_symm]
        exact alone _ uin
      exact nice x _ uin _ ((mem_insert.mp hv).resolve_left ev) ne)
    have miss : a ∉ B x := fun mem => none ⟨a,ha,(mem_filter.mp mem).2,Same.refl _ _⟩
    rw [card_insert_of_notMem miss, mul_add,mul_one] at h
    have less : (∑ y, n * (B y).card) < ∑ _y : Fin n, F.card := by
      refine sum_lt_sum (fun y _ => bad y (B y) (filter_subset _ _) (nice y)) ⟨x,mem_univ _,?_⟩
      have := x.isLt
      omega
    rw [← mul_sum,eq,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at less
    exact (lt_irrefl _ less)
  refine ⟨mv,?_⟩
  intro x a ha ea b hb eb
  obtain ⟨c,hc,ec,ac⟩ := mv x a ha ea
  have cb := separated ok gap hc ec hb eb
  have le := UBound.dist_triangle a c b (univ \ {x})
  rw [dsame ac,zero_add] at le
  exact le.trans_lt cb

lemma rotation {F : Fam n} (hn : 2 ≤ n)
    (mv : Move F ⟨0,by omega⟩ ⟨n-1,by omega⟩) :
    ∀ a ∈ F, (finRotate n).trans a ∈ F := by
  haveI : NeZero n := ⟨by omega⟩
  intro a ha
  obtain ⟨b,hb,eb,ab⟩ := mv (a 0) a ha rfl
  have edge : finRotate n ⟨n-1,by omega⟩ = 0 := by
    cases n with
    | zero => omega
    | succ m => exact finRotate_last
  have h : Same a ((finRotate n).trans a) (univ \ {a 0}) := by
    have nz (x : Fin n) (hx : x ∈ (univ \ {a 0} : Pool n)) : a.symm x ≠ 0 := by
      intro e
      exact (mem_sdiff.mp hx).2 (mem_singleton.mpr (a.symm_apply_eq.mp e))
    intro x hx y hy
    simp only [pos,Equiv.symm_trans_apply,coe_finRotate_symm_of_ne_zero (nz x hx),
      coe_finRotate_symm_of_ne_zero (nz y hy)]
    have h1 := Fin.val_ne_zero_iff.mpr (nz x hx)
    have h2 := Fin.val_ne_zero_iff.mpr (nz y hy)
    omega
  rw [at_one (show ((finRotate n).trans a) ⟨n-1,by omega⟩ = a 0 by
    rw [Equiv.trans_apply,edge]) eb (h.symm.trans ab)]
  exact hb

lemma interchange {F : Fam n} (hn : 2 ≤ n)
    (mv : Move F ⟨0,by omega⟩ ⟨1,by omega⟩) :
    ∀ a ∈ F, (Equiv.swap (⟨0,by omega⟩ : Fin n) (⟨1,by omega⟩ : Fin n)).trans a ∈ F := by
  intro a ha
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let c := (Equiv.swap i j).trans a
  obtain ⟨b,hb,eb,ab⟩ := mv (a i) a ha rfl
  have h : Same a c (univ \ {a i}) := by
    have code (x : Fin n) (hx : x ∈ (univ \ {a i} : Pool n)) :
        pos a x ≠ 0 ∧ pos c x = if pos a x = 1 then 0 else pos a x := by
      have hne : a.symm x ≠ i :=
        fun e => (mem_sdiff.mp hx).2 (mem_singleton.mpr (a.symm_apply_eq.mp e))
      refine ⟨fun h => hne (Fin.ext h),?_⟩
      change ((Equiv.swap i j).symm (a.symm x)).val = _
      rw [Equiv.symm_swap]
      split
      · rename_i e
        have ej : a.symm x = j := Fin.ext e
        rw [ej,Equiv.swap_apply_right]
      · rename_i e
        rw [Equiv.swap_apply_of_ne_of_ne hne (show a.symm x ≠ j from fun ej => e (congrArg Fin.val ej))]
        rfl
    intro x hx y hy
    obtain ⟨nx,eqx⟩ := code x hx
    obtain ⟨ny,eqy⟩ := code y hy
    rw [eqx,eqy]
    split_ifs <;> omega
  change c ∈ F
  rw [at_one (show c j = a i by simp [c]) eb (h.symm.trans ab)]
  exact hb

lemma impossible {n d : ℕ} (hn : d + 2 < n) (F : Fam n) (ne : F.Nonempty)
    (ok : Anti F d) (rot : ∀ a ∈ F, (finRotate n).trans a ∈ F)
    (swap : ∀ a ∈ F, (Equiv.swap (⟨0, by omega⟩ : Fin n)
      (⟨1, by omega⟩ : Fin n)).trans a ∈ F) : False := by
  classical
  let H : Subgroup (Word n) :=
    { carrier := {g | ∀ a ∈ F, a * g ∈ F}
      one_mem' := by
        intro a ha
        simpa only [mul_one] using ha
      mul_mem' := by
        intro g h hg hh a ha
        rw [← mul_assoc]
        exact hh _ (hg _ ha)
      inv_mem' := by
        intro g hg a ha
        let f : ↥F → ↥F := fun b => ⟨b.val * g, hg _ b.property⟩
        have inj : Function.Injective f := by
          intro b c e
          have he : b.val * g = c.val * g := congrArg Subtype.val e
          exact Subtype.ext (mul_right_cancel he)
        obtain ⟨b, hb⟩ := Finite.surjective_of_injective inj ⟨a, ha⟩
        have he : b.val * g = a := congrArg Subtype.val hb
        rw [← he, mul_inv_cancel_right]
        exact b.property }
  have h2 : 2 ≤ n := by omega
  have hz : finRotate n (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
    cases n with
    | zero => omega
    | succ k => exact finRotate_of_lt (n := k) (k := 0) (by omega)
  have gen := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate_of_le h2)
    (support_finRotate_of_le h2) (⟨0, by omega⟩ : Fin n)
  rw [hz] at gen
  have allH : (⊤ : Subgroup (Word n)) ≤ H := by
    rw [← gen, Subgroup.closure_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨rot, swap⟩
  obtain ⟨a, ha⟩ := ne
  have hr : (@Fin.revPerm n) ∈ H := allH (Subgroup.mem_top _)
  let b : Word n := Fin.revPerm.trans a
  have hb : b ∈ F := hr a ha
  have bd := UBound.dist_of_lcs (ok a ha b hb)
  obtain ⟨U, sub, cardU, same⟩ := UBound.deletion a b univ
  have two : 1 < (univ \ U).card := by
    rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp two
  have e := same x hx y hy
  change a.symm x < a.symm y ↔ (a.symm x).rev < (a.symm y).rev at e
  rw [Fin.rev_lt_rev] at e
  rcases lt_or_gt_of_ne (a.symm.injective.ne hxy) with h | h
  · exact (not_lt_of_ge h.le) (e.mp h)
  · exact (not_lt_of_ge h.le) (e.mpr h)

end USlot

open UBound USlot Finset

theorem ulam_stable_position_gain {n d : ℕ} (hn : d+2 < n)
    (F : Fam n) (ne : F.Nonempty) (ok : Anti F d)
    (i : Fin n) (edge : d < i.val ∨ i.val+d+1 < n)
    (stable : ∀ x : Fin n, ∀ a ∈ F, a i = x → ∀ b ∈ F, b i = x →
      UBound.dist a b (univ \ {x}) < d) :
    ∃ x : Fin n, ∃ G ⊆ F, F.card < n*G.card ∧
      ∀ a ∈ G, ∀ b ∈ G, a ≠ b →
        0 < UBound.dist a b (univ \ {x}) ∧ UBound.dist a b (univ \ {x}) < d := by
  by_contra no
  have bad : USlot.Fail F d := by
    intro x G sub nice
    exact le_of_not_gt fun h => no ⟨x,G,sub,h,nice⟩
  let l : Fin n := ⟨0,by omega⟩
  let z : Fin n := ⟨1,by omega⟩
  let r : Fin n := ⟨n-1,by omega⟩
  have far : d < Nat.dist l.val r.val := by simp [l,r,Nat.dist]; omega
  have far' : d < Nat.dist z.val r.val := by simp [z,r,Nat.dist]; omega
  have rear : USlot.Ready F d r := by
    rcases edge with hi|hi
    · have front := (USlot.transfer (i := i) (j := l) ok bad (by simp [l,Nat.dist]; omega) stable).2
      exact (USlot.transfer ok bad far front).2
    exact (USlot.transfer (i := i) (j := r) ok bad (by simp [r,Nat.dist]; omega) stable).2
  have rot := (USlot.transfer ok bad (show d < Nat.dist r.val l.val by
    rwa [Nat.dist_comm]) rear).1
  have nextReady := (USlot.transfer ok bad (show d < Nat.dist r.val z.val by
    rwa [Nat.dist_comm]) rear).2
  have sw := USlot.movecomp rot (USlot.transfer ok bad far' nextReady).1
  exact USlot.impossible hn F ne ok (USlot.rotation (by omega) rot) (USlot.interchange (by omega) sw)
