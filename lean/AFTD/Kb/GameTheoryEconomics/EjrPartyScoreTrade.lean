import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPartyReachable
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_party_score_trade

Topic: social_choice   Node: e51138abfcde

Provenance: helper lemma. IN-3681, OP-22, arXiv:2007.01795 §7.1 Q2. AFTD ejr_reachable_pav_stuck excludes the harmonic score after requiring prior EJR prefixes. Compare arXiv:1407.8269 Theorem 10 for unconstrained harmonic maximization and arXiv:2302.01989 Proposition 8 for adjacent EJR committees. Here any common real-valued score is tested only over reachable prefixes.

Fix f from natural numbers to real numbers and natural i,j,h with h positive. If (h+1)(i+1) times the increment from i to i+1 is strictly smaller than ((h+1)j+h) times the increment from j to j+1, there is a finite profile of equal or disjoint ballots with at least one voter, a size k below the candidate count and a reachable size-k committee W scoring strictly above every size-k EJR committee that extends to an EJR committee of size k+1. Score means the sum over voters of f applied to their approval counts in the committee.
-/

namespace EJRReach
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ}

lemma allocation (a : I → ℕ) (ha : ∑ i, a i = n) : ∃ u : Fin n → I, size u = a := by
  classical
  let e : (Σ i, Fin (a i)) ≃ Fin n :=
    Fintype.equivOfCardEq (by simpa using ha)
  let u := fun x => (e.symm x).1
  refine ⟨u,?_⟩
  funext i
  have eq : group u univ i = univ.image (fun j : Fin (a i) => e ⟨i,j⟩) := by
    ext x
    obtain ⟨⟨r,j⟩,rfl⟩ := e.surjective x
    simp only [group,mem_filter,mem_univ,true_and,u,Equiv.symm_apply_apply,mem_image]
    constructor
    · rintro rfl
      exact ⟨j,rfl⟩
    rintro ⟨t,e0⟩
    exact (congrArg Sigma.fst (e.injective e0)).symm
  have inj : Function.Injective (fun j : Fin (a i) => e ⟨i,j⟩) := by
    intro j l b
    simpa using e.injective b
  rw [size,num,eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

noncomputable def value (f : ℕ → ℝ) (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) :=
  ∑ i, f (A i ∩ W).card

lemma value_eq (f : ℕ → ℝ) (u : Fin n → I) (v : Fin m → I) (W : Finset (Fin m)) :
    value f (votes u v) W = ∑ i, (size u i:ℝ) * f (num v W i) := by
  unfold value
  rw [← sum_fiberwise_of_maps_to (g:=u) (s:=univ) (t:=univ) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun i _ => ?_
  calc
    _ = ∑ _p ∈ group u univ i, f (num v W i) := by
      exact sum_congr rfl fun p hp => by rw [hits,(mem_filter.mp hp).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

omit [Fintype I] in
lemma max_num (v : Fin m → I) (W : Finset (Fin m)) (i : I) : num v W i ≤ size v i :=
  card_le_card (filter_subset_filter _ (subset_univ W))

lemma compare (f : ℕ → ℝ) (u : Fin n → I) (v : Fin m → I)
    (X W : Finset (Fin m)) (eq : X.card = W.card) (p : ℝ)
    (weak : ∀ r, (size u r:ℝ) * f (num v X r) - (num v X r:ℝ) * p ≤
                 (size u r:ℝ) * f (num v W r) - (num v W r:ℝ) * p)
    (strong : ∃ r, (size u r:ℝ) * f (num v X r) - (num v X r:ℝ) * p <
                   (size u r:ℝ) * f (num v W r) - (num v W r:ℝ) * p) :
    value f (votes u v) X < value f (votes u v) W := by
  obtain ⟨r,lt⟩ := strong
  have a := sum_lt_sum (s:=univ) (fun i _ => weak i) ⟨r,mem_univ _,lt⟩
  simp only [sum_sub_distrib,← sum_mul,← Nat.cast_sum,total,eq] at a
  rw [value_eq,value_eq]
  exact (sub_lt_sub_iff_right _).mp a

def extendsAt (A : Fin n → Finset (Fin m)) (k : ℕ) (X : Finset (Fin m)) : Prop :=
  is_ejr_committee A k X ∧ ∃ Y, is_ejr_committee A (k+1) Y ∧ X ⊆ Y

def lists (A : Fin n → Finset (Fin m)) : Prop :=
  ∀ p q, A p = A q ∨ Disjoint (A p) (A q)

omit [Fintype I] in
lemma separate (u : Fin n → I) (v : Fin m → I) : lists (votes u v) := by
  intro p q
  by_cases e : u p = u q
  · left; rw [votes,votes,e]
  right
  exact disjoint_left.mpr fun _ a b =>
    e ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)

lemma loss (p : ℝ) (f : ℕ → ℝ) (a r : ℕ)
    (low : p < (a:ℝ)*(f (r+1)-f r)) :
    (a:ℝ)*f r - r*p < (a:ℝ)*f (r+1) - ((r+1:ℕ):ℝ)*p := by
  push_cast
  linarith
end EJRReach

open EJRReach Finset
set_option maxHeartbeats 1200000 in

theorem ejr_party_score_trade (f : ℕ → ℝ) (i j h : ℕ) (ph : 1 ≤ h)
    (lt : (((h+1)*(i+1):ℕ):ℝ) * (f (i+1) - f i) <
      (((h+1)*j+h:ℕ):ℝ) * (f (j+1) - f j)) :
    ∃ (n m k : ℕ) (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)),
      0 < n ∧ k < m ∧ lists A ∧ reached A k W ∧
      (∀ X, extendsAt A k X → value f A X < value f A W) := by
  classical
  let g := h+1
  let k := 2*i+g*(j+1)
  let n := g*(k+1)
  let m := k+2
  let a := g*(i+1)
  let b := g*j+h
  let I := Fin 2 ⊕ Fin g
  let w : I → ℕ := Sum.elim (fun _ => a) (fun _ => b)
  let c : I → ℕ := Sum.elim (fun _ => i+1) (fun _ => j+1)
  let x : I → ℕ := Sum.elim (fun _ => i) (fun _ => j+1)
  have wn : ∑ r, w r = n := by
    simp [I,w,Fintype.sum_sum_type,a,b,g,n,k]
    ring
  have cm : ∑ r, c r = m := by
    simp [I,c,Fintype.sum_sum_type,m,k]
    ring
  have xk : ∑ r, x r = k := by
    simp [I,x,Fintype.sum_sum_type,k]
  have hn : 0 < n := by unfold n g; positivity
  obtain ⟨u,wu⟩ := allocation w wn
  obtain ⟨v,cv⟩ := allocation c cm
  have le (r) : x r ≤ num v univ r := by
    change x r ≤ size v r
    rw [cv]
    cases r <;> simp [x,c]
  obtain ⟨W,_,xw,cw⟩ := pick v univ x le
  rw [xk] at cw
  have ik : i ≤ k := by unfold k; omega
  have jk : g*j ≤ k := by unfold k; rw [mul_add]; omega
  have il : i ≤ a*k/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    unfold n a
    nlinarith only [Nat.mul_le_mul_left g ik]
  have ih : a*k/n ≤ i := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul hn).mpr
    unfold a n
    nlinarith only [show 0 < g*(i+1) by unfold g; positivity]
  have jl : j ≤ b*k/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    unfold n b
    nlinarith only [jk,Nat.mul_le_mul_right k ph]
  have ia : i+1 ≤ a*(k+1)/n := by
    apply (Nat.le_div_iff_mul_le hn).mpr
    unfold a n
    exact le_of_eq (by ring)
  have ej : is_ejr_committee (votes u v) k W := by
    rw [criterion u v hn,xw,wu,cv]
    refine ⟨cw,?_⟩
    rintro (r | r)
    · exact (min_le_right (i+1) _).trans ih
    exact min_le_left _ _
  refine ⟨n,m,k,votes u v,W,hn,by unfold m; omega,separate u v,ejr_party_reachable u v hn W ej,?_⟩
  rintro X ⟨ex,Y,ey,xy⟩
  have q := ((criterion u v hn _ _).mp ex).2
  have r := ((criterion u v hn _ _).mp ey).2
  have z := max_num v X
  rw [wu,cv] at q r
  rw [cv] at z
  have lys (d : Fin 2) : i+1 ≤ num v Y (Sum.inl d) := (le_min le_rfl ia).trans (r (Sum.inl d))
  have sx (d : Fin 2) : i ≤ num v X (Sum.inl d) ∧ num v X (Sum.inl d) ≤ i+1 :=
    ⟨(le_min (Nat.le_succ i) il).trans (q (Sum.inl d)),z _⟩
  have sy (d : Fin g) : j ≤ num v X (Sum.inr d) ∧ num v X (Sum.inr d) ≤ j+1 :=
    ⟨(le_min (Nat.le_succ j) jl).trans (q (Sum.inr d)),z _⟩
  have missing : ∃ d : Fin g, num v X (Sum.inr d) = j := by
    by_contra! full
    have sub (s : I) : c s ≤ num v Y s := by
      cases s with
      | inl t => exact lys t
      | inr t =>
        have ge : j+1 ≤ num v X (Sum.inr t) := by have := sy t; have := full t; omega
        exact ge.trans (card_le_card (filter_subset_filter _ xy))
    have l := sum_le_sum (s:=univ) fun s _ => sub s
    rw [total,ey.1,cm] at l
    unfold m at l
    omega
  let p := (a:ℝ)*(f (i+1)-f i)
  have drop := EJRReach.loss p f b j lt
  apply EJRReach.compare f u v X W (ex.1.trans cw.symm) p
  · rw [xw,wu]
    rintro (t|t)
    · change (a:ℝ)*_ - _ ≤ (a:ℝ)*f i - (i:ℝ)*p
      rcases (show num v X (Sum.inl t) = i ∨ num v X (Sum.inl t) = i+1 by have := sx t; omega) with e|e
      · rw [e]
      rw [e]
      unfold p
      push_cast
      exact le_of_eq (by ring)
    change (b:ℝ)*_ - _ ≤ (b:ℝ)*f (j+1) - ((j+1:ℕ):ℝ)*p
    rcases (show num v X (Sum.inr t) = j ∨ num v X (Sum.inr t) = j+1 by have := sy t; omega) with e|e
    · rw [e]; exact drop.le
    rw [e]
  obtain ⟨d,hd⟩ := missing
  refine ⟨Sum.inr d,?_⟩
  rw [wu,xw,hd]
  exact drop
