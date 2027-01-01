import AFTD.Prelude
import AFTD.Kb.Tcs.UlamGridOrdersLoss
import AFTD.Kb.Tcs.UlamRankGrid
import AFTD.Kb.Tcs.UlamTwoSidedLoss
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamConditionedOrdersLoss
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamMarkedCoupling

/-!
# ulam_ordinary_orders_loss

Topic: combinatorics   Node: 6715bfe6c595

Provenance: helper lemma. IN-3879, OP-4544. Dimension-free priority comparison for ulam_long_rows_anticode, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6 Problem 2.

Let n labels, t required matches and ordered supports A,C of sizes at most t+J with at least t labels in common be given. Each nonempty family F,G has a uniform order on its own support, spread w for prescribed extensions and relative density at least two to the power minus J. Suppose all cross pairs have LCS at least t. Under the displayed grid prices and ordinary pairing assumption ULong.Ordinary, the prescribed orders agree on at least t minus 10k common labels.
-/

set_option maxHeartbeats 1200000
open Finset UBound USlice UPath UBridge
open scoped Classical

namespace ULong

abbrev Draw (n N : ℕ) := Row n N × Row n N

def Ordinary (n N J k K : ℕ) [NeZero N] (ρ : ℝ) : Prop :=
  ∀ X Y : Finset (Row n N), X.Nonempty → Y.Nonempty →
    Real.log ((N:ℝ)^n/X.card) ≤ ((J+1:ℕ):ℝ)+1 →
    Real.log ((N:ℝ)^n/Y.card) ≤ ((J+1:ℕ):ℝ)+1 →
    ∀ u v : Row n N → Word n,
    ∃ (P Q : Draw n N → ℝ) (W : Draw n N → Draw n N → ℝ)
      (S T : Draw n N → Pool n),
      (∀ x, 0 ≤ P x) ∧ (∀ y, 0 ≤ Q y) ∧ (∀ x y, 0 ≤ W x y) ∧
      (∀ x, ∑ z, P (x,z) = uniformOn X x) ∧
      (∀ y, ∑ z, Q (y,z) = uniformOn Y y) ∧
      UGrid.Mix P Q W ρ ∧
      1/16 < UGrid.joint W (fun x y =>
        x.1 ∈ X ∧ y.1 ∈ Y ∧ (S x).card ≤ K ∧ (T y).card ≤ K ∧
        ¬ UJoin.Hit (2*k) (u x.1) (S x) (T y) y.1 ∧
        ¬ UJoin.Hit (2*k) (v y.1) (T y) (S x) x.1 ∧
        ∃ r : Fin k → ZMod N, ∀ i ∉ S x ∪ T y, ∃ j, r j = x.1 i + y.1 i)

section
variable {n N B K : ℕ} [NeZero N] {z : ℝ}

private lemma ordinary_mass {X : Finset (Row n N)} {P : Draw n N → ℝ}
    (xn : X.Nonempty) (row : ∀ x, ∑ u, P (x,u) = uniformOn X x) :
    ∑ x, P x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [row, unit X xn]

private def clipped (K : ℕ) (A : Pool n) (S : Draw n N → Pool n) (x : Draw n N) : Pool n :=
  Clip K A (fun _ => S x) x.1

-- For one fixed pair of labels, make a deterministic choice of the auxiliary
-- draw wherever a collision is possible. The first marginal pays for the event.
private lemma ordinary_collisions (A : Pool n) (X : Finset (Row n N))
    (P : Draw n N → ℝ) (S : Draw n N → Pool n) (b : Row n N → Fin n → Fin B)
    (pn : ∀ x, 0 ≤ P x) (row : ∀ x, ∑ u, P (x,u) = uniformOn X x)
    (cnt : ∀ R : Row n N → Pool n, ∀ i j, i ≠ j →
      UGrid.pr (uniformOn X) (UGrid.Collide (Clip K A R) b i j) ≤ z) :
    ∀ i j, i ≠ j →
      UGrid.pr P (UGrid.Collide (clipped K A S) (fun x => b x.1) i j) ≤ z := by
  intro i j ij
  let E := UGrid.Collide (clipped K A S) (fun x => b x.1) i j
  have sel (x : Row n N) : ∃ u, ∀ v, E (x,v) → E (x,u) := by
    by_cases h : ∃ v, E (x,v)
    · obtain ⟨u,hu⟩ := h
      exact ⟨u, fun _ _ => hu⟩
    · exact ⟨0,fun v hv => (h ⟨v,hv⟩).elim⟩
  choose f hf using sel
  have paid : UGrid.pr (uniformOn X) (fun x => E (x,f x)) ≤ z :=
    cnt (fun x => S (x,f x)) i j ij
  change UGrid.pr P E ≤ z
  refine le_trans ?_ paid
  unfold UGrid.pr
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => ?_
  by_cases h : E (x,f x)
  · rw [if_pos h, ← row x]
    refine sum_le_sum fun u _ => ?_
    split
    · exact le_rfl
    · exact pn _
  · rw [if_neg h]
    exact le_of_eq (sum_eq_zero fun u _ => if_neg (fun hu => h (hf x u hu)))

private lemma ordinary_avoid {α β : Type} [Fintype α] [Fintype β]
    (W : α → β → ℝ) (wn : ∀ x y, 0 ≤ W x y)
    {E F : α → β → Prop} (good : 1/16 < UGrid.joint W E)
    (bad : UGrid.joint W F ≤ 1/16) :
    ∃ x y, E x y ∧ ¬ F x y := by
  by_contra no
  apply (not_le.mpr (bad.trans_lt good))
  unfold UGrid.joint
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  by_cases h : E x y
  · have f : F x y := by
      by_contra nf
      exact no ⟨x,y,h,nf⟩
    rw [if_pos h, if_pos f] <;> exact le_rfl
  · rw [if_neg h]
    split
    · exact wn x y
    · exact le_rfl

end
end ULong

open ULong

theorem ulam_ordinary_orders_loss {n N t J k w K H B L : ℕ} [NeZero N] {p ρ δ z : ℝ}
    (le : n ≤ N) (size : 4*n^2 ≤ N) (kp : 0 < k) (wp : 0 < w)
    (rn : 0 ≤ ρ) (couple : ULong.Ordinary n N J k K ρ)
    (pp : 0 < p)
    (rate : 2*(((2*(t+J+1)+k).choose k : ℕ):ℝ) ≤ p*(w:ℝ)^k)
    (bill : ((J.choose k:ℕ):ℝ)*p ≤ 1)
    (dp : 0 < δ) (np : 0 ≤ z) (bp' : 0 < B)
    (sz : 4*B ≤ k) (lp : 0 < L) (room : t+J < L*B) (price : 4*(B:ℝ)*L^2 ≤ z*(w:ℝ)^2)
    (hs : (K:ℝ) ≤ δ*H) (lr : 32*((δ+2*ρ)*K) ≤ k)
    (ld : 128*B*((z+2*ρ)*((H:ℝ)^2*z)) ≤ (k:ℝ)^2)
    (A C : Pool n) (F G : Fam n) (a c : Word n) (ha : a ∈ F) (hc : c ∈ G)
    (ac : A.card ≤ t+J) (bc : C.card ≤ t+J) (meet : t ≤ (A ∩ C).card)
    (fa : Uniform F A) (gb : Uniform G C) (sf : Spread F A w) (sg : Spread G C w)
    (mf : n.descFactorial (n-A.card) ≤ 2^J * F.card)
    (mg : n.descFactorial (n-C.card) ≤ 2^J * G.card)
    (cross : ∀ x ∈ F, ∀ y ∈ G, t ≤ ulam_lcs n x y) :
    ∃ M ⊆ A ∩ C, t ≤ M.card + 10*k ∧ Same a c M := by
  have h := card_sdiff_add_card_inter A C
  have h' := card_sdiff_add_card_inter C A
  rw [inter_comm C A] at h'
  obtain ⟨U,uf,usize,uout,_⟩ := ULoad.trim A C c F (by omega)
    (by omega) wp pp rate bill fa sf
  obtain ⟨V,vg,vsize,vout,_⟩ := ULoad.trim C A a G (by omega)
    (by omega) wp pp rate bill gb sg
  have ar := ac.trans_lt room
  have cr := bc.trans_lt room
  obtain ⟨X,u,xn,xm,xx,xs⟩ := UBridge.rows (K:=K) A F U a ha fa sf wp lp ar price np
    uf usize mf le size
  obtain ⟨Y,v,yn,ym,yy,ys⟩ := UBridge.rows (K:=K) C G V c hc gb sg wp lp cr price np
    vg vsize mg le size
  obtain ⟨P,Q,W,S,T,pn,qn,wn,row,col,mix,good⟩ := couple X Y xn yn xm ym u v
  let bA := fun x => bin A L B ar lp (u x)
  let bC := fun y => bin C L B cr lp (v y)
  have dbl := ulam_rank_grid P Q W pn qn wn (ordinary_mass xn row) (ordinary_mass yn col)
    rn mix (clipped K A S) (clipped K C T)
    (fun x => clip_le A (fun _ => S x) x.1) (fun y => clip_le C (fun _ => T y) y.1)
    (fun x => bA x.1) (fun y => bC y.1)
    (ordinary_collisions A X P S bA pn row xs) (ordinary_collisions C Y Q T bC qn col ys)
    bp' kp sz dp np hs lr ld
  obtain ⟨x,y,⟨hx,hy,ls,rt,noL,noR,r,sums⟩,nd⟩ := ordinary_avoid W wn good dbl
  obtain ⟨xu,fwd⟩ := xx x.1 hx
  obtain ⟨yv,bwd⟩ := yy y.1 hy
  refine UBridge.count A C a c (u x.1) (v y.1) (fa a ha _ (uf xu)) (gb c hc _ (vg yv))
    (uout _ xu) (vout _ yv) (cross _ (uf xu) _ (vg yv)) ?_
  intro R same
  exact UBridge.match_limit (S := fun _ => S x) (T := fun _ => T y)
    A C R r fwd bwd sums same noL noR ls rt lp ar cr nd
