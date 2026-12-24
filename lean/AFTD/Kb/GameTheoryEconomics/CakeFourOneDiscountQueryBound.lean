import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInteriorQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsFavoriteGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInitialGapQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsQueryBound
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.RwCakeEnvyFreeIntervals
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.Tcs.V
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_four_one_discount_query_bound

Topic: fair_division   Node: 33a28fa2a020

Provenance: original. Related work: OP-4191, session 8, IN-2708. The public goal is at https://www.cs.toronto.edu/~nisarg/publication.html. Compare the four-agent core at https://www.cs.cmu.edu/~cpsomas/envy_free.pdf and the bounded protocol at https://arxiv.org/abs/1604.03655. Uses the priority solution of cake_two_rivals_favorite_gap_query_bound, the interval counting of cake_two_rivals_query_bound and the table step of cake_two_rivals_interior_query_bound. See cake_dual_marks and experiments 77247, 77248, 77250 and 77257.

For every reference index a in Fin 4 there exists a deterministic four-agent cake protocol p using at most 33 queries on every path. It gives a complete envy-free allocation with at most two intervals per agent on every legal run for every cake profile μ of four atomless probability measures on the unit interval satisfying the following assumptions. The measures of agents j.succ.succ for every j in Fin 2 are equal to μ a. For every sequence t of real numbers indexed by naturals with t(0)=0, t(4)=1 and t(l) ≤ t(l+1) for all l<4, write V(i,j) for the real measure under μ i of the closed interval from t(j.val) to t(j.val+1), the addition being natural-number addition. If V(a,j) is the same for all j in Fin 4, require the following for each H in Fin 4 with V(0,j)<V(0,H) and V(1,j)<V(1,H) for all j different from H. There is a Q in Fin 4 different from H such that V(0,H)+4V(0,Q) ≤ 5V(0,U) for some U different from H and V(1,H)+4V(1,Q) ≤ 5V(1,R) for some R different from H. Indices U and R may coincide or differ.
-/

namespace CakeTogether
open TwoIntervals CakeRivals CakeSwitch
open Finset hiding val box
noncomputable section
open scoped Classical
set_option maxHeartbeats 2700000
set_option maxRecDepth 3500
local notation "I" => Fin 4
local notation "V" => TwoIntervals.val
variable {a b c H U R Q f i j z : I} {P : TwoIntervals.Profile 4 → Prop}
  {μ : TwoIntervals.Profile 4} {p q : Row 4} {t : ℕ → ℝ} {x w L D : ℝ}

def Ways (f i j z : I) : Prop :=
  (f,i,j,z)=(0,1,2,3) ∨ (f,i,j,z)=(0,2,1,3) ∨
  (f,i,j,z)=(1,0,2,3) ∨ (f,i,j,z)=(1,2,0,3) ∨
  (f,i,j,z)=(2,0,1,3) ∨ (f,i,j,z)=(2,1,0,3) ∨
  (f,i,j,z)=(3,0,2,1) ∨ (f,i,j,z)=(3,2,0,1)

lemma friends (f : I) : ∃ i j z, Ways f i j z ∧ Ways f j i z := by
  fin_cases f
  · exact ⟨1,2,3,by simp [Ways]⟩
  · exact ⟨0,2,3,by simp [Ways]⟩
  · exact ⟨0,1,3,by simp [Ways]⟩
  exact ⟨0,2,1,by simp [Ways]⟩

def keep (t : ℕ → ℝ) (f : I) (w : ℝ) : Part :=
  if f=1 then (t f,w) else (w,t (f.val+1))

lemma rearrange (line : Line (x,D) 4 t) (order : Ways f i j z)
    (lw : t f ≤ w) (wr : w ≤ t (f.val+1)) :
    ∃ s, x ≤ s ∧ s ≤ D ∧ ∃ q : Row 4, Legal (s,D) q ∧
      q 0 = keep t f w ∧ q 2 = cell t j ∧ q 3 = cell t z ∧
      ∀ μ : TwoIntervals.Profile 4, is_cake_profile μ → ∀ k,
        V μ k (x,s)+V μ k (q 1)+V μ k (q 0) = V μ k (cell t i)+V μ k (cell t f) := by
  obtain ⟨ex,ed,inc⟩ := line
  change t 0=x at ex
  change t 4=D at ed
  subst x D
  have l0 := inc 0 (by decide)
  have l1 := inc 1 (by decide)
  have l2 := inc 2 (by decide)
  have l3 := inc 3 (by decide)
  simp only [Ways,Prod.mk.injEq] at order
  rcases order with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h

  · change t 0 ≤ w at lw
    change w ≤ t 1 at wr
    refine ⟨w,by linarith,by linarith,![(w,t 1),(t 1,t 2),(t 2,t 3),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 0).join (tile 1)).join (tile 2)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    have zero : V μ k (t 0,t 0) = 0 := CakeOrbit.zero h k (t 0,t 0)
    change V μ k (t 0,w) + V μ k (t 1,t 2) + V μ k (w,t 1) = V μ k (t 1,t 2) + V μ k (t 0,t 1)
    linarith only [(splitval h k lw wr),zero]
  · change t 0 ≤ w at lw
    change w ≤ t 1 at wr
    refine ⟨w,by linarith,by linarith,![(w,t 1),(t 2,t 3),(t 1,t 2),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 0).join (tile 2)).join (tile 1)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    have zero : V μ k (t 0,t 0) = 0 := CakeOrbit.zero h k (t 0,t 0)
    change V μ k (t 0,w) + V μ k (t 2,t 3) + V μ k (w,t 1) = V μ k (t 2,t 3) + V μ k (t 0,t 1)
    linarith only [(splitval h k lw wr),zero]
  · change t 1 ≤ w at lw
    change w ≤ t 2 at wr
    refine ⟨t 1,by linarith,by linarith,![(t 1,w),(w,t 2),(t 2,t 3),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 0).join (tile 1)).join (tile 2)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    change V μ k (t 0,t 1) + V μ k (w,t 2) + V μ k (t 1,w) = V μ k (t 0,t 1) + V μ k (t 1,t 2)
    linarith only [(splitval h k lw wr)]
  · change t 1 ≤ w at lw
    change w ≤ t 2 at wr
    refine ⟨t 0,by linarith,by linarith,![(t 1,w),(w,t 3),(t 0,t 1),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 2).join (tile 0)).join (tile 1)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    have zero : V μ k (t 0,t 0) = 0 := CakeOrbit.zero h k (t 0,t 0)
    change V μ k (t 0,t 0) + V μ k (w,t 3) + V μ k (t 1,w) = V μ k (t 2,t 3) + V μ k (t 1,t 2)
    linarith only [(splitval h k lw wr),zero,splitval h k wr l2]
  · change t 2 ≤ w at lw
    change w ≤ t 3 at wr
    refine ⟨t 1,by linarith,by linarith,![(w,t 3),(t 2,w),(t 1,t 2),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 2).join (tile 1)).join (tile 0)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    change V μ k (t 0,t 1) + V μ k (t 2,w) + V μ k (w,t 3) = V μ k (t 0,t 1) + V μ k (t 2,t 3)
    linarith only [(splitval h k lw wr)]
  · change t 2 ≤ w at lw
    change w ≤ t 3 at wr
    refine ⟨t 0,by linarith,by linarith,![(w,t 3),(t 1,w),(t 0,t 1),(t 3,t 4)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 2).join (tile 1)).join (tile 0)).join (tile 3)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    have zero : V μ k (t 0,t 0) = 0 := CakeOrbit.zero h k (t 0,t 0)
    change V μ k (t 0,t 0) + V μ k (t 1,w) + V μ k (w,t 3) = V μ k (t 1,t 2) + V μ k (t 2,t 3)
    linarith only [(splitval h k lw wr),zero,splitval h k l1 lw]
  · change t 3 ≤ w at lw
    change w ≤ t 4 at wr
    refine ⟨t 1,by linarith,by linarith,![(w,t 4),(t 3,w),(t 2,t 3),(t 1,t 2)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 3).join (tile 2)).join (tile 1)).join (tile 0)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    change V μ k (t 0,t 1) + V μ k (t 3,w) + V μ k (w,t 4) = V μ k (t 0,t 1) + V μ k (t 3,t 4)
    linarith only [(splitval h k lw wr)]
  · change t 3 ≤ w at lw
    change w ≤ t 4 at wr
    refine ⟨t 0,by linarith,by linarith,![(w,t 4),(t 2,w),(t 0,t 1),(t 1,t 2)],⟨?_,?_⟩,by norm_num [keep,show (2:I)≠1 by decide,show (3:I)≠1 by decide],rfl,rfl,?_⟩
    · intro n g tile
      rw [Fin.sum_univ_four]
      have h := (((tile 2).join (tile 3)).join (tile 1)).join (tile 0)
      convert h using 1 <;> ac_rfl
    · intro y; fin_cases y <;> norm_num <;> (repeat' first | apply And.intro | linarith)
    intro μ h k
    have zero : V μ k (t 0,t 0) = 0 := CakeOrbit.zero h k (t 0,t 0)
    change V μ k (t 0,t 0) + V μ k (t 2,w) + V μ k (w,t 4) = V μ k (t 2,t 3) + V μ k (t 3,t 4)
    linarith only [(splitval h k lw wr),zero,splitval h k l2 lw]

lemma lineup (uh : U≠H) (qh : Q≠H) (qu : Q≠U) :
    ∃ π : Equiv.Perm I, π 0=U ∧ π 1=H ∧ π 3=Q := by
  obtain ⟨τ,u,h⟩ := pairPerm (show (0:I)≠1 by decide) uh
  let y := τ.symm Q
  have ty : τ y = Q := τ.apply_symm_apply Q
  have n : (0:I) ≠ y := fun e => qu (ty.symm.trans ((congrArg τ e.symm).trans u))
  have m : (1:I) ≠ y := fun e => qh (ty.symm.trans ((congrArg τ e.symm).trans h))
  refine ⟨(Equiv.swap 3 y).trans τ,?_,?_,?_⟩
  · simp only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (0:I)≠3) n,u]
  · simp only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (1:I)≠3) m,h]
  simp [ty]

structure Backed (μ : TwoIntervals.Profile 4) (a b c : I)
    (p : Row 4) (H U R Q : I) (x : ℝ) : Prop where
  same : ∀ i, ordinary b c i → μ i=μ a
  equal : ∀ i j, V μ a (p i) = V μ a (p j)
  bp : V μ b (p U) ≤ cost μ b p H x
  cp : V μ c (p R) ≤ cost μ c p H x
  bm : ∀ j, j≠H → V μ b (p j) ≤ V μ b (p U)
  cm : ∀ j, j≠H → V μ c (p j) ≤ V μ c (p R)
  bd : V μ b (p H)+4*V μ b (p Q) ≤ 5*V μ b (p U)
  cd : V μ c (p H)+4*V μ c (p Q) ≤ 5*V μ c (p R)

lemma Backed.rev (e : Backed μ a b c p H U R Q x) : Backed μ a c b p H R U Q x :=
  ⟨fun i h => e.same i ⟨h.2,h.1⟩,e.equal,e.cp,e.bp,e.cm,e.bm,e.cd,e.bd⟩

def promise (μ : TwoIntervals.Profile 4) (p : Row 4) (H S : I) (x : ℝ) (t : ℕ → ℝ)
    (f y k : I) (w : ℝ) :=
  V μ k (p S)+2*V μ k (keep t f w) ≤ cost μ k p H x+V μ k (cell t f)+V μ k (cell t y)

lemma cheap (h : is_cake_profile μ) (l : (p H).1 ≤ x) (r : x ≤ (p H).2)
    (e : Line (tail p H x) 4 t) (k S : I) (pos : V μ k (p S) ≤ cost μ k p H x)
    (disc : V μ k (p H)+4*V μ k (p Q) ≤ 5*V μ k (p S))
    (high : V μ k (cell t z) ≤ V μ k (cell t f)) (ne : z≠f) :
    2*(V μ k (p Q)+V μ k (cell t z)) ≤ 2*V μ k (p S)+V μ k (cell t f) := by
  have full : cost μ k p H x + V μ k (tail p H x) = V μ k (p H) := by
    simpa only [cost,main,tail,Prod.mk.eta] using splitval h k l r
  have joint : V μ k (cell t z)+V μ k (cell t f) ≤ V μ k (tail p H x) := by
    have mid (i j : I) (ij : i.val<j.val) :
        V μ k (cell t i)+V μ k (cell t j) ≤ V μ k (tail p H x) := by
      have a := e.bounds (show i.val+1 ≤ j.val from ij) j.isLt.le
      have b := e.2.2 i i.isLt
      have c := e.2.2 j j.isLt
      have d := inside h k (u:=tail p H x) (p:=(t i,t (j.val+1)))
        (e.legal.2 i).1 (e.legal.2 j).2.2
      unfold cell
      linarith only [d,splitval h k b (a.trans c),splitval h k a c,nn μ k (t (i.val+1),t j)]
    rcases lt_or_gt_of_ne ne with i|i
    · exact mid _ _ i
    rw [add_comm]; exact mid _ _ i
  linarith only [joint,disc,high,pos,full]

lemma endgame (a : I) (bc : b≠c) (base : Legal (0,1) p)
    (uh : U≠H) (_rh : R≠H) (qh : Q≠H) (qu : Q≠U)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2) (e : Line (tail p H x) 4 t)
    (order : Ways f i j z) (lw : t f ≤ w) (wr : w ≤ t (f.val+1))
    (data : ∀ μ, is_cake_profile μ → P μ →
      Backed μ a b c p H U R Q x ∧
      (∀ k m : I, V μ a (cell t k) = V μ a (cell t m)) ∧
      (∀ y : I, V μ b (cell t y) ≤ V μ b (cell t f)) ∧
      (∀ y : I, V μ c (cell t y) ≤ V μ c (cell t f)) ∧
      cost μ b p H x + V μ b (cell t f) + max (V μ b (cell t i)) (V μ b (cell t j)) =
        V μ b (p U) + 2 * V μ b (keep t f w) ∧
      V μ c (cell t j) ≤ V μ c (cell t i) ∧ promise μ p H R x t f i c w) : Win P 0 := by
  have zf : z≠f := by
    simp only [Ways,Prod.mk.injEq] at order
    rcases order with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := h <;> decide
  obtain ⟨s,xs,sr,q,leg,h0,h2,h3,add⟩ := rearrange e order lw wr
  obtain ⟨π,u,H',Q'⟩ := lineup uh qh qu
  have out : π 2≠H := by rw [←H']; exact π.injective.ne (by decide)
  obtain ⟨σ,b0,c1⟩ := pairPerm bc (show (0:I) ≠ 1 by decide)
  let d := shorten (p ∘ π) 1 s
  have cover : ∀ o, Tiles 0 1 (CakeRivals.box d o + CakeRivals.box q o) := by
    apply CakeRivals.pack (base.perm π)
    · simpa [H'] using l.trans xs
    · simpa [H'] using sr
    simpa [tail,H'] using leg
  apply closeTwo _ _ cover σ
  intro μ h g k y
  obtain ⟨m,tie,B,C,price,comp,pay⟩ := data μ h g
  have s0 (k) : score μ d q k 0 = V μ k (p U)+V μ k (keep t f w) := by
    simp [score,d,shorten,u,h0]
  have s1 (k) : score μ d q k 1 =
      cost μ k p H x + V μ k (cell t f) + V μ k (cell t i) - V μ k (keep t f w) := by
    have total := add μ h k
    rw [h0] at total
    simp only [score,d,shorten,Function.update_self,Function.comp_apply,H',cost,main]
    linarith only [splitval h k l xs,total]
  have s2 (k) : score μ d q k 2 = V μ k (p (π 2))+V μ k (cell t j) := by
    simp [score,d,shorten,h2]
  have s3 (k) : score μ d q k 3 = V μ k (p Q)+V μ k (cell t z) := by
    simp [score,d,shorten,h3,Q']
  by_cases kb : k=b
  · subst k
    rw [b0]
    have hi := cheap (Q:=Q) h l r e b U m.bp m.bd (B z) zf
    have i1 := le_max_left (V μ b (cell t i)) (V μ b (cell t j))
    have j1 := le_max_right (V μ b (cell t i)) (V μ b (cell t j))
    rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;> first
    | exact le_rfl
    | rw [s1,s0]; linarith only [price,i1]
    | rw [s2,s0]; linarith only [m.bm _ out,m.bp,B j,price,j1]
    | rw [s3,s0]; linarith only [price,m.bp,hi,i1,nn μ b (cell t i)]
  by_cases kc : k=c
  · subst k
    rw [c1]
    unfold promise at pay
    have hi := cheap (Q:=Q) h l r e c R m.cp m.cd (C z) zf
    rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;> first
    | exact le_rfl
    | rw [s0,s1]; linarith only [pay,m.cm _ uh]
    | rw [s2,s1]; linarith only [pay,m.cm _ out,m.cp,C j,comp]
    | rw [s3,s1]; linarith only [pay,m.cp,hi,nn μ c (cell t i)]
  have va (q) : V μ k q = V μ a q := by unfold TwoIntervals.val; rw [m.same _ ⟨kb,kc⟩]
  have limit : V μ k (keep t f w) ≤ V μ k (cell t f) := by
    unfold keep cell
    split
    · exact inside h _ le_rfl wr
    exact inside h _ lw le_rfl
  have key : score μ d q k (σ k) = V μ k (p H)+V μ k (cell t f) := by
    have sk : σ k = 2 ∨ σ k = 3 := by
      have h' : σ k ≠ 0 := by rw [←b0]; exact σ.injective.ne kb
      have h'' : σ k ≠ 1 := by rw [←c1]; exact σ.injective.ne kc
      omega
    rcases sk with sk|sk
    · rw [sk,s2,va,va,va,va,m.equal _ H,tie j f]
    rw [sk,s3,va,va,va,va,m.equal _ H,tie z f]
  rw [key]
  have whole : V μ k (main p H x)+V μ k (tail p H x) = V μ k (p H) := by
    simpa only [main,tail,Prod.mk.eta] using splitval h k l r
  have part := e.legal.le h k f
  rcases (show y=0 ∨ y=1 ∨ y=2 ∨ y=3 by omega) with rfl|rfl|rfl|rfl <;> first
  | rw [s0]; apply add_le_add _ limit; rw [va,va,m.equal U H]
  | rw [s1]; unfold cost; linarith only [part,whole,nn μ k (keep t f w),e.legal.le h k i]
  | rw [s2,va,va,va,va,m.equal _ H,tie j f]
  | rw [s3,va,va,va,va,m.equal _ H,tie z f]

lemma question (b f : I) {d : ℕ} (e : Line (x,D) 4 t) (d1 : D ≤ 1) (T : ℝ)
    (fits : ∀ μ, is_cake_profile μ → P μ → 0 ≤ T ∧ T ≤ V μ b (cell t f))
    (step : ∀ w, t f ≤ w → w ≤ t (f.val+1) →
      Win (fun μ => P μ ∧ V μ b (keep t f w) = T) d) :
    Win P (d+1+1) := by
  apply ask b (cell t f)
  intro F
  apply mark b (e.2.2 f f.isLt) ((e.legal.2 f).2.2.trans d1) (if f=1 then T else F-T)
  · rintro μ h ⟨g,y⟩
    obtain ⟨l,r⟩ := fits μ h g
    rw [←y]; unfold cell at *
    split
    · exact ⟨l,r⟩
    exact ⟨sub_nonneg.mpr r,sub_le_self _ l⟩
  intro v l r
  apply relax (step v l r)
  rintro μ h ⟨⟨g,y⟩,z⟩
  refine ⟨g,?_⟩
  unfold keep
  by_cases f1 : f=1
  · rw [if_pos f1]
    rwa [if_pos f1] at z
  rw [if_neg f1]
  rw [if_neg f1,←y] at z
  unfold cell at z
  linarith only [z,splitval h b l r]

lemma pick (e : Line (tail p H x) 4 t) (base : Legal (0,1) p)
    (a : I) (bc : b≠c) (uh : U≠H) (rh : R≠H) (qh : Q≠H) (qu : Q≠U)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2)
    (ord : Ways f i j z) (rev : Ways f j i z)
    (y : ℝ) (ly : t f ≤ w) (yr : w ≤ t (f.val+1))
    (data : ∀ μ, is_cake_profile μ → P μ →
      Backed μ a b c p H U R Q x ∧
      (∀ k m : I, V μ a (cell t k) = V μ a (cell t m)) ∧
      (∀ k : I, V μ b (cell t k) ≤ V μ b (cell t f)) ∧
      (∀ k : I, V μ c (cell t k) ≤ V μ c (cell t f)) ∧
      cost μ b p H x + V μ b (cell t f) + max (V μ b (cell t i)) (V μ b (cell t j)) =
        V μ b (p U) + 2 * V μ b (keep t f w) ∧
      max (V μ c (cell t i)) (V μ c (cell t j)) = y ∧
      V μ c (p R) + 2 * V μ c (keep t f w) ≤ cost μ c p H x + V μ c (cell t f) + y) :
    Win P (0+1) := by
  apply ask c (cell t i)
  intro g
  by_cases h : g=y
  · apply endgame a bc base uh rh qh qu l r e ord ly yr
    rintro μ hp ⟨v,wc⟩
    obtain ⟨M,E,B,C,T,F,K⟩ := data μ hp v
    rw [←h,←wc] at F K
    exact ⟨M,E,B,C,T,(le_max_right _ _).trans_eq F,K⟩
  apply endgame a bc base uh rh qh qu l r e rev ly yr
  rintro μ hp ⟨v,wc⟩
  obtain ⟨M,E,B,C,T,F,K⟩ := data μ hp v
  have eq : V μ c (cell t j)=y := by
    rw [wc] at F
    exact (max_choice _ _).resolve_left (fun e => h (e.symm.trans F)) |>.symm.trans F
  rw [←eq] at F K
  rw [max_comm] at T
  exact ⟨M,E,B,C,T,(le_max_left _ _).trans_eq F,K⟩

def avg (μ : TwoIntervals.Profile 4) (p : Row 4) (H S : I) (x : ℝ) (t : ℕ → ℝ)
    (f i j k : I) (T Y : ℝ) :=
  max (V μ k (cell t i)) (V μ k (cell t j)) = Y ∧
  cost μ k p H x + V μ k (cell t f) + Y = V μ k (p S) + 2*T ∧
  0 ≤ T ∧ T ≤ V μ k (cell t f)

lemma duel (a : I) (bc : b≠c) (base : Legal (0,1) p)
    (uh : U≠H) (rh : R≠H) (qh : Q≠H) (qu : Q≠U) (qr : Q≠R)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2) (e : Line (tail p H x) 4 t)
    (ord : Ways f i j z) (rev : Ways f j i z)
    (S T Y Z : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ →
      Backed μ a b c p H U R Q x ∧
      (∀ k m : I, V μ a (cell t k) = V μ a (cell t m)) ∧
      (∀ k : I, V μ b (cell t k) ≤ V μ b (cell t f)) ∧
      (∀ k : I, V μ c (cell t k) ≤ V μ c (cell t f)) ∧
      avg μ p H U x t f i j b S Y ∧ avg μ p H R x t f i j c T Z) :
    Win P (0+1+1+1+1+1) := by
  apply question b f e (base.2 H).2.2 S
  · intro μ h g; exact (data μ h g).2.2.2.2.1.2.2
  intro u lu ur
  apply question c f e (base.2 H).2.2 T
  · intro μ h g; exact (data μ h g.1).2.2.2.2.2.2.2
  intro v lv vr
  rcases show (∀ μ : TwoIntervals.Profile 4, is_cake_profile μ →
         V μ c (keep t f u) ≤ V μ c (keep t f v)) ∨
         (∀ μ : TwoIntervals.Profile 4, is_cake_profile μ →
         V μ b (keep t f v) ≤ V μ b (keep t f u)) from by
      unfold keep
      by_cases eq : f=1
      · simp only [if_pos eq]
        exact (le_total u v).imp (fun h _ hp => inside hp _ le_rfl h) (fun h _ hp => inside hp _ le_rfl h)
      simp only [if_neg eq]
      exact (le_total v u).imp (fun h _ hp => inside hp _ h le_rfl) (fun h _ hp => inside hp _ h le_rfl)
    with small|small
  · apply pick e base a bc uh rh qh qu l r ord rev Z lu ur
    rintro μ h ⟨⟨g,bS⟩,cT⟩
    obtain ⟨m,E,B,C,⟨mB,tB,_⟩,mC,tC,_⟩ := data μ h g
    refine ⟨m,E,B,C,by rwa [mB,bS],mC,?_⟩
    linarith only [small μ h,tC,cT]
  apply pick e base a bc.symm rh uh qh qr l r ord rev Y lv vr
  rintro μ h ⟨⟨g,bS⟩,cT⟩
  obtain ⟨m,E,B,C,⟨mB,tB,_⟩,mC,tC,_⟩ := data μ h g
  refine ⟨m.rev,E,C,B,by rwa [mC,cT],mB,?_⟩
  linarith only [small μ h,tB,bS]

lemma game (a : I) (bc : b≠c) (base : Legal (0,1) p)
    (uh : U≠H) (rh : R≠H) (qh : Q≠H) (qu : Q≠U) (qr : Q≠R)
    (l : (p H).1 ≤ x) (r : x ≤ (p H).2)
    (data : ∀ μ, is_cake_profile μ → P μ →
      Backed μ a b c p H U R Q x ∧ cost μ b p H x = V μ b (p U)) :
    Win P (0+1+1+1+1+1+1+1+4+4+4) := by
  apply grid (by decide) a (tail p H x) r (base.2 H).2.2
  intro t e
  apply rowAsk b (cell t)
  intro B
  apply rowAsk c (cell t)
  intro C
  apply ask c (main p H x)
  intro W
  apply ask c (p R)
  intro K
  obtain ⟨f,_,high⟩ := univ.exists_max_image B ⟨a,mem_univ _⟩
  obtain ⟨y,yf⟩ : ∃ y, y≠f := by
    by_cases n : b=f
    · exact ⟨c,by rw [←n]; exact bc.symm⟩
    exact ⟨b,n⟩
  obtain ⟨g,gf,best⟩ := CakeInitial.topExcept C f y yf
  by_cases done : K+C f ≤ W+C g
  · apply deliver base e.legal l r a bc uh gf.symm
    rintro μ h ⟨⟨⟨⟨⟨p0,E⟩,F⟩,G⟩,w0⟩,k0⟩
    obtain ⟨m,tie⟩ := data μ h p0
    change cost μ c p H x = W at w0
    refine ⟨m.same,m.equal,fun _ _ _ _ => (E _ _).le,?_,?_,?_⟩
    · rw [tie,F,F]; exact add_le_add le_rfl (high _ (mem_univ _))
    · rw [G,G,w0]; rw [←k0] at done; linarith only [m.cm _ uh,done]
    intro j jh k hk
    rw [F,F,G,G]
    exact ⟨add_le_add (m.bm _ jh) (high _ (mem_univ _)),
      add_le_add ((m.cm _ jh).trans m.cp) (best _ hk.1)⟩
  obtain ⟨i,j,z,ord,rev⟩ := friends f
  let Y := max (B i) (B j)
  let Z := max (C i) (C j)
  apply duel a bc base uh rh qh qu qr l r e ord rev ((B f+Y)/2) ((W+C f+Z-K)/2) Y Z
  rintro μ h ⟨⟨⟨⟨⟨p0,E⟩,F⟩,G⟩,w0⟩,k0⟩
  obtain ⟨m,tie⟩ := data μ h p0
  change cost μ c p H x = W at w0
  have ki : K ≤ W := by rw [←k0,←w0]; exact m.cp
  have nt (y : I) : 0 ≤ B y := by rw [← F]; exact nn μ b _
  have nv (y : I) : 0 ≤ C y := by rw [← G]; exact nn μ c _
  have ui : i≠f ∧ j≠f := by
    simp only [Ways,Prod.mk.injEq] at ord
    rcases ord with q|q|q|q|q|q|q|q <;> obtain ⟨rfl,rfl,rfl,rfl⟩ := q <;> decide
  have y0 : 0 ≤ Y := (nt i).trans (le_max_left _ _)
  have z0 : 0 ≤ Z := (nv i).trans (le_max_left _ _)
  have y1 : Y ≤ B f := max_le (high _ (mem_univ _)) (high _ (mem_univ _))
  have z1 : Z ≤ C g := max_le (best _ ui.1) (best _ ui.2)
  refine ⟨m,E,?_,?_,?_,?_⟩
  · intro k; rw [F,F]; exact high _ (mem_univ _)
  · intro k; rw [G,G]
    by_cases d : k=f
    · rw [d]
    linarith only [done,ki,best _ d]
  · unfold avg
    rw [tie,F,F,F]
    exact ⟨rfl,by ring,by linarith only [nt f,y0],by linarith only [y1]⟩
  unfold avg
  rw [w0,G,G,G,k0]
  exact ⟨rfl,by ring,by linarith only [ki,nv f,z0],by linarith only [done,z1]⟩

lemma mains (a : I) (bc : b≠c) (base : Legal (0,1) p)
    (H U R Q : I) (uh : U≠H) (rh : R≠H) (qh : Q≠H) (qu : Q≠U) (qr : Q≠R)
    (S T : ℝ)
    (data : ∀ μ, is_cake_profile μ → P μ →
      (∀ i, ordinary b c i → μ i=μ a) ∧ (∀ i j, V μ a (p i)=V μ a (p j)) ∧
      V μ b (p U) = S ∧ V μ c (p R) = T ∧
      S ≤ V μ b (p H) ∧ T ≤ V μ c (p H) ∧
      (∀ j, j ≠ H → V μ b (p j) ≤ S) ∧ (∀ j, j ≠ H → V μ c (p j) ≤ T) ∧
      V μ b (p H)+4*V μ b (p Q) ≤ 5*S ∧ V μ c (p H)+4*V μ c (p Q) ≤ 5*T) :
    Win P 21 := by
  have l := (base.2 H).2.1
  have r : (p H).2 ≤ 1 := (base.2 H).2.2
  apply mark b l r S
  · intro μ h g
    obtain ⟨_,_,e,_,u,_⟩ := data _ h g
    rw [Prod.mk.eta]
    exact ⟨(nn μ _ _).trans_eq e,u⟩
  intro x lx xr
  apply mark c l r T
  · intro μ h g
    obtain ⟨_,_,_,e,_,u,_⟩ := data _ h g.1
    rw [Prod.mk.eta]
    exact ⟨(nn μ _ _).trans_eq e,u⟩
  intro y ly yr
  rcases le_total y x with yx|xy
  · apply game a bc base uh rh qh qu qr lx xr
    rintro μ h ⟨⟨g,e⟩,f⟩
    obtain ⟨copies,E,B,C,_,_,top,w,sl,ss⟩ := data μ h g
    refine ⟨⟨copies,E,(e.trans B.symm).ge,?_,fun j hj => (top j hj).trans_eq B.symm,
      fun j hj => (w j hj).trans_eq C.symm,by rwa [B],by rwa [C]⟩,e.trans B.symm⟩
    rw [C,←f]; exact inside h _ le_rfl yx
  apply game a bc.symm base rh uh qh qr qu ly yr
  rintro μ h ⟨⟨g,e⟩,f⟩
  obtain ⟨copies,E,B,C,_,_,top,w,sl,ss⟩ := data μ h g
  refine ⟨⟨fun i hi => copies i ⟨hi.2,hi.1⟩,E,(f.trans C.symm).ge,?_,fun j hj => (w j hj).trans_eq C.symm,
    fun j hj => (top j hj).trans_eq B.symm,by rwa [C],by rwa [B]⟩,f.trans C.symm⟩
  rw [B,←e]; exact inside h _ le_rfl xy

open CakeInitial CakeOrbit
def Disc (B C : I → ℝ) :=
  ∀ H, CakeHole.Common B C H → ∃ Q, Q≠H ∧
    (∃ U, U≠H ∧ B H+4*B Q ≤ 5*B U) ∧ ∃ R, R≠H ∧ C H+4*C Q ≤ 5*C R

lemma tablePlay (a : I) (base : Legal (0,1) p) (B C : I → ℝ) (disc : Disc B C)
    (table : ∀ μ, is_cake_profile μ → P μ → Table (n:=2) μ a p B C) :
    Win P 21 := by
  have bc : (0:I) ≠ 1 := Fin.zero_ne_one
  by_cases direct : ∃ x y, x≠y ∧ (∀ j, B j ≤ B x) ∧ (∀ j, C j ≤ C y)
  · obtain ⟨x,y,ne,hx,hy⟩ := direct
    obtain ⟨π,l,r⟩ := pairPerm bc ne
    have legal := base.perm π
    apply closeOne _ (legal.1.tiles (fun j => (legal.2 j).2.1))
    intro μ h g i j
    obtain ⟨E,F,W⟩ := table μ h g
    by_cases ib : i=0
    · subst i
      simp only [Function.comp_apply,l,F]
      exact hx _
    by_cases ic : i=1
    · subst i
      simp only [Function.comp_apply,r,W]
      exact hy _
    obtain ⟨k,rfl⟩ := orig (n:=2) (show ordinary 0 1 i from ⟨ib,ic⟩)
    unfold TwoIntervals.val
    rw [E.same k]
    exact (E.equal _ _).le
  obtain ⟨H,_,h⟩ := univ.exists_max_image B ⟨0,mem_univ _⟩
  obtain ⟨J,_,j⟩ := univ.exists_max_image C ⟨0,mem_univ _⟩
  have same : H=J := by
    by_contra ne
    exact direct ⟨H,J,ne,fun _ => h _ (mem_univ _),fun _ => j _ (mem_univ _)⟩
  subst J
  have topB (i) (ne : i≠H) : B i < B H := by
    by_contra! le
    exact direct ⟨i,H,ne,fun k => (h k (mem_univ _)).trans le,fun _ => j _ (mem_univ _)⟩
  have topC (i) (ne : i≠H) : C i < C H := by
    by_contra! le
    exact direct ⟨H,i,ne.symm,fun _ => h _ (mem_univ _),fun k => (j k (mem_univ _)).trans le⟩
  obtain ⟨z,hz⟩ : ∃ z, z≠H := by
    by_cases e : (0:I)=H
    · exact ⟨1,by rw [←e]; exact bc.symm⟩
    exact ⟨0,e⟩
  obtain ⟨U,u,bu⟩ := topExcept B H z hz
  obtain ⟨Vv,v,cv⟩ := topExcept C H z hz
  obtain ⟨Q,qh,⟨k,kh,low⟩,g,gh,cheapC⟩ := disc H (fun j hj => ⟨topB j hj,topC j hj⟩)
  have db : B H+4*B Q ≤ 5*B U := by linarith only [low,bu _ kh]
  have dc : C H+4*C Q ≤ 5*C Vv := by linarith only [cheapC,cv _ gh]
  have qu : Q≠U := by intro hq; rw [hq] at db; linarith only [db,topB _ u]
  have qr : Q≠Vv := by intro hq; rw [hq] at dc; linarith only [dc,topC _ v]
  apply mains a bc base H U Vv Q u v qh qu qr (B U) (C Vv)
  intro μ h z0
  obtain ⟨E,F,W⟩ := table μ h z0
  refine ⟨?_,E.equal,F _,W _,?_⟩
  · intro i hi
    obtain ⟨k,rfl⟩ := orig (n:=2) hi
    exact E.same k
  simp only [F,W]
  exact ⟨(topB _ u).le,(topC _ v).le,bu,cv,db,dc⟩

lemma build (a : I) : Win (CakeHole.Promise (n:=2) a Disc) 33 :=
  CakeHole.start (n:=2) (d:=21) a Disc (fun _ e B C ok => tablePlay a e.legal B C ok fun _ _ h => h)
end
end CakeTogether

theorem cake_four_one_discount_query_bound (a : Fin 4) :
    ∃ p : RwCakeProtocol 4, rw_cake_queries_le 33 p ∧
      ∀ μ : Fin 4 → MeasureTheory.Measure ℝ, is_cake_profile μ →
        ((∀ j : Fin 2, μ j.succ.succ = μ a) ∧
          ∀ t : ℕ → ℝ, t 0=0 ∧ t 4=1 ∧ (∀ l<4, t l ≤ t (l+1)) →
            let V (i j : Fin 4) := (μ i).real (Set.Icc (t j.val) (t (j.val+1)))
            (∀ i j, V a i = V a j) →
              ∀ H, (∀ j, j≠H → V 0 j < V 0 H ∧ V 1 j < V 1 H) →
                ∃ Q, Q≠H ∧
                  (∃ U, U≠H ∧ V 0 H+4*V 0 Q ≤ 5*V 0 U) ∧
                  ∃ R, R≠H ∧ V 1 H+4*V 1 Q ≤ 5*V 1 R) →
        rw_cake_envy_free_intervals 2 μ p := by
  exact CakeTogether.build a
