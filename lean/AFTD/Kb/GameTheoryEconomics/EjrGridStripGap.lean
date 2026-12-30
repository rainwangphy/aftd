import AFTD.Prelude

/-!
# ejr_grid_strip_gap

Topic: social_choice   Node: 867034688627

Provenance: helper lemma. IN-3549, OP-22, approval rankings arXiv:2007.01795 §7.1 Q2. Arithmetic obstruction to extending ejr_prepaid_strip into a universal zero-price deletion procedure. The price and cut tests are unrolled on nine voter types. This leaves the prepaid price conjecture open.

At t=5 and quota 30 take types p,u,v,x,y,w,k,m,s of masses 24,5,7,21,7,28,8,8,8. The seeds are u,k,m,s. Demands are puv, vxk and the six row-column unions of xy or w with k,m or s. The price inequalities at scale five hold with no promotions and two purchases of vxk. In contrast, the following relaxation of removal at zero prices is infeasible. Use positive total purchase count with a,b,c,d copies of the first two demands and the two rows respectively. Counts i,j,l on seed columns include b in the total. Allow net contributions p through s bounded above by initial plus purchased hits minus seed costs, or their caps. Only the first demand could be promoted since its fresh mass is 31 and each other has 28. Thus cap fresh voters outside it and all seeds at four per voter, and allow five on the first demand’s fresh voters when purchased. Every demand without a six-hit voter must receive zero contribution on all its types. Contributions must pay 30 times the total number of purchases. The formal relaxation retains only the listed upper bounds, even dropping some individual hit bounds.
-/

namespace EJRGridGap
set_option maxHeartbeats 1300000

theorem ceiling {a b c d p u v x y w k : Nat}
    (active : 0 < a+b+c+d)
    (p1 : p ≤ 24*a) (p2 : p ≤ 120)
    (u1 : u ≤ 5*(1+a)) (u2 : u ≤ 20)
    (v1 : v ≤ 7*(a+b)) (v2 : v ≤ 35) (v3 : a = 0 → v ≤ 28)
    (h : 4 ≤ a ∨ 6 ≤ a+b ∨ p+u+v=0)
    (g : 6 ≤ a+b ∨ 6 ≤ b+c ∨ 4 ≤ b+c+d ∨ v=0)
    (x1 : x ≤ 84) (y1 : y ≤ 7*c) (y2 : y ≤ 28) (w1 : w ≤ 112)
    (X : 6 ≤ b+c ∨ 12 ≤ b+c+d ∨ x+y=0)
    (Y : 6 ≤ d ∨ 12 ≤ b+c+d ∨ w=0)
    (k1 : k ≤ 96) (k2 : 12 ≤ b+c+d ∨ k ≤ 8*(b+c+d))
    (k3 : 8 ≤ b+c+d ∨ k ≤ 32) (k4 : 4 ≤ b+c+d ∨ k=0) :
    p+u+v+x+y+w+k < 30*(a+b+c+d) := by
  by_cases j : 12 ≤ b+c+d
  · omega
  by_cases l : 6 ≤ b+c
  · have := Y.resolve_left (by omega)
    omega
  have : x+y = 0 := (X.resolve_left l).resolve_left j
  by_cases m : 6 ≤ d
  · omega
  have : w = 0 := (Y.resolve_left m).resolve_left j
  omega

def strip : Prop :=
  ∃ a b c d i j l p u v x y w k m s : Nat,
    0 < a+b+c+d ∧ b+c+d=i+j+l ∧
    p ≤ 24*a ∧ p ≤ 120 ∧ u ≤ 5*(1+a) ∧ u ≤ 20 ∧
    v ≤ 7*(a+b) ∧ v ≤ 35 ∧ (a = 0 → v ≤ 28) ∧
    x ≤ 84 ∧ y ≤ 7*c ∧ y ≤ 28 ∧ w ≤ 112 ∧ k ≤ 32 ∧ m ≤ 32 ∧ s ≤ 32 ∧
    (4 ≤ a ∨ 6 ≤ a+b ∨ p+u+v=0) ∧
    (6 ≤ a+b ∨ 6 ≤ b+c ∨ 4 ≤ i ∨ v+x+k=0) ∧
    (6 ≤ b+c ∨ 4 ≤ i ∨ x+y+k=0) ∧
    (6 ≤ b+c ∨ 4 ≤ j ∨ x+y+m=0) ∧
    (6 ≤ b+c ∨ 4 ≤ l ∨ x+y+s=0) ∧
    (6 ≤ d ∨ 4 ≤ i ∨ w+k=0) ∧ (6 ≤ d ∨ 4 ≤ j ∨ w+m=0) ∧
    (6 ≤ d ∨ 4 ≤ l ∨ w+s=0) ∧
    30*(a+b+c+d) ≤ p+u+v+x+y+w+k+m+s

theorem noStrip : ¬strip := by
  rintro ⟨a,b,c,d,i,j,l,p,u,v,x,y,w,k,m,s,act,eq,p1,p2,u1,u2,v1,v2,v3,x1,y1,y2,w1,
    k1,m1,s1,h,g,X1,X2,X3,Y1,Y2,Y3,bal⟩
  have B : 12 ≤ b+c+d ∨ ((4 ≤ i ∨ k=0) ∧ (4 ≤ j ∨ m=0) ∧ (4 ≤ l ∨ s=0)) := by
    omega
  have X : 6 ≤ b+c ∨ 12 ≤ b+c+d ∨ x+y=0 := by omega
  have Y : 6 ≤ d ∨ 12 ≤ b+c+d ∨ w=0 := by omega
  have G : 6 ≤ a+b ∨ 6 ≤ b+c ∨ 4 ≤ b+c+d ∨ v=0 := by omega
  clear X1 X2 X3 Y1 Y2 Y3 g
  have f := ceiling (k:=k+m+s) act p1 p2 u1 u2 v1 v2 v3 h G x1 y1 y2 w1 X Y
    (by omega) (by omega) (by omega) (by omega)
  omega

def localOK (h e c r : Nat) : Prop :=
  c ≤ 5 ∧ r ≤ 5*(1+h) ∧ r+c*(6-h-e)+5*e ≤ 30

def priced : Prop :=
  ∃ p u v x y w k m s P U V X Y W K M S : Nat,
    localOK 0 1 p P ∧ localOK 2 0 u U ∧ localOK 2 1 v V ∧
    localOK 2 1 x X ∧ localOK 0 1 y Y ∧ localOK 0 1 w W ∧
    localOK 4 0 k K ∧ localOK 2 0 m M ∧ localOK 2 0 s S ∧
    150 ≤ 24*p+5*u+7*v ∧ 150 ≤ 7*v+21*x+8*k ∧
    150 ≤ 21*x+7*y+8*k ∧ 150 ≤ 21*x+7*y+8*m ∧ 150 ≤ 21*x+7*y+8*s ∧
    150 ≤ 28*w+8*k ∧ 150 ≤ 28*w+8*m ∧ 150 ≤ 28*w+8*s ∧
    5*(2*30+116+29) ≤ 24*P+5*U+7*V+21*X+7*Y+28*W+8*K+8*M+8*S
end EJRGridGap

theorem ejr_grid_strip_gap : EJRGridGap.priced ∧ ¬EJRGridGap.strip := by
  refine ⟨?_,EJRGridGap.noStrip⟩
  exact ⟨4,4,5,4,4,4,5,5,5,5,14,10,13,5,5,20,10,10,by unfold EJRGridGap.localOK; decide⟩
