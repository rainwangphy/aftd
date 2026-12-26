import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourNearUniformFieldAllocation
import AFTD.Kb.GameTheoryEconomics.CakeFourGiftExchangeArithmetic
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsShortAwardCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourSlideCriterion
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsInfinitesimalCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourGiftPriceBounds
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cake_four_regular_field_allocation

Topic: fair_division   Node: a6550a1fe6b9

Provenance: helper lemma. OP-4191, IN-2741, session 10 (December 26). A case of cake_four_one_pair_query_bound. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

Let K be a linearly ordered field, let B,C be order automorphisms of K, and let M,m be natural numbers with m>0. Assume the following for E=B and for E=C.
(1) E(0)=0 and E(1)=1.
(2) For all x<=y in K with 0<=x and y<=1, y-x <= M(E(y)-E(x)) and E(y)-E(x) <= M(y-x).
(3) For all a,x,y,u,v in K with 0<=a, a<=x<=y, y<=a+1/m, y<=1, a<=u<=v, v<=a+1/m and v<=1, one has 1000 M^2 (E(y)-E(x))(v-u) <= (1000 M^2+1)(E(v)-E(u))(y-x).
Consider four rows numbered from 0. Row 0 values an interval [x,y] at B(y)-B(x), row 1 values it at C(y)-C(x), and rows 2 and 3 value it at y-x. Then there are a natural number k, points x(0)=0,...,x(k)=1 of K, weakly increasing, and an assignment of the k consecutive intervals [x(j),x(j+1)] to the four labels, at most two intervals per label, such that every row i values the total of the intervals labelled i at least as much as the total of the intervals of any label j. The field need not be Archimedean.
-/

namespace CakeSmooth
open CakeBack CakeThin CakeSign CakeRivals CakeSlideTest CakeNear
open Finset hiding val mk
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section moves
variable {k : Fin 4} {w : K} {σ : Equiv.Perm (Fin 4)} {δ η : K}

/-- the interval next to the end of quarter `k` where the gifts are cut -/
def lo (k : Fin 4) (δ : K) : K := ![0,1/4,1/2,1-δ] k
def hi (k : Fin 4) (δ : K) : K := ![δ,1/4+δ,1/2+δ,1] k

/-- density within `η/1000` of one near that end, and at least `η` everywhere -/
def Reg (k : Fin 4) (δ η : K) (f : K → K) :=
  (∀ u v, lo k δ ≤ u → u ≤ v → v ≤ hi k δ →
    (1-η/1000)*(v-u) ≤ f v - f u ∧ f v - f u ≤ (1+η/1000)*(v-u)) ∧
  ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 → η*(v-u) ≤ f v - f u

/-- the same with a fixed constant -/
def Loc (k : Fin 4) (δ : K) (f : K → K) := ∀ u v, lo k δ ≤ u → u ≤ v → v ≤ hi k δ →
  999/1000*(v-u) ≤ f v - f u ∧ f v - f u ≤ 1001/1000*(v-u)

lemma Reg.loc (e1 : η ≤ 1) {f : K → K} (F : Reg k δ η f) : Loc k δ f := by
  intro u v a h c
  have g := F.1 u v a h c
  have m : η*(v-u) ≤ 1*(v-u) := mul_le_mul_of_nonneg_right e1 (by linarith only [h])
  have p : (1-η/1000)*(v-u) = (v-u) - η*(v-u)/1000 := by ring
  have q : (1+η/1000)*(v-u) = (v-u) + η*(v-u)/1000 := by ring
  rw [p] at g; rw [q] at g
  constructor <;> linarith [g.1,g.2]

lemma gift_step {f : K → K} {k : Fin 4} (F : Loc k δ f) (i : Fin 4) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d)
    (h : 16*(w+d) ≤ δ) : |gift k f (w+d) i - gift k f w i - d| ≤ 7/1000*d := by
  have key : ∃ x y x' y', gift k f w i = f y - f x ∧ gift k f (w+d) i = f y' - f x' ∧
      ((lo k δ ≤ x ∧ x ≤ x' ∧ y ≤ y' ∧ y' ≤ hi k δ ∧ x'-x ≤ 3*d ∧ y'-y = x'-x+d ∧ x ≤ y) ∨
       (lo k δ ≤ x' ∧ x' ≤ x ∧ y' ≤ y ∧ y ≤ hi k δ ∧ y-y' ≤ 3*d ∧ x-x' = y-y'+d ∧ x ≤ y)) := by
    clear F
    fin_cases k <;> fin_cases i
    · exact ⟨0,w,0,(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨w,2*w,(w+d),2*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨2*w,3*w,2*(w+d),3*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨3*w,4*w,3*(w+d),4*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4,1/4+w,1/4,1/4+(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+w,1/4+2*w,1/4+(w+d),1/4+2*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+2*w,1/4+3*w,1/4+2*(w+d),1/4+3*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+3*w,1/4+4*w,1/4+3*(w+d),1/4+4*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2,1/2+w,1/2,1/2+(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+w,1/2+2*w,1/2+(w+d),1/2+2*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+2*w,1/2+3*w,1/2+2*(w+d),1/2+3*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+3*w,1/2+4*w,1/2+3*(w+d),1/2+4*(w+d),rfl,rfl,.inl ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-w,1,1-(w+d),1,rfl,rfl,.inr ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-2*w,1-w,1-2*(w+d),1-(w+d),rfl,rfl,.inr ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-3*w,1-2*w,1-3*(w+d),1-2*(w+d),rfl,rfl,.inr ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-4*w,1-3*w,1-4*(w+d),1-3*(w+d),rfl,rfl,.inr ⟨(by simp only [lo,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by simp only [hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val]; linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
  obtain ⟨x,y,x',y',e,e',⟨h1,h2,h3,h4,h5,h6,h7⟩|⟨h1,h2,h3,h4,h5,h6,h7⟩⟩ := key
  · have a := F x x' h1 h2 (by linarith only [h2,h3,h4,h6,h7,d0])
    have b := F y y' (h1.trans h7) h3 h4
    rw [e,e',abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,h5,h6]
  have a := F x' x h1 h2 (h7.trans h4)
  have b := F y' y (by linarith only [h1,h2,h6,h7,h3,d0]) h3 h4
  rw [e,e',abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,h5,h6]

lemma rest_step {f : K → K} {k : Fin 4} (F : Loc k δ f) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d)
    (h : 16*(w+d) ≤ δ) : |rest k f (w+d) - rest k f w + 4*d| ≤ 4/1000*d := by
  rw [abs_le]
  unfold Loc lo hi at F
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val] at F
  · have e := F (4*w) (4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [w0, d0, h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1/4+4*w) (1/4+4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [w0, d0, h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1/2+4*w) (1/2+4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [w0, d0, h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1-4*(w+d)) (1-4*w) (by linarith only [w0, d0, h]) (by linarith only [d0]) (by linarith only [w0])
    simp only [rest]; constructor <;> linarith [e.1,e.2]

/-- enlarging every gift by `d` moves the short award down by `3d` and the others up by `d` -/
lemma val_short {f : K → K} (F : Loc k δ f) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d) (h : 16*(w+d) ≤ δ) :
    |val k (w+d) σ f k - val k w σ f k + 3*d| ≤ 11/1000*d := by
  have a := abs_le.mp (gift_step F (σ k) w0 d0 h)
  have b := abs_le.mp (rest_step F w0 d0 h)
  unfold val main; rw [if_pos rfl,if_pos rfl,abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]
lemma val_full {f : K → K} (F : Loc k δ f) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d) (h : 16*(w+d) ≤ δ)
    {j : Fin 4} (jk : j ≠ k) : |val k (w+d) σ f j - val k w σ f j - d| ≤ 7/1000*d := by
  have a := gift_step F (σ j) w0 d0 h
  unfold val main; rw [if_neg jk,if_neg jk]
  convert a using 2; ring

variable {E : Fin 4 → K ≃o K} (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
  (e0 : 0 < η) (e1 : η ≤ 1) (dl : δ ≤ 1)
  (F : ∀ i, i=0 ∨ i=1 → Reg k δ η (E i))
include copies e0 e1 dl F

/-- if both rivals prefer a long award, their gaps to the short one nearly agree -/
lemma closeUp (w0 : 0 ≤ w) (w1 : 16*w ≤ δ) {r s : Fin 4} (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0))
    {u : K} (u0 : 0 ≤ u) (u1 : u ≤ 3*w)
    (R : ∀ j, j ≠ k → val k w σ (E r) j ≤ val k w σ (E r) k + u)
    (S : ∃ j, j ≠ k ∧ val k w σ (E s) k + 253/250*u ≤ val k w σ (E s) j) : Solved (fun i => ⇑(E i)) := by
  have fr : Loc k δ (E r) := (F r (by rcases rs with h|h <;> simp [h.1])).loc e1
  have fs : Loc k δ (E s) := (F s (by rcases rs with h|h <;> simp [h.2])).loc e1
  have e : w - 503/2000*u + 503/2000*u = w := by ring
  have a0 : 0 ≤ w - 503/2000*u := by linarith only [u0, u1]
  have d0 : 0 ≤ 503/2000*u := by linarith only [u0]
  have h : 16*(w - 503/2000*u + 503/2000*u) ≤ δ := by rw [e]; exact w1
  refine assign (w := w-503/2000*u) copies a0 (by linarith only [dl, w1, u0]) rs (σ := σ) (k := k) ?_ ?_
  · intro j jk
    have a := abs_le.mp (val_short (k:=k) (σ:=σ) fr a0 d0 h)
    have b := abs_le.mp (val_full (k:=k) (σ:=σ) fr a0 d0 h jk)
    rw [e] at a b
    linarith [R j jk,a.1,a.2,b.1,b.2]
  obtain ⟨j,jk,hj⟩ := S
  refine ⟨j,jk,?_⟩
  have a := abs_le.mp (val_short (k:=k) (σ:=σ) fs a0 d0 h)
  have b := abs_le.mp (val_full (k:=k) (σ:=σ) fs a0 d0 h jk)
  rw [e] at a b
  linarith [a.1,a.2,b.1,b.2]

/-- if both rivals prefer the short award, their leads nearly agree -/
lemma closeDown (w0 : 0 ≤ w) {u : K} (u0 : 0 ≤ u) (w1 : 16*(w+u) ≤ δ)
    {r s : Fin 4} (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0))
    (R : ∀ j, j ≠ k → val k w σ (E r) j + 253/250*u ≤ val k w σ (E r) k)
    (S : ∃ j, j ≠ k ∧ val k w σ (E s) k ≤ val k w σ (E s) j + u) : Solved (fun i => ⇑(E i)) := by
  have fr : Loc k δ (E r) := (F r (by rcases rs with h|h <;> simp [h.1])).loc e1
  have fs : Loc k δ (E s) := (F s (by rcases rs with h|h <;> simp [h.2])).loc e1
  have d0 : 0 ≤ 503/2000*u := by linarith only [u0]
  have h : 16*(w + 503/2000*u) ≤ δ := by linarith only [u0, w1]
  refine assign (w := w+503/2000*u) copies (by linarith only [w0, d0]) (h.trans dl) rs (σ := σ) (k := k) ?_ ?_
  · intro j jk
    have a := abs_le.mp (val_short (k:=k) (σ:=σ) fr w0 d0 h)
    have b := abs_le.mp (val_full (k:=k) (σ:=σ) fr w0 d0 h jk)
    linarith [R j jk,a.1,a.2,b.1,b.2]
  obtain ⟨j,jk,hj⟩ := S
  refine ⟨j,jk,?_⟩
  have a := abs_le.mp (val_short (k:=k) (σ:=σ) fs w0 d0 h)
  have b := abs_le.mp (val_full (k:=k) (σ:=σ) fs w0 d0 h jk)
  linarith [a.1,a.2,b.1,b.2]

/-- slide the shared mark until agent 0 is indifferent -/
lemma tie (w0 : 0 ≤ w) (w1 : 16*w ≤ δ) {y : Fin 4} (yk : y ≠ k) (T : Near k y (σ k) (σ y))
    (P : ∀ i, i=0 ∨ i=1 → ∀ z, z ≠ k → z ≠ y →
      2 * val k w σ (E i) z ≤ val k w σ (E i) k + val k w σ (E i) y)
    (lo : val k w σ (E 0) k ≤ val k w σ (E 0) y)
    (hi : val k w σ (E 0) y ≤ val k w σ (E 0) k + η*w) : Solved (fun i => ⇑(E i)) := by
  by_contra bad
  have w2 : 16*w ≤ 1 := w1.trans dl
  have ew : η*w ≤ w := by simpa using mul_le_mul_of_nonneg_right e1 w0
  have L := legal k w0 w2 σ
  have F0 := (F 0 (.inl rfl)).2
  have mono := (E 0).monotone
  have rng : ∀ l, l ≤ 8 → 0 ≤ mk k w l ∧ mk k w l ≤ 1 := by
    intro l hl
    fin_cases k <;> interval_cases l <;> simp only [mk] <;> constructor <;> linarith only [w2, w0]
  obtain ⟨m,hm,h⟩ := shared k w σ yk T
  have key : ∃ s, mk k w m ≤ s ∧ s ≤ mk k w (m+2) ∧
      (∀ f : K → K, ∀ z, z ≠ k → z ≠ y →
        pay (n:=2) (Function.update (mk k w) (m+1) s) (own k σ) f z = val k w σ f z) ∧
      ∃ c : (K → K) → K, (∀ f : K → K,
        pay (n:=2) (Function.update (mk k w) (m+1) s) (own k σ) f k = val k w σ f k + c f ∧
        pay (n:=2) (Function.update (mk k w) (m+1) s) (own k σ) f y = val k w σ f y - c f) ∧
        2 * c (E 0) = val k w σ (E 0) y - val k w σ (E 0) k ∧ 0 ≤ c id ∧ c id ≤ w := by
    set D := (val k w σ (E 0) y - val k w σ (E 0) k)/2 with hD
    have D0 : 0 ≤ D := by linarith only [lo, hD]
    have D1 : D ≤ η*w/2 := by linarith only [hi, hD]
    have ew0 : 0 ≤ η*w := mul_nonneg e0.le w0
    have inc0 := L.2.2.1 m (by omega)
    have inc1 := L.2.2.1 (m+1) (by omega)
    have r0 := rng m (by omega)
    have r1 := rng (m+1) (by omega)
    have r2 := rng (m+2) (by omega)
    rcases h with ⟨⟨oy,ox⟩,len⟩|⟨⟨ox,oy⟩,len⟩
    · obtain ⟨s,hs⟩ := (E 0).surjective (E 0 (mk k w (m+1)) - D)
      have g := F0 _ _ r0.1 inc0 r1.2
      have big : η*w ≤ η*(mk k w (m+1) - mk k w m) :=
        mul_le_mul_of_nonneg_left (by rcases len with e|e <;> rw [e]; linarith only [w2]) e0.le
      have s0 : mk k w m ≤ s := (E 0).le_iff_le.mp (by rw [hs]; linarith only [D1, ew0, g, big])
      have s1 : s ≤ mk k w (m+1) := (E 0).le_iff_le.mp (by rw [hs]; linarith only [D0])
      have g' := F0 _ _ (r0.1.trans s0) s1 r1.2
      refine ⟨s,s0,s1.trans inc1,?_,fun f => f (mk k w (m+1)) - f s,?_,?_,?_,?_⟩
      · intro f z zk zy
        rw [move f m hm s z,ox,oy,if_neg zk.symm,if_neg zy.symm,pay_eq]; unfold val; ring
      · intro f
        constructor
        · rw [move f m hm s k,ox,oy,if_neg yk,if_pos rfl,pay_eq]; unfold val; ring
        rw [move f m hm s y,ox,oy,if_pos rfl,if_neg yk.symm,pay_eq]; unfold val; ring
      · simp only [hs]; rw [hD]; ring
      · simpa using s1
      simp only [id]; rw [hs] at g'
      exact le_of_mul_le_mul_left (by linarith only [D1, ew0, g']) e0
    obtain ⟨s,hs⟩ := (E 0).surjective (E 0 (mk k w (m+1)) + D)
    have g := F0 _ _ r1.1 inc1 r2.2
    have big : η*w ≤ η*(mk k w (m+2) - mk k w (m+1)) :=
      mul_le_mul_of_nonneg_left (by rcases len with e|e <;> rw [e]; linarith only [w2]) e0.le
    have s0 : mk k w (m+1) ≤ s := (E 0).le_iff_le.mp (by rw [hs]; linarith only [D0])
    have s1 : s ≤ mk k w (m+2) := (E 0).le_iff_le.mp (by rw [hs]; linarith only [D1, ew0, g, big])
    have g' := F0 _ _ r1.1 s0 (s1.trans r2.2)
    refine ⟨s,inc0.trans s0,s1,?_,fun f => f s - f (mk k w (m+1)),?_,?_,?_,?_⟩
    · intro f z zk zy
      rw [move f m hm s z,ox,oy,if_neg zk.symm,if_neg zy.symm,pay_eq]; unfold val; ring
    · intro f
      constructor
      · rw [move f m hm s k,ox,oy,if_pos rfl,if_neg yk,pay_eq]; unfold val; ring
      rw [move f m hm s y,ox,oy,if_neg yk.symm,if_pos rfl,pay_eq]; unfold val; ring
    · simp only [hs]; rw [hD]; ring
    · simpa using s0
    simp only [id]; rw [hs] at g'
    exact le_of_mul_le_mul_left (by linarith only [D1, ew0, g']) e0
  obtain ⟨s,s0,s1,oth,c,two,cE,c0,c1⟩ := key
  have pr : Pair (fun i => ⇑(E i)) (Function.update (mk k w) (m+1) s) (own k σ) k y := by
    intro z zk zy
    constructor
    · intro v
      rw [oth id z zk zy,val_len,if_neg zk]
      by_cases vk : v = k
      · rw [vk,(two id).1,val_len,if_pos rfl]; linarith only [c0, c1]
      by_cases vy : v = y
      · rw [vy,(two id).2,val_len,if_neg yk]; linarith only [c0]
      rw [oth id v vk vy,val_len,if_neg vk]
    intro i hi
    rw [oth _ z zk zy,(two _).1,(two _).2]
    linarith [P i hi z zk zy]
  rcases agree (asId copies) bad (legal_move L m hm s0 s1) yk.symm pr with q|q
  · have := q 0 (.inl rfl)
    simp only [(two _).1,(two _).2] at this; linarith only [cE, this]
  have := q 0 (.inl rfl)
  simp only [(two _).1,(two _).2] at this; linarith only [cE, this]

/-- the same when both rivals slightly prefer the short award: first enlarge the gifts -/
lemma tieDown (w0 : 0 ≤ w) {u : K} (u0 : 0 ≤ u) (uw : u ≤ η*w) (w1 : 16*(w+u) ≤ δ)
    {y : Fin 4} (yk : y ≠ k) (T : Near k y (σ k) (σ y))
    (P : ∀ i, i=0 ∨ i=1 → val k w σ (E i) k ≤ val k w σ (E i) y + u ∧
      val k w σ (E i) y + 9/10*u ≤ val k w σ (E i) k ∧
      ∀ z, z ≠ k → z ≠ y → val k w σ (E i) z + 1/10*u ≤ val k w σ (E i) y) :
    Solved (fun i => ⇑(E i)) := by
  have d0 : 0 ≤ 101/400*u := by linarith only [u0]
  have h : 16*(w + 101/400*u) ≤ δ := by linarith only [w1, d0]
  have st (i) (hi : i=0 ∨ i=1) := abs_le.mp (val_short (k:=k) (σ:=σ) ((F i hi).loc e1) w0 d0 h)
  have fu (i) (hi : i=0 ∨ i=1) (j) (jk : j ≠ k) := abs_le.mp (val_full (k:=k) (σ:=σ) ((F i hi).loc e1) w0 d0 h jk)
  refine tie (w := w+101/400*u) copies e0 e1 dl F (by linarith only [w0, d0]) h yk T ?_ ?_ ?_
  · intro i hi z zk zy
    have a := P i hi
    linarith [a.1,a.2.1,a.2.2 z zk zy,(st i hi).1,(st i hi).2,(fu i hi z zk).2,(fu i hi y yk).1]
  · have a := P 0 (.inl rfl)
    linarith [a.1,(st 0 (.inl rfl)).2,(fu 0 (.inl rfl) y yk).1]
  have a := P 0 (.inl rfl)
  have eu : 0 ≤ η*(101/400*u) := mul_nonneg e0.le d0
  rw [mul_add]
  linarith [a.2.1,(st 0 (.inl rfl)).1,(fu 0 (.inl rfl) y yk).2]
end moves

section assembly
variable {k : Fin 4} {δ η : K}

lemma gift_size {f : K → K} (F : Reg k δ η f) (i : Fin 4) {w : K} (w0 : 0 ≤ w) (w1 : 16*w ≤ δ) :
    w - η*w/1000 ≤ gift k f w i ∧ gift k f w i ≤ w + η*w/1000 := by
  have key : ∃ x y, gift k f w i = f y - f x ∧ y - x = w ∧ lo k δ ≤ x ∧ y ≤ hi k δ := by
    fin_cases k <;> fin_cases i
    · exact ⟨0,w,rfl,by ring,by simp [lo] <;> linarith,by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨w,2*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨2*w,3*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨3*w,4*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/4,1/4+w,rfl,by ring,by simp [lo] <;> linarith,by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/4+w,1/4+2*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/4+2*w,1/4+3*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/4+3*w,1/4+4*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/2,1/2+w,rfl,by ring,by simp [lo] <;> linarith,by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/2+w,1/2+2*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/2+2*w,1/2+3*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1/2+3*w,1/2+4*w,rfl,by ring,by simp [lo] <;> linarith only [w0],by simp [hi] <;> linarith only [w0, w1]⟩
    · exact ⟨1-w,1,rfl,by ring,by simp [lo] <;> linarith only [w0, w1],by simp [hi] <;> linarith⟩
    · exact ⟨1-2*w,1-w,rfl,by ring,by simp [lo] <;> linarith only [w0, w1],by simp [hi] <;> linarith only [w0]⟩
    · exact ⟨1-3*w,1-2*w,rfl,by ring,by simp [lo] <;> linarith only [w0, w1],by simp [hi] <;> linarith only [w0]⟩
    · exact ⟨1-4*w,1-3*w,rfl,by ring,by simp [lo] <;> linarith only [w0, w1],by simp [hi] <;> linarith only [w0]⟩
  obtain ⟨x,y,e,d,x0,y1⟩ := key
  have a := F.1 x y x0 (by linarith only [w0, d]) y1
  rw [d] at a; rw [e]
  constructor <;> linarith [a.1,a.2]

variable {E : Fin 4 → K ≃o K} (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
  (e0 : 0 < η) (e1 : η ≤ 1) (dl : δ ≤ 1)
  (F : ∀ i, i=0 ∨ i=1 → Reg k δ η (E i))
include copies e0 e1 dl F

lemma common {S : Fin 4} (Sk : S ≠ k) (top : ∀ j, j ≠ k → qu (E 0) j ≤ qu (E 0) S) {w : K}
    (w0 : 0 ≤ w) (w1 : 64*w ≤ δ) (cut : rest k (E 0) w = qu (E 0) S) : Solved (fun i => ⇑(E i)) := by
  by_contra bad
  obtain ⟨p,q,A,N⟩ := others k S Sk
  have kp : p ≠ k := A.2.1.symm
  have kq : q ≠ k := A.2.2.1.symm
  have all : ∀ j, j ≠ k → j = S ∨ j = p ∨ j = q := by
    intro j hj; exact (cover k S p q A j).resolve_left hj
  let ρ : Equiv.Perm (Fin 4) := Tuple.sort (fun i => -gift k (E 0) w i)
  have so : ∀ i j : Fin 4, i ≤ j → gift k (E 0) w (ρ j) ≤ gift k (E 0) w (ρ i) := by
    intro i j ij
    have := Tuple.monotone_sort (fun i => -gift k (E 0) w i) ij
    simp only [Function.comp_apply] at this
    linarith only [this]
  have dist : ∀ {a s u v : Fin 4}, D4 a s u v → D4 (ρ a) (ρ s) (ρ u) (ρ v) := by
    rintro a s u v ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩
    exact ⟨ρ.injective.ne a₁,ρ.injective.ne a₂,ρ.injective.ne a₃,ρ.injective.ne a₄,
      ρ.injective.ne a₅,ρ.injective.ne a₆⟩
  have w2 : 16*w ≤ δ := by linarith only [w0, w1]
  have ew : η*w ≤ w := by simpa using mul_le_mul_of_nonneg_right e1 w0
  have ew0 : 0 ≤ η*w := mul_nonneg e0.le w0
  have w3 : ∀ U, U ≤ η*w → 16*(w+U) ≤ δ := fun U h => by linarith only [w1, ew, ew0, h]
  have mk0 : main k (E 0) w k = main k (E 0) w S := by
    unfold main; rw [if_pos rfl,if_neg Sk]; exact cut
  have mp : main k (E 0) w p ≤ main k (E 0) w S := by
    unfold main; rw [if_neg kp,if_neg Sk]; exact top p kp
  have mq : main k (E 0) w q ≤ main k (E 0) w S := by
    unfold main; rw [if_neg kq,if_neg Sk]; exact top q kq
  have rng := fun i => gift_size (F 0 (.inl rfl)) i w0 w2
  -- the four transfers between the rows
  have up (r s : Fin 4) (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)) (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀)
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ η*w)
      (h₁ : main k (E r) w S + gift k (E r) w (ρ s₀) ≤ main k (E r) w k + gift k (E r) w (ρ a₀) + U)
      (h₂ : main k (E r) w p + gift k (E r) w (ρ u₀) ≤ main k (E r) w k + gift k (E r) w (ρ a₀) + U)
      (h₃ : main k (E r) w q + gift k (E r) w (ρ v₀) ≤ main k (E r) w k + gift k (E r) w (ρ a₀) + U) :
      main k (E s) w S + gift k (E s) w (ρ s₀) < main k (E s) w k + gift k (E s) w (ρ a₀) + 253/250*U ∧
      main k (E s) w p + gift k (E s) w (ρ u₀) < main k (E s) w k + gift k (E s) w (ρ a₀) + 253/250*U ∧
      main k (E s) w q + gift k (E s) w (ρ v₀) < main k (E s) w k + gift k (E s) w (ρ a₀) + 253/250*U := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    have R : ∀ j, j ≠ k → val k w σ (E r) j ≤ val k w σ (E r) k + U := by
      intro j hj
      rcases all j hj with rfl|rfl|rfl
      · unfold val; rw [e₁,e₂]; exact h₁
      · unfold val; rw [e₁,e₃]; exact h₂
      · unfold val; rw [e₁,e₄]; exact h₃
    have Q : ∀ j, j ≠ k → val k w σ (E s) j < val k w σ (E s) k + 253/250*U := by
      intro j hj
      by_contra h
      exact bad (closeUp copies e0 e1 dl F w0 w2 rs U0 (by linarith only [ew, U0, U1]) R ⟨j,hj,not_lt.mp h⟩)
    have q₁ := Q S Sk
    have q₂ := Q p kp
    have q₃ := Q q kq
    unfold val at q₁ q₂ q₃
    rw [e₁,e₂] at q₁; rw [e₁,e₃] at q₂; rw [e₁,e₄] at q₃
    exact ⟨q₁,q₂,q₃⟩
  have dn (r s : Fin 4) (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)) (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀)
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ η*w)
      (h₁ : main k (E r) w S + gift k (E r) w (ρ s₀) + 253/250*U ≤ main k (E r) w k + gift k (E r) w (ρ a₀))
      (h₂ : main k (E r) w p + gift k (E r) w (ρ u₀) + 253/250*U ≤ main k (E r) w k + gift k (E r) w (ρ a₀))
      (h₃ : main k (E r) w q + gift k (E r) w (ρ v₀) + 253/250*U ≤ main k (E r) w k + gift k (E r) w (ρ a₀)) :
      main k (E s) w S + gift k (E s) w (ρ s₀) + U < main k (E s) w k + gift k (E s) w (ρ a₀) ∧
      main k (E s) w p + gift k (E s) w (ρ u₀) + U < main k (E s) w k + gift k (E s) w (ρ a₀) ∧
      main k (E s) w q + gift k (E s) w (ρ v₀) + U < main k (E s) w k + gift k (E s) w (ρ a₀) := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    have R : ∀ j, j ≠ k → val k w σ (E r) j + 253/250*U ≤ val k w σ (E r) k := by
      intro j hj
      rcases all j hj with rfl|rfl|rfl
      · unfold val; rw [e₁,e₂]; exact h₁
      · unfold val; rw [e₁,e₃]; exact h₂
      · unfold val; rw [e₁,e₄]; exact h₃
    have Q : ∀ j, j ≠ k → val k w σ (E s) j + U < val k w σ (E s) k := by
      intro j hj
      by_contra h
      exact bad (closeDown copies e0 e1 dl F w0 U0 (w3 U U1) rs R ⟨j,hj,not_lt.mp h⟩)
    have q₁ := Q S Sk
    have q₂ := Q p kp
    have q₃ := Q q kq
    unfold val at q₁ q₂ q₃
    rw [e₁,e₂] at q₁; rw [e₁,e₃] at q₂; rw [e₁,e₄] at q₃
    exact ⟨q₁,q₂,q₃⟩
  -- exchanges with a shared mark
  have tieS (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k S (ρ a₀) (ρ s₀))
      (h : ∀ i, i=0 ∨ i=1 →
        2*(main k (E i) w p + gift k (E i) w (ρ u₀)) ≤ main k (E i) w k + gift k (E i) w (ρ a₀) +
          (main k (E i) w S + gift k (E i) w (ρ s₀)) ∧
        2*(main k (E i) w q + gift k (E i) w (ρ v₀)) ≤ main k (E i) w k + gift k (E i) w (ρ a₀) +
          (main k (E i) w S + gift k (E i) w (ρ s₀)))
      (lo : main k (E 0) w k + gift k (E 0) w (ρ a₀) ≤ main k (E 0) w S + gift k (E 0) w (ρ s₀))
      (hi : main k (E 0) w S + gift k (E 0) w (ρ s₀) ≤ main k (E 0) w k + gift k (E 0) w (ρ a₀) + η*w) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tie copies e0 e1 dl F w0 w2 (k:=k) (σ:=σ) Sk (by rw [e₁,e₂]; exact n) ?_ ?_ ?_)
    · intro i hi z zk zS
      rcases all z zk with rfl|rfl|rfl
      · exact absurd rfl zS
      · unfold val; rw [e₁,e₂,e₃]; exact (h i hi).1
      · unfold val; rw [e₁,e₂,e₄]; exact (h i hi).2
    · unfold val; rw [e₁,e₂]; exact lo
    unfold val; rw [e₁,e₂]; exact hi
  have tieP (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k p (ρ a₀) (ρ u₀))
      (h : ∀ i, i=0 ∨ i=1 →
        2*(main k (E i) w S + gift k (E i) w (ρ s₀)) ≤ main k (E i) w k + gift k (E i) w (ρ a₀) +
          (main k (E i) w p + gift k (E i) w (ρ u₀)) ∧
        2*(main k (E i) w q + gift k (E i) w (ρ v₀)) ≤ main k (E i) w k + gift k (E i) w (ρ a₀) +
          (main k (E i) w p + gift k (E i) w (ρ u₀)))
      (lo : main k (E 0) w k + gift k (E 0) w (ρ a₀) ≤ main k (E 0) w p + gift k (E 0) w (ρ u₀))
      (hi : main k (E 0) w p + gift k (E 0) w (ρ u₀) ≤ main k (E 0) w k + gift k (E 0) w (ρ a₀) + η*w) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tie copies e0 e1 dl F w0 w2 (k:=k) (σ:=σ) kp (by rw [e₁,e₃]; exact n) ?_ ?_ ?_)
    · intro i hi z zk zS
      rcases all z zk with rfl|rfl|rfl
      · unfold val; rw [e₁,e₂,e₃]; exact (h i hi).1
      · exact absurd rfl zS
      · unfold val; rw [e₁,e₃,e₄]; exact (h i hi).2
    · unfold val; rw [e₁,e₃]; exact lo
    unfold val; rw [e₁,e₃]; exact hi
  have downS (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k S (ρ a₀) (ρ s₀))
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ η*w) (h : ∀ i, i=0 ∨ i=1 →
        main k (E i) w k + gift k (E i) w (ρ a₀) ≤ main k (E i) w S + gift k (E i) w (ρ s₀) + U ∧
        main k (E i) w S + gift k (E i) w (ρ s₀) + 9/10*U ≤ main k (E i) w k + gift k (E i) w (ρ a₀) ∧
        main k (E i) w p + gift k (E i) w (ρ u₀) + 1/10*U ≤ main k (E i) w S + gift k (E i) w (ρ s₀) ∧
        main k (E i) w q + gift k (E i) w (ρ v₀) + 1/10*U ≤ main k (E i) w S + gift k (E i) w (ρ s₀)) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tieDown copies e0 e1 dl F w0 U0 U1 (w3 U U1) (k:=k) (σ:=σ) Sk (by rw [e₁,e₂]; exact n) ?_)
    intro i hi
    unfold val; rw [e₁,e₂]
    refine ⟨(h i hi).1,(h i hi).2.1,?_⟩
    intro z zk zS
    rcases all z zk with rfl|rfl|rfl
    · exact absurd rfl zS
    · rw [e₃]; exact (h i hi).2.2.1
    · rw [e₄]; exact (h i hi).2.2.2
  have downP (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k p (ρ a₀) (ρ u₀))
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ η*w) (h : ∀ i, i=0 ∨ i=1 →
        main k (E i) w k + gift k (E i) w (ρ a₀) ≤ main k (E i) w p + gift k (E i) w (ρ u₀) + U ∧
        main k (E i) w p + gift k (E i) w (ρ u₀) + 9/10*U ≤ main k (E i) w k + gift k (E i) w (ρ a₀) ∧
        main k (E i) w S + gift k (E i) w (ρ s₀) + 1/10*U ≤ main k (E i) w p + gift k (E i) w (ρ u₀) ∧
        main k (E i) w q + gift k (E i) w (ρ v₀) + 1/10*U ≤ main k (E i) w p + gift k (E i) w (ρ u₀)) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tieDown copies e0 e1 dl F w0 U0 U1 (w3 U U1) (k:=k) (σ:=σ) kp (by rw [e₁,e₃]; exact n) ?_)
    intro i hi
    unfold val; rw [e₁,e₃]
    refine ⟨(h i hi).1,(h i hi).2.1,?_⟩
    intro z zk zS
    rcases all z zk with rfl|rfl|rfl
    · rw [e₂]; exact (h i hi).2.2.1
    · exact absurd rfl zS
    · rw [e₄]; exact (h i hi).2.2.2
  have two : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → ∀ i, i=0 ∨ i=1 → P i := by
    rintro P a b i (rfl|rfl); exacts [a,b]
  have s₁ := so 0 1 (by decide)
  have s₂ := so 1 2 (by decide)
  have s₃ := so 2 3 (by decide)
  have big := rng (ρ 0)
  have low := rng (ρ 3)
  set b : Fin 4 → K := fun i => gift k (E 0) w (ρ i) with hb
  set c : Fin 4 → K := fun i => gift k (E 1) w (ρ i) with hc
  refine core b c (η*w) (main k (E 0) w p - main k (E 0) w S) (main k (E 0) w q - main k (E 0) w S)
    (main k (E 1) w S - main k (E 1) w k) (main k (E 1) w p - main k (E 1) w k)
    (main k (E 1) w q - main k (E 1) w k) ew0 (by linarith only [mp]) (by linarith only [mq]) s₁ s₂ s₃
    (by simp only [hb]; linarith [big.2,low.1]) ?_ ?_ ?_ ?_ ?_
  · intro a s u v g U U0 U1 h₁ h₂ h₃
    simp only [hb,hc] at h₁ h₂ h₃ ⊢
    obtain ⟨x,y,z⟩ := up 0 1 (.inl ⟨rfl,rfl⟩) a s u v g U U0 U1 (by linarith only [mk0, h₁]) (by linarith only [mk0, h₂]) (by linarith only [mk0, h₃])
    exact ⟨by linarith only [x],by linarith only [y],by linarith only [z]⟩
  · intro a s u v g U U0 U1 h₁ h₂ h₃
    simp only [hb,hc] at h₁ h₂ h₃ ⊢
    obtain ⟨x,y,z⟩ := up 1 0 (.inr ⟨rfl,rfl⟩) a s u v g U U0 U1 (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])
    exact ⟨by linarith only [mk0, x],by linarith only [mk0, y],by linarith only [mk0, z]⟩
  · intro a s u v g U U0 U1 h₁ h₂ h₃
    simp only [hb,hc] at h₁ h₂ h₃ ⊢
    obtain ⟨x,y,z⟩ := dn 0 1 (.inl ⟨rfl,rfl⟩) a s u v g U U0 U1 (by linarith only [mk0, h₁]) (by linarith only [mk0, h₂]) (by linarith only [mk0, h₃])
    exact ⟨by linarith only [x],by linarith only [y],by linarith only [z]⟩
  · intro a s u v g U U0 U1 h₁ h₂ h₃
    simp only [hb,hc] at h₁ h₂ h₃ ⊢
    obtain ⟨x,y,z⟩ := dn 1 0 (.inr ⟨rfl,rfl⟩) a s u v g U U0 U1 (by linarith only [h₁]) (by linarith only [h₂]) (by linarith only [h₃])
    exact ⟨by linarith only [mk0, x],by linarith only [mk0, y],by linarith only [mk0, z]⟩
  have S_tie (a s u v : Fin 4) (g : D4 a s u v) (n : Near k S (ρ a) (ρ s)) (as : b a ≤ b s) :
      ¬ (2*(main k (E 0) w p - main k (E 0) w S + b u) ≤ b a+b s ∧
        2*(main k (E 0) w q - main k (E 0) w S + b v) ≤ b a+b s ∧
        2*(main k (E 1) w p - main k (E 1) w k + c u) ≤ c a+(main k (E 1) w S - main k (E 1) w k+c s) ∧
        2*(main k (E 1) w q - main k (E 1) w k + c v) ≤ c a+(main k (E 1) w S - main k (E 1) w k+c s)) := by
    rintro ⟨h₁,h₂,h₃,h₄⟩
    have x := rng (ρ a)
    have y := rng (ρ s)
    simp only [hb,hc] at h₁ h₂ h₃ h₄ as
    refine tieS a s u v g n (two ⟨by linarith only [mk0, h₁],by linarith only [mk0, h₂]⟩ ⟨by linarith only [h₃],by linarith only [h₄]⟩) (by linarith only [mk0, as])
      (by linarith [x.1,x.2,y.1,y.2])
  have S_down (a s u v : Fin 4) (g : D4 a s u v) (n : Near k S (ρ a) (ρ s)) :
      ∀ U, 0 ≤ U → U ≤ η*w → ¬ ((b a ≤ b s+U ∧ b s+9/10*U ≤ b a ∧
        main k (E 0) w p - main k (E 0) w S+b u+1/10*U ≤ b s ∧
        main k (E 0) w q - main k (E 0) w S+b v+1/10*U ≤ b s) ∧
        (c a ≤ main k (E 1) w S - main k (E 1) w k+c s+U ∧
        main k (E 1) w S - main k (E 1) w k+c s+9/10*U ≤ c a ∧
        main k (E 1) w p - main k (E 1) w k+c u+1/10*U ≤ main k (E 1) w S - main k (E 1) w k+c s ∧
        main k (E 1) w q - main k (E 1) w k+c v+1/10*U ≤ main k (E 1) w S - main k (E 1) w k+c s)) := by
    rintro U U0 U1 ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩
    simp only [hb,hc] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact downS a s u v g n U U0 U1 (two ⟨by linarith only [mk0, h₁],by linarith only [mk0, h₂],by linarith only [h₃],by linarith only [h₄]⟩
      ⟨by linarith only [h₅],by linarith only [h₆],by linarith only [h₇],by linarith only [h₈]⟩)
  have near (y a b : Fin 4) (h : b = 3 ∨ a.val+1 = b.val ∨ b.val+1 = a.val) : Near k y a b := .inr h
  by_cases one : S = next k ∨ (ρ 0 = 3 ∨ (ρ 1).val+1 = (ρ 0).val ∨ (ρ 0).val+1 = (ρ 1).val)
  · left
    exact S_tie 1 0 2 3 (by simp [D4]) (by rcases one with h|h; exacts [.inl h,near _ _ _ h]) s₁
  right
  rw [not_or] at one
  have pn : p = next k := by rcases N with h|h; exacts [absurd h one.1,h]
  refine ⟨?_,?_,?_⟩
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    have x := rng (ρ 1)
    simp only [hb,hc] at h₁ h₂ h₃ h₄ h₅
    exact tieP 1 2 0 3 (by simp [D4]) (.inl pn) (two ⟨by linarith only [mk0, h₂],by linarith only [mk0, h₃]⟩ ⟨by linarith only [h₄],by linarith only [h₅]⟩)
      (by linarith only [mk0, h₁]) (by linarith [x.1,big.2])
  · rintro U U0 U1 ⟨⟨h₁,h₂,h₃,h₄⟩,h₅,h₆,h₇,h₈⟩
    simp only [hb,hc] at h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    exact downP 1 2 0 3 (by simp [D4]) (.inl pn) U U0 U1
      (two ⟨by linarith only [mk0, h₁],by linarith only [mk0, h₂],by linarith only [h₃],by linarith only [h₄]⟩
      ⟨by linarith only [h₅],by linarith only [h₆],by linarith only [h₇],by linarith only [h₈]⟩)
  rcases places (ρ 0) (ρ 1) (ρ 2) (ρ 3) (dist (by simp [D4])) with (h|h)|⟨h,h'⟩
  · exact absurd h one.2
  · left; exact S_tie 2 0 1 3 (by simp [D4]) (near _ _ _ h) (s₂.trans s₁)
  right
  refine ⟨S_tie 3 0 1 2 (by simp [D4]) (near _ _ _ h) ((s₃.trans s₂).trans s₁),?_⟩
  rcases h' with h'|⟨h₂,h₁⟩
  · left; exact S_down 0 1 2 3 (by simp [D4]) (near _ _ _ (.inl h'))
  right
  refine ⟨S_down 0 2 1 3 (by simp [D4]) (near _ _ _ (.inl h₂)),?_⟩
  exact S_tie 2 1 0 3 (by simp [D4]) (near _ _ _ h₁) s₂

lemma solveReg (d0 : 0 < δ) {S : Fin 4} (Sk : S ≠ k) (mk : qu (E 0) S ≤ qu (E 0) k)
    (mS : ∀ j, j ≠ k → qu (E 0) j ≤ qu (E 0) S) (small : 32*(qu (E 0) k - qu (E 0) S) ≤ δ) :
    Solved (fun i => ⇑(E i)) := by
  have F0 := (F 0 (.inl rfl)).loc e1
  have lead : 0 ≤ qu (E 0) k - qu (E 0) S := by linarith only [mk]
  suffices ∃ w : K, 0 ≤ w ∧ 64*w ≤ δ ∧ rest k (E 0) w = qu (E 0) S by
    obtain ⟨w,w0,w1,cut⟩ := this
    exact common copies e0 e1 dl F Sk mS w0 w1 cut
  have bump (x : K) (x0 : lo k δ ≤ x) (x1 : x+δ/16 ≤ hi k δ) : ∃ w, 0 ≤ w ∧ 64*w ≤ δ ∧
      E 0 (x+4*w) = E 0 x + (qu (E 0) k - qu (E 0) S) := by
    obtain ⟨y,hy⟩ := (E 0).surjective (E 0 x + (qu (E 0) k - qu (E 0) S))
    have xy : x ≤ y := (E 0).le_iff_le.mp (by rw [hy]; linarith only [lead])
    have g := F0 x (x+δ/16) x0 (by linarith only [mk, small]) x1
    have yx : y ≤ x+δ/16 := (E 0).le_iff_le.mp (by rw [hy]; linarith [g.1])
    refine ⟨(y-x)/4,by linarith only [xy],by linarith only [yx],?_⟩
    rw [show x+4*((y-x)/4) = y by ring]; exact hy
  have drop (x0 : lo k δ ≤ 1-δ/16) (x1 : 1 ≤ hi k δ) : ∃ w, 0 ≤ w ∧ 64*w ≤ δ ∧
      E 0 (1-4*w) = E 0 1 - (qu (E 0) k - qu (E 0) S) := by
    obtain ⟨y,hy⟩ := (E 0).surjective (E 0 1 - (qu (E 0) k - qu (E 0) S))
    have xy : y ≤ 1 := (E 0).le_iff_le.mp (by rw [hy]; linarith only [lead])
    have g := F0 (1-δ/16) 1 x0 (by linarith only [mk, small]) x1
    have yx : 1-δ/16 ≤ y := (E 0).le_iff_le.mp (by rw [hy]; linarith [g.1])
    refine ⟨(1-y)/4,by linarith only [xy],by linarith only [yx],?_⟩
    rw [show 1-4*((1-y)/4) = y by ring]; exact hy
  clear mk mS small
  fin_cases k
  · obtain ⟨w,w0,w1,h⟩ := bump 0 (by simp [lo]) (by simp [hi]; linarith only [d0])
    refine ⟨w,w0,w1,?_⟩
    rw [zero_add] at h
    simp only [rest,Fin.zero_eta] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := bump (1/4) (by simp [lo]) (by simp [hi]; linarith only [d0])
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.mk_one] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := bump (1/2) (by simp [lo]) (by simp [hi]; linarith only [d0])
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.reduceFinMk] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := drop (by simp [lo]; linarith only [d0]) (by simp [hi])
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.reduceFinMk] at h ⊢; rw [h]; simp only [qu]; ring
end assembly
end
end CakeSmooth

namespace CakeSmooth
open CakeBack CakeThin CakeSign CakeRivals CakeSlideTest CakeNear
open Finset hiding val mk
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

lemma quarter (F : Fin 4 → K → K) (i j : Fin 4) : scores F i j = qu (F i) j := by
  unfold scores marks
  fin_cases j <;> norm_num [qu]

/-- without a division, every rival has an infinitesimal lead for the common favorite -/
lemma leadTiny {E : Fin 4 → K ≃o K} (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
    (fix : ∀ i, E i 0 = 0 ∧ E i 1 = 1) (bad : ¬ Solved (fun i => ⇑(E i))) {k : Fin 4}
    (top : ∀ i, i=0 ∨ i=1 → ∀ j, j ≠ k → qu (E i) j < qu (E i) k) (m : ℕ) (hm : 0 < m) :
    ∃ j, j ≠ k ∧ (m:K)*(qu (E 0) k - qu (E 0) j) < 1 := by
  let a : Fin 4 := (0 : Fin 2).succ.succ
  let F (i : Fin 4) := ⇑(E i)
  let G (i : Fin 4) (x : K) := F i (max 0 (min 1 x))
  have g (i) : Monotone (F i) ∧ F i 0 = 0 ∧ F i 1 = 1 := ⟨(E i).monotone,fix i⟩
  have same (i : Fin 4) (x) (l : 0 ≤ x) (r : x ≤ 1) : G i x = F i x := by
    unfold G
    rw [min_eq_right r,max_eq_right l]
  have valid : Valid G := by
    intro i
    refine ⟨fun _ _ h => (g i).1 (max_le_max le_rfl (min_le_min le_rfl h)),
      (same i 0 le_rfl zero_le_one).trans (g i).2.1,
      (same i 1 zero_le_one le_rfl).trans (g i).2.2,?_,?_⟩
    · intro x
      exact ⟨(g i).2.1.symm.trans_le ((g i).1 (le_max_left _ _)),
        ((g i).1 (max_le zero_le_one (min_le_left _ _))).trans_eq (g i).2.2⟩
    intro x h e
    obtain ⟨y,hy⟩ := (E i).surjective x
    have l : 0 ≤ y := (E i).le_iff_le.mp (by rw [(fix i).1,hy]; exact h)
    have r : y ≤ 1 := (E i).le_iff_le.mp (by rw [(fix i).2,hy]; exact e)
    exact ⟨y,l,r,(same i y l r).trans hy⟩
  have sameG (j : Fin 2) : G j.succ.succ = G a := by
    funext x; simp only [G,F,a,copies]
  have sq (i j : Fin 4) : scores G i j = qu (E i) j := by
    rw [quarter]
    fin_cases j <;> simp only [qu,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;>
      rw [same i _ (by norm_num) (by norm_num),same i _ (by norm_num) (by norm_num)]
  have equal (i j) : scores G a i = scores G a j := by
    rw [sq,sq]
    have e : ⇑(E a) = id := by rw [show E a = OrderIso.refl K from copies 0]; rfl
    rw [e]
    fin_cases i <;> fin_cases j <;> simp only [qu,id] <;> norm_num
  have fail : ¬ Solved G := by
    rintro ⟨m,t,o,z,u,inc,cnt,ef⟩
    apply bad
    have lo (j) (hj : j ≤ m) : 0 ≤ t j := by
      induction j with
      | zero => exact z.ge
      | succ j ih => exact (ih (by omega)).trans (inc j hj)
    have hi (j) (hj : j ≤ m) : t j ≤ 1 := by
      induction hj using Nat.decreasingInduction with
      | self => exact u.le
      | of_succ j h ih => exact (inc j h).trans ih
    refine ⟨m,t,o,z,u,inc,cnt,?_⟩
    intro i j
    have e (r : Fin m) : G i (t (r.val+1)) - G i (t r.val) =
        F i (t (r.val+1)) - F i (t r.val) := by
      rw [same i _ (lo _ r.isLt) (hi _ r.isLt),same i _ (lo _ r.isLt.le) (hi _ r.isLt.le)]
    simpa only [e] using ef i j
  have T := necessary (n:=2) (by decide) a valid sameG equal fail (H := k) (by
    intro i hi j jk; rw [sq,sq]; exact top i hi j jk)
  obtain ⟨j,jk,h⟩ := T 0 (.inl rfl) m hm
  rw [sq,sq] at h
  exact ⟨j,jk,h⟩

lemma unscale {F G : Fin 4 → K → K} (c : Fin 4 → K) (c0 : ∀ i, 0 < c i)
    (e : ∀ i x, G i x = c i * F i x) (h : Solved G) : Solved F := by
  obtain ⟨m,t,o,z,u,inc,cnt,ef⟩ := h
  refine ⟨m,t,o,z,u,inc,cnt,?_⟩
  intro i j
  have s (j : Fin 4) : (∑ l : Fin m, if o l = j then G i (t (l.val+1)) - G i (t l.val) else 0) =
      c i * ∑ l : Fin m, if o l = j then F i (t (l.val+1)) - F i (t l.val) else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [e,e]; ring
    simp
  have h := ef i j
  rw [s,s] at h
  exact le_of_mul_le_mul_left h (c0 i)

lemma window (k : Fin 4) {δ : K} (d0 : 0 < δ) (d1 : 4*δ ≤ 1) :
    0 ≤ lo k δ ∧ hi k δ = lo k δ + δ ∧ hi k δ ≤ 1 := by
  fin_cases k <;> simp only [lo,hi,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val] <;>
    refine ⟨?_,?_,?_⟩ <;> first | trivial | linarith only [d1]

/-- the comparison on short windows, for an automorphism with density ratio at most `M` -/
structure Smooth (M m : ℕ) (E : K ≃o K) : Prop where
  fix : E 0 = 0 ∧ E 1 = 1
  ratio : ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 → y-x ≤ M*(E y - E x) ∧ E y - E x ≤ M*(y-x)
  even : ∀ a x y u v : K, 0 ≤ a → a ≤ x → x ≤ y → y ≤ a+1/m → y ≤ 1 → a ≤ u → u ≤ v → v ≤ a+1/m → v ≤ 1 →
    1000*(M:K)^2*((E y - E x)*(v-u)) ≤ (1000*(M:K)^2+1)*((E v - E u)*(y-x))

lemma Smooth.pos {M m : ℕ} {E : K ≃o K} (S : Smooth M m E) : (1:K) ≤ M := by
  have h := (S.ratio 0 1 le_rfl zero_le_one le_rfl).1
  rw [S.fix.1,S.fix.2] at h; linarith only [h]

lemma Smooth.scale {M m : ℕ} (hm : 0 < m) {E : K ≃o K} (S : Smooth M m E) (k : Fin 4) :
    ∃ c : K, 0 < c ∧ c ≤ M ∧ ∃ E' : K ≃o K, (∀ x, E' x = c * E x) ∧
      Reg k (1/(4*(m:K))) (1/(M:K)^2) E' := by
  have m0 : (0:K) < m := by exact_mod_cast hm
  have m1 : (1:K) ≤ m := by exact_mod_cast hm
  have M1 := S.pos
  have M0 : (0:K) < M := by linarith only [M1]
  obtain ⟨δ,hδ⟩ : ∃ δ : K, δ = 1/(4*(m:K)) := ⟨_,rfl⟩
  have d0 : 0 < δ := by rw [hδ]; positivity
  have dm : 4*δ = 1/m := by rw [hδ]; field_simp
  have d1 : 4*δ ≤ 1 := by rw [dm,div_le_one m0]; exact m1
  rw [←hδ]
  obtain ⟨w0,w1,w2⟩ := window k d0 d1
  obtain ⟨P,hP⟩ : ∃ P, P = E (hi k δ) - E (lo k δ) := ⟨_,rfl⟩
  have r := S.ratio _ _ w0 (by linarith only [d0, w1] : lo k δ ≤ hi k δ) w2
  rw [←hP,show hi k δ - lo k δ = δ by linarith only [w1]] at r
  have P0 : 0 < P := by
    by_contra h
    have := mul_nonneg M0.le (neg_nonneg.mpr (not_lt.mp h))
    linarith [r.1]
  have c0 : 0 < δ/P := div_pos d0 P0
  refine ⟨δ/P,c0,by rw [div_le_iff₀ P0]; exact r.1,E.trans (OrderIso.mulLeft₀ (δ/P) c0),fun x => rfl,?_⟩
  have ap (x : K) : (E.trans (OrderIso.mulLeft₀ (δ/P) c0)) x = δ/P * E x := rfl
  constructor
  · intro u v hu uv hv
    rw [ap,ap,←mul_sub]
    have a := S.even (lo k δ) u v (lo k δ) (hi k δ) w0 hu uv (by linarith only [d0, dm, w1, hv]) (by linarith only [w2, hv]) le_rfl
      (by linarith only [d0, w1]) (by linarith only [d0, dm, w1]) w2
    have b := S.even (lo k δ) (lo k δ) (hi k δ) u v w0 le_rfl (by linarith only [d0, w1]) (by linarith only [d0, dm, w1]) w2 hu uv
      (by linarith only [d0, dm, w1, hv]) (by linarith only [w2, hv])
    rw [←hP,show hi k δ - lo k δ = δ by linarith only [w1]] at a b
    obtain ⟨X,hX⟩ : ∃ X, X = δ/P*(E v - E u) := ⟨_,rfl⟩
    have eX : (E v - E u)*δ = X*P := by rw [hX]; field_simp
    rw [eX] at a b
    rw [←hX]
    obtain ⟨N,hN⟩ : ∃ N : K, N = 1000*(M:K)^2 := ⟨_,rfl⟩
    rw [←hN] at a b
    have N0 : 0 < N := by rw [hN]; positivity
    have a' : N*X ≤ (N+1)*(v-u) := le_of_mul_le_mul_right (by linarith only [a]) P0
    have b' : N*(v-u) ≤ (N+1)*X := le_of_mul_le_mul_right (by linarith only [b]) P0
    have e : 1/(M:K)^2/1000 = 1/N := by rw [hN]; field_simp
    rw [e]
    have z : N*(1/N) = 1 := by field_simp
    constructor
    · refine le_of_mul_le_mul_left ?_ N0
      have : N*((1-1/N)*(v-u)) = N*(v-u) - (v-u) := by
        calc _ = N*(v-u) - (N*(1/N))*(v-u) := by ring
          _ = _ := by rw [z]; ring
      rw [this]
      rcases le_total X (v-u) with h|h
      · linarith only [b', h]
      linarith [mul_le_mul_of_nonneg_left h N0.le]
    refine le_of_mul_le_mul_left ?_ N0
    have : N*((1+1/N)*(v-u)) = N*(v-u) + (v-u) := by
      calc _ = N*(v-u) + (N*(1/N))*(v-u) := by ring
        _ = _ := by rw [z]; ring
    rw [this]; linarith only [a']
  intro u v hu uv hv
  rw [ap,ap,←mul_sub]
  have q := (S.ratio u v hu uv hv).1
  have c1 : 1/(M:K) ≤ δ/P := by
    rw [div_le_div_iff₀ M0 P0]; linarith [r.2]
  have q' : (v-u)/M ≤ E v - E u := by rw [div_le_iff₀ M0]; linarith only [q]
  calc 1/(M:K)^2*(v-u) = 1/(M:K)*((v-u)/M) := by field_simp
    _ ≤ δ/P*(E v - E u) := mul_le_mul c1 q' (div_nonneg (by linarith only [uv]) M0.le) c0.le

lemma smooth_solved {M m : ℕ} (hm : 0 < m) {B C : K ≃o K} (sB : Smooth M m B) (sC : Smooth M m C) :
    Solved (fun i => ⇑((![B,C,OrderIso.refl K,OrderIso.refl K] : Fin 4 → K ≃o K) i)) := by
  by_contra bad
  let E : Fin 4 → K ≃o K := ![B,C,OrderIso.refl K,OrderIso.refl K]
  change ¬ Solved (fun i => ⇑(E i)) at bad
  have copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K := by intro j; fin_cases j <;> rfl
  have fix : ∀ i, E i 0 = 0 ∧ E i 1 = 1 := by
    intro i; fin_cases i
    · exact sB.fix
    · exact sC.fix
    · exact ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  obtain ⟨k,-,mk⟩ := (univ : Finset (Fin 4)).exists_max_image (qu (E 0)) ⟨0,mem_univ _⟩
  have zero (f : K → K) (j : Fin 4) : CakeNear.val k 0 (Equiv.refl _) f j = qu f j := by
    unfold CakeNear.val main
    fin_cases k <;> fin_cases j <;> simp [gift,rest,qu]
  have top1 : ∀ j, j ≠ k → qu (E 1) j < qu (E 1) k := by
    intro j jk
    by_contra h
    refine bad (assign (w := 0) (σ := Equiv.refl _) (k := k) copies le_rfl (by norm_num) (.inl ⟨rfl,rfl⟩) ?_ ⟨j,jk,?_⟩)
    · intro j _; rw [zero,zero]; exact mk j (mem_univ _)
    rw [zero,zero]; exact not_lt.mp h
  obtain ⟨S,Sk,mS⟩ := (univ.filter fun j : Fin 4 => j ≠ k).exists_max_image (qu (E 0)) (by
    have : ∀ k : Fin 4, ∃ j, j ≠ k := by decide
    obtain ⟨j,h⟩ := this k; exact ⟨j,by simpa using h⟩)
  simp only [mem_filter,mem_univ,true_and] at Sk mS
  have m0 : (0:K) < m := by exact_mod_cast hm
  have m1 : (1:K) ≤ m := by exact_mod_cast hm
  have M1 := sB.pos
  have Mn : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h|h
    · rw [h] at M1; norm_num at M1
    exact h
  have tiny : ((128*m*M : ℕ):K)*(qu (E 0) k - qu (E 0) S) ≤ 1 := by
    have le := mk S (mem_univ _)
    rcases le.eq_or_lt with h|h
    · rw [h]; simp
    obtain ⟨j,jk,t⟩ := leadTiny copies fix bad (k := k) (by
      rintro i (rfl|rfl) j jk
      · exact (mS j jk).trans_lt h
      exact top1 j jk) (128*m*M) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) t.le
    linarith [mS j jk]
  obtain ⟨b,b0,b1,B',eB,rB⟩ := sB.scale hm k
  obtain ⟨c,c0,-,C',eC,rC⟩ := sC.scale hm k
  let E' : Fin 4 → K ≃o K := ![B',C',OrderIso.refl K,OrderIso.refl K]
  have e2 : (1:K) ≤ (M:K)^2 := one_le_pow₀ M1
  have M0 : (0:K) < M := by linarith only [b0, b1]
  have qs (j) : qu (E' 0) j = b * qu (E 0) j := by
    change qu B' j = b * qu B j
    fin_cases j <;> simp only [qu,eB] <;> ring
  refine bad (unscale (c := ![b,c,1,1]) ?_ ?_ (solveReg (E := E') (k := k) (S := S) (δ := 1/(4*(m:K))) (η := 1/(M:K)^2)
    ?_ (by positivity) ?_ ?_ ?_ (by positivity) Sk ?_ ?_ ?_))
  · intro i; fin_cases i
    exacts [b0,c0,one_pos,one_pos]
  · intro i x; fin_cases i
    · exact eB x
    · exact eC x
    · exact (one_mul _).symm
    exact (one_mul _).symm
  · intro j; fin_cases j <;> rfl
  · rw [div_le_one (by positivity)]; exact e2
  · rw [div_le_one (by positivity)]; linarith only [m1]
  · rintro i (rfl|rfl)
    exacts [rB,rC]
  · rw [qs,qs]; exact mul_le_mul_of_nonneg_left (mk S (mem_univ _)) b0.le
  · intro j jk; rw [qs,qs]; exact mul_le_mul_of_nonneg_left (mS j jk) b0.le
  rw [qs,qs,le_div_iff₀ (by positivity)]
  have l0 : 0 ≤ qu (E 0) k - qu (E 0) S := by linarith [mk S (mem_univ _)]
  have := mul_le_mul_of_nonneg_right b1 l0
  have := mul_le_mul_of_nonneg_right this m0.le
  push_cast at tiny
  linarith only [this, tiny]
end
end CakeSmooth

theorem cake_four_regular_field_allocation
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C : K ≃o K) (M m : ℕ) (hm : 0 < m)
    (fix : ∀ E : K ≃o K, E = B ∨ E = C → E 0 = 0 ∧ E 1 = 1)
    (ratio : ∀ E : K ≃o K, E = B ∨ E = C → ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
      y-x ≤ M*(E y - E x) ∧ E y - E x ≤ M*(y-x))
    (even : ∀ E : K ≃o K, E = B ∨ E = C → ∀ a x y u v : K, 0 ≤ a →
      a ≤ x → x ≤ y → y ≤ a+1/m → y ≤ 1 → a ≤ u → u ≤ v → v ≤ a+1/m → v ≤ 1 →
      1000*(M:K)^2*((E y - E x)*(v-u)) ≤ (1000*(M:K)^2+1)*((E v - E u)*(y-x))) :
    let F : Fin 4 → K → K := ![⇑B,⇑C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then F i (x (r.val+1)) - F i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then F i (x (r.val+1)) - F i (x r.val) else 0 := by
  intro F
  have h := CakeSmooth.smooth_solved (M := M) hm
    ⟨fix B (.inl rfl),ratio B (.inl rfl),even B (.inl rfl)⟩
    ⟨fix C (.inr rfl),ratio C (.inr rfl),even C (.inr rfl)⟩
  have e : (fun i => ⇑((![B,C,OrderIso.refl K,OrderIso.refl K] : Fin 4 → K ≃o K) i)) = F := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h
