import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeFourSlideCriterion
import AFTD.Kb.GameTheoryEconomics.CakeFourGiftExchangeArithmetic
import AFTD.Kb.GameTheoryEconomics.CakeFourGiftPriceBounds
import AFTD.Kb.GameTheoryEconomics.CakeTwoIntervalsOrderedFieldCriterion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoStockMarginQueryBound
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.CakeTwoRivalsShortAwardCriterion

/-!
# cake_four_near_uniform_field_allocation

Topic: fair_division   Node: c3ad69aebb67

Provenance: helper lemma. OP-4191, IN-2741, session 10 (December 26). The case of cake_four_one_pair_query_bound in which both rivals are close to the repeated valuation. See state/campaigns/bounded_envy_free_two_intervals/session10b.md.

Let K be a linearly ordered field and let B,C be order automorphisms of K such that, for E=B and E=C and all x<=y in K with 0<=x and y<=1, the increment E(y)-E(x) lies between 999/1000 (y-x) and 1001/1000 (y-x). Consider four rows numbered from 0: row 0 values an interval [x,y] at B(y)-B(x), row 1 values it at C(y)-C(x), and rows 2 and 3 value it at y-x. Then there are a natural number k, points x(0)=0,...,x(k)=1 of K, weakly increasing, and an assignment of the k consecutive intervals [x(j),x(j+1)] to the four labels, at most two intervals per label, such that every row i values the total of the intervals labelled i at least as much as the total of the intervals of any label j. No hypothesis is made on B(0), B(1), C(0), C(1), and the field need not be Archimedean.
-/

namespace CakeNear
open CakeBack CakeThin CakeSign CakeRivals CakeSlideTest Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- marks of the eight cells: the favorite quarter `k` is cut into four gifts of length `w` and a rest -/
def mk (k : Fin 4) (w : K) : ℕ → K := match k with
  | 0 => fun | 0 => 0 | 1 => w | 2 => 2*w | 3 => 3*w | 4 => 4*w | 5 => 1/4 | 6 => 1/2 | 7 => 3/4 | _ => 1
  | 1 => fun | 0 => 0 | 1 => 1/4 | 2 => 1/4+w | 3 => 1/4+2*w | 4 => 1/4+3*w | 5 => 1/4+4*w | 6 => 1/2 | 7 => 3/4 | _ => 1
  | 2 => fun | 0 => 0 | 1 => 1/4 | 2 => 1/2 | 3 => 1/2+w | 4 => 1/2+2*w | 5 => 1/2+3*w | 6 => 1/2+4*w | 7 => 3/4 | _ => 1
  | 3 => fun | 0 => 0 | 1 => 1/4 | 2 => 1/2 | 3 => 3/4 | 4 => 1-4*w | 5 => 1-3*w | 6 => 1-2*w | 7 => 1-w | _ => 1

/-- award `j` consists of quarter `j` (the rest of the quarter if `j = k`) and gift `σ j` -/
def own (k : Fin 4) (σ : Equiv.Perm (Fin 4)) : Fin 8 → Fin 4 := match k with
  | 0 => ![σ.symm 0,σ.symm 1,σ.symm 2,σ.symm 3,0,1,2,3]
  | 1 => ![0,σ.symm 0,σ.symm 1,σ.symm 2,σ.symm 3,1,2,3]
  | 2 => ![0,1,σ.symm 0,σ.symm 1,σ.symm 2,σ.symm 3,2,3]
  | 3 => ![0,1,2,3,σ.symm 3,σ.symm 2,σ.symm 1,σ.symm 0]

def next (k : Fin 4) : Fin 4 := ![1,2,3,2] k

def qu (f : K → K) (j : Fin 4) : K := match j with
  | 0 => f (1/4) - f 0 | 1 => f (1/2) - f (1/4) | 2 => f (3/4) - f (1/2) | 3 => f 1 - f (3/4)

def rest (k : Fin 4) (f : K → K) (w : K) : K := match k with
  | 0 => f (1/4) - f (4*w) | 1 => f (1/2) - f (1/4+4*w)
  | 2 => f (3/4) - f (1/2+4*w) | 3 => f (1-4*w) - f (3/4)

def gift (k : Fin 4) (f : K → K) (w : K) (i : Fin 4) : K := match k with
  | 0 => ![f w - f 0,f (2*w) - f w,f (3*w) - f (2*w),f (4*w) - f (3*w)] i
  | 1 => ![f (1/4+w) - f (1/4),f (1/4+2*w) - f (1/4+w),f (1/4+3*w) - f (1/4+2*w),f (1/4+4*w) - f (1/4+3*w)] i
  | 2 => ![f (1/2+w) - f (1/2),f (1/2+2*w) - f (1/2+w),f (1/2+3*w) - f (1/2+2*w),f (1/2+4*w) - f (1/2+3*w)] i
  | 3 => ![f 1 - f (1-w),f (1-w) - f (1-2*w),f (1-2*w) - f (1-3*w),f (1-3*w) - f (1-4*w)] i

def main (k : Fin 4) (f : K → K) (w : K) (j : Fin 4) : K := if j = k then rest k f w else qu f j

lemma pay_eq (k : Fin 4) (w : K) (σ : Equiv.Perm (Fin 4)) (f : K → K) (j : Fin 4) :
    pay (n:=2) (mk k w) (own k σ) f j = main k f w j + gift k f w (σ j) := by
  have h (i : Fin 4) : (σ.symm i = j) = (i = σ j) := propext (Equiv.symm_apply_eq σ)
  unfold pay
  rw [Fin.sum_univ_eight]
  fin_cases k <;> simp [mk,own,h,gift,main,rest,qu] <;>
    generalize σ j = g <;> fin_cases j <;> fin_cases g <;> simp <;> ring

lemma legal (k : Fin 4) {w : K} (w0 : 0 ≤ w) (w1 : 16*w ≤ 1) (σ : Equiv.Perm (Fin 4)) :
    Legal (mk k w) (own k σ) := by
  refine ⟨by fin_cases k <;> simp [mk],by fin_cases k <;> simp [mk],?_,?_⟩
  · intro l hl
    fin_cases k <;> interval_cases l <;> simp only [mk] <;> linarith only [w0, w1]
  intro j
  have h (i : Fin 4) : (σ.symm i = j) = (i = σ j) := propext (Equiv.symm_apply_eq σ)
  rw [card_filter,Fin.sum_univ_eight]
  fin_cases k <;> simp [own,h] <;> generalize σ j = g <;> fin_cases j <;> fin_cases g <;> simp

/-- the short award with gift `a` and award `y` with gift `b` share a mark -/
def Near (k y a b : Fin 4) : Prop := y = next k ∨ b = 3 ∨ a.val+1 = b.val ∨ b.val+1 = a.val

/-- a shared mark, with the cell of `y` to the left (`true`) or to the right -/
lemma shared (k : Fin 4) (w : K) (σ : Equiv.Perm (Fin 4)) {y : Fin 4} (yk : y ≠ k)
    (h : Near k y (σ k) (σ y)) : ∃ (m : ℕ) (hm : m+1 < 8),
      ((own k σ ⟨m,by omega⟩ = y ∧ own k σ ⟨m+1,hm⟩ = k) ∧
        (mk k w (m+1) - mk k w m = w ∨ mk k w (m+1) - mk k w m = 1/4)) ∨
      ((own k σ ⟨m,by omega⟩ = k ∧ own k σ ⟨m+1,hm⟩ = y) ∧
        (mk k w (m+2) - mk k w (m+1) = w ∨ mk k w (m+2) - mk k w (m+1) = 1/4)) := by
  have hk : σ.symm (σ k) = k := σ.symm_apply_apply k
  have hy : σ.symm (σ y) = y := σ.symm_apply_apply y
  have ne : σ k ≠ σ y := σ.injective.ne yk.symm
  generalize σ k = a at *
  generalize σ y = b at *
  unfold Near at h
  rcases h with h|h|h|h
  · subst h
    fin_cases k
    · exact ⟨4,by decide,.inr ⟨⟨rfl,rfl⟩,.inr (by simp only [mk]; norm_num)⟩⟩
    · exact ⟨5,by decide,.inr ⟨⟨rfl,rfl⟩,.inr (by simp only [mk]; norm_num)⟩⟩
    · exact ⟨6,by decide,.inr ⟨⟨rfl,rfl⟩,.inr (by simp only [mk]; norm_num)⟩⟩
    · exact ⟨2,by decide,.inl ⟨⟨rfl,rfl⟩,.inr (by simp only [mk]; norm_num)⟩⟩
  · subst h
    fin_cases k
    · exact ⟨3,by decide,.inl ⟨⟨by simpa [own] using hy,rfl⟩,.inl (by simp only [mk]; ring)⟩⟩
    · exact ⟨4,by decide,.inl ⟨⟨by simpa [own] using hy,rfl⟩,.inl (by simp only [mk]; ring)⟩⟩
    · exact ⟨5,by decide,.inl ⟨⟨by simpa [own] using hy,rfl⟩,.inl (by simp only [mk]; ring)⟩⟩
    · exact ⟨3,by decide,.inr ⟨⟨rfl,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
  all_goals
    fin_cases a <;> fin_cases b <;> simp at h
    all_goals
      fin_cases k
      all_goals first
        | exact ⟨0,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨1,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨2,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨3,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨4,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨5,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨6,by decide,.inr ⟨⟨by simpa [own] using hk,by simpa [own] using hy⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨0,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨1,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨2,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨3,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨4,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨5,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩
        | exact ⟨6,by decide,.inl ⟨⟨by simpa [own] using hy,by simpa [own] using hk⟩,.inl (by simp only [mk]; ring)⟩⟩

section moves
variable {k : Fin 4} {w : K} {σ : Equiv.Perm (Fin 4)}

/-- award values -/
def val (k : Fin 4) (w : K) (σ : Equiv.Perm (Fin 4)) (f : K → K) (j : Fin 4) : K :=
  main k f w j + gift k f w (σ j)

/-- the density of `f` stays within `1/1000` of one -/
def Flat (f : K → K) := ∀ u v, 0 ≤ u → u ≤ v → v ≤ 1 →
  999/1000*(v-u) ≤ f v - f u ∧ f v - f u ≤ 1001/1000*(v-u)

lemma gift_len (k : Fin 4) (w : K) (i : Fin 4) : gift k id w i = w := by
  fin_cases k <;> fin_cases i <;> simp [gift] <;> ring

lemma main_len (k : Fin 4) (w : K) (j : Fin 4) : main k id w j = if j = k then 1/4-4*w else 1/4 := by
  unfold main
  split_ifs with h
  · fin_cases k <;> simp only [rest,id] <;> ring
  fin_cases j <;> simp only [qu,id] <;> norm_num

lemma val_len (j : Fin 4) : val k w σ id j = if j = k then 1/4-3*w else 1/4+w := by
  unfold val; rw [gift_len,main_len]; split_ifs <;> ring

lemma gift_step {f : K → K} (F : Flat f) (k i : Fin 4) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d)
    (h : 16*(w+d) ≤ 1) : |gift k f (w+d) i - gift k f w i - d| ≤ 7/1000*d := by
  have key : ∃ x y x' y', gift k f w i = f y - f x ∧ gift k f (w+d) i = f y' - f x' ∧
      ((0 ≤ x ∧ x ≤ x' ∧ y ≤ y' ∧ y' ≤ 1 ∧ x'-x ≤ 3*d ∧ y'-y = x'-x+d ∧ x ≤ y) ∨
       (0 ≤ x' ∧ x' ≤ x ∧ y' ≤ y ∧ y ≤ 1 ∧ y-y' ≤ 3*d ∧ x-x' = y-y'+d ∧ x ≤ y)) := by
    clear F
    fin_cases k <;> fin_cases i
    · exact ⟨0,w,0,(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨w,2*w,(w+d),2*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨2*w,3*w,2*(w+d),3*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨3*w,4*w,3*(w+d),4*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4,1/4+w,1/4,1/4+(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+w,1/4+2*w,1/4+(w+d),1/4+2*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+2*w,1/4+3*w,1/4+2*(w+d),1/4+3*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/4+3*w,1/4+4*w,1/4+3*(w+d),1/4+4*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2,1/2+w,1/2,1/2+(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+w,1/2+2*w,1/2+(w+d),1/2+2*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+2*w,1/2+3*w,1/2+2*(w+d),1/2+3*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1/2+3*w,1/2+4*w,1/2+3*(w+d),1/2+4*(w+d),rfl,rfl,.inl ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-w,1,1-(w+d),1,rfl,rfl,.inr ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-2*w,1-w,1-2*(w+d),1-(w+d),rfl,rfl,.inr ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-3*w,1-2*w,1-3*(w+d),1-2*(w+d),rfl,rfl,.inr ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
    · exact ⟨1-4*w,1-3*w,1-4*(w+d),1-3*(w+d),rfl,rfl,.inr ⟨(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),(by linarith only [w0,d0,h]),by ring,(by linarith only [w0,d0,h])⟩⟩
  obtain ⟨x,y,x',y',e,e',⟨h1,h2,h3,h4,h5,h6,h7⟩|⟨h1,h2,h3,h4,h5,h6,h7⟩⟩ := key
  · have a := F x x' h1 h2 (by linarith only [h2,h3,h4,h6,h7,d0])
    have b := F y y' (h1.trans h7) h3 h4
    rw [e,e',abs_le]
    constructor <;> linarith only [a.1,a.2,b.1,b.2,h5,h6]
  have a := F x' x h1 h2 (h7.trans h4)
  have b := F y' y (by linarith only [h1,h2,h6,h7,h3,d0]) h3 h4
  rw [e,e',abs_le]
  constructor <;> linarith only [a.1,a.2,b.1,b.2,h5,h6]

lemma rest_step {f : K → K} (F : Flat f) (k : Fin 4) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d)
    (h : 16*(w+d) ≤ 1) : |rest k f (w+d) - rest k f w + 4*d| ≤ 4/1000*d := by
  rw [abs_le]
  fin_cases k
  · have e := F (4*w) (4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1/4+4*w) (1/4+4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1/2+4*w) (1/2+4*(w+d)) (by linarith only [w0]) (by linarith only [d0]) (by linarith only [h])
    simp only [rest]; constructor <;> linarith [e.1,e.2]
  · have e := F (1-4*(w+d)) (1-4*w) (by linarith only [h]) (by linarith only [d0]) (by linarith only [w0])
    simp only [rest]; constructor <;> linarith [e.1,e.2]

/-- enlarging every gift by `d` moves the short award down by `3d` and the others up by `d` -/
lemma val_short {f : K → K} (F : Flat f) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d) (h : 16*(w+d) ≤ 1) :
    |val k (w+d) σ f k - val k w σ f k + 3*d| ≤ 11/1000*d := by
  have a := abs_le.mp (gift_step F k (σ k) w0 d0 h)
  have b := abs_le.mp (rest_step F k w0 d0 h)
  unfold val main; rw [if_pos rfl,if_pos rfl,abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]
lemma val_full {f : K → K} (F : Flat f) {w d : K} (w0 : 0 ≤ w) (d0 : 0 ≤ d) (h : 16*(w+d) ≤ 1)
    {j : Fin 4} (jk : j ≠ k) : |val k (w+d) σ f j - val k w σ f j - d| ≤ 7/1000*d := by
  have a := gift_step F k (σ j) w0 d0 h
  unfold val main; rw [if_neg jk,if_neg jk]
  convert a using 2; ring

variable {E : Fin 4 → K ≃o K} (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
include copies

lemma asId (j : Fin 2) : (fun i => ⇑(E i)) j.succ.succ = id := by funext u; simp [copies j]

/-- one rival takes the short award, the other its favorite among the long ones -/
lemma assign (w0 : 0 ≤ w) (w1 : 16*w ≤ 1) {r s : Fin 4} (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0))
    (R : ∀ j, j ≠ k → val k w σ (E r) j ≤ val k w σ (E r) k)
    (S : ∃ j, j ≠ k ∧ val k w σ (E s) k ≤ val k w σ (E s) j) : Solved (fun i => ⇑(E i)) := by
  obtain ⟨y,yk,my⟩ := (univ.filter fun j : Fin 4 => j ≠ k).exists_max_image (val k w σ (E s)) (by
    obtain ⟨j,jk,_⟩ := S; exact ⟨j,by simpa using jk⟩)
  simp only [mem_filter,mem_univ,true_and] at yk my
  have top : ∀ j, val k w σ (E s) j ≤ val k w σ (E s) y := by
    intro j
    by_cases jk : j = k
    · obtain ⟨z,zk,h⟩ := S; rw [jk]; exact h.trans (my z zk)
    exact my j jk
  obtain ⟨lo,hi,inc,cnt⟩ := legal k w0 w1 σ
  have ne : r ≠ s := by rcases rs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨π,ax,by'⟩ := four r s k y ne (Ne.symm yk)
  refine ⟨8,mk k w,π.symm ∘ own k σ,lo,hi,inc,?_,?_⟩
  · intro j
    simpa only [Function.comp_apply,Equiv.symm_apply_eq] using cnt (π j)
  intro i j
  simp only [Function.comp_apply,Equiv.symm_apply_eq]
  change pay (n:=2) (mk k w) (own k σ) (E i) (π j) ≤ pay (n:=2) (mk k w) (own k σ) (E i) (π i)
  rw [pay_eq,pay_eq]
  change val k w σ (E i) (π j) ≤ val k w σ (E i) (π i)
  by_cases ir : i = r
  · subst i; rw [ax]
    by_cases h : π j = k
    · rw [h]
    exact R _ h
  by_cases is : i = s
  · subst i; rw [by']; exact top _
  have n₁ : π i ≠ k := by rw [←ax]; exact π.injective.ne ir
  have eq : ⇑(E i) = id := by
    have : i = 2 ∨ i = 3 := by
      rcases rs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
    rcases this with rfl|rfl
    · exact asId copies 0
    exact asId copies 1
  rw [eq,val_len,val_len,if_neg n₁]
  split_ifs <;> linarith only [w0]

variable (F : ∀ i, i=0 ∨ i=1 → Flat (E i))
include F

/-- if both rivals prefer a long award, their gaps to the short one nearly agree -/
lemma closeUp (w0 : 0 ≤ w) (w1 : 16*w ≤ 1) {r s : Fin 4} (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0))
    {u : K} (u0 : 0 ≤ u) (u1 : u ≤ 3*w)
    (R : ∀ j, j ≠ k → val k w σ (E r) j ≤ val k w σ (E r) k + u)
    (S : ∃ j, j ≠ k ∧ val k w σ (E s) k + 253/250*u ≤ val k w σ (E s) j) : Solved (fun i => ⇑(E i)) := by
  have fr : Flat (E r) := F r (by rcases rs with h|h <;> simp [h.1])
  have fs : Flat (E s) := F s (by rcases rs with h|h <;> simp [h.2])
  have e : w - 503/2000*u + 503/2000*u = w := by ring
  have a0 : 0 ≤ w - 503/2000*u := by linarith only [u0, u1]
  have d0 : 0 ≤ 503/2000*u := by linarith only [u0]
  have h : 16*(w - 503/2000*u + 503/2000*u) ≤ 1 := by rw [e]; exact w1
  refine assign (w := w-503/2000*u) copies a0 (by linarith only [d0, h]) rs (σ := σ) (k := k) ?_ ?_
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
lemma closeDown (w0 : 0 ≤ w) {u : K} (u0 : 0 ≤ u) (w1 : 16*(w+u) ≤ 1)
    {r s : Fin 4} (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0))
    (R : ∀ j, j ≠ k → val k w σ (E r) j + 253/250*u ≤ val k w σ (E r) k)
    (S : ∃ j, j ≠ k ∧ val k w σ (E s) k ≤ val k w σ (E s) j + u) : Solved (fun i => ⇑(E i)) := by
  have fr : Flat (E r) := F r (by rcases rs with h|h <;> simp [h.1])
  have fs : Flat (E s) := F s (by rcases rs with h|h <;> simp [h.2])
  have d0 : 0 ≤ 503/2000*u := by linarith only [u0]
  have h : 16*(w + 503/2000*u) ≤ 1 := by linarith only [w1, d0]
  refine assign (w := w+503/2000*u) copies (by linarith only [w0, u0]) h rs (σ := σ) (k := k) ?_ ?_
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
lemma tie (w0 : 0 ≤ w) (w1 : 16*w ≤ 1) {y : Fin 4} (yk : y ≠ k) (T : Near k y (σ k) (σ y))
    (P : ∀ i, i=0 ∨ i=1 → ∀ z, z ≠ k → z ≠ y →
      2 * val k w σ (E i) z ≤ val k w σ (E i) k + val k w σ (E i) y)
    (lo : val k w σ (E 0) k ≤ val k w σ (E 0) y)
    (hi : val k w σ (E 0) y ≤ val k w σ (E 0) k + w) : Solved (fun i => ⇑(E i)) := by
  by_contra bad
  have L := legal k w0 w1 σ
  have F0 := F 0 (.inl rfl)
  have mono := (E 0).monotone
  have rng : ∀ l, l ≤ 8 → 0 ≤ mk k w l ∧ mk k w l ≤ 1 := by
    intro l hl
    fin_cases k <;> interval_cases l <;> simp only [mk] <;> constructor <;> linarith only [lo, hi, w1]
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
    have D1 : D ≤ w/2 := by linarith only [hi, hD]
    have inc0 := L.2.2.1 m (by omega)
    have inc1 := L.2.2.1 (m+1) (by omega)
    have r0 := rng m (by omega)
    have r1 := rng (m+1) (by omega)
    have r2 := rng (m+2) (by omega)
    rcases h with ⟨⟨oy,ox⟩,len⟩|⟨⟨ox,oy⟩,len⟩
    · obtain ⟨s,hs⟩ := (E 0).surjective (E 0 (mk k w (m+1)) - D)
      have g := F0 _ _ r0.1 inc0 r1.2
      have big : w ≤ mk k w (m+1) - mk k w m := by rcases len with e|e <;> rw [e]; linarith only [w1]
      have s0 : mk k w m ≤ s := (E 0).le_iff_le.mp (by rw [hs]; linarith [g.1])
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
      simp only [id]; rw [hs] at g'; linarith [g'.1]
    obtain ⟨s,hs⟩ := (E 0).surjective (E 0 (mk k w (m+1)) + D)
    have g := F0 _ _ r1.1 inc1 r2.2
    have big : w ≤ mk k w (m+2) - mk k w (m+1) := by rcases len with e|e <;> rw [e]; linarith only [w1]
    have s0 : mk k w (m+1) ≤ s := (E 0).le_iff_le.mp (by rw [hs]; linarith only [D0])
    have s1 : s ≤ mk k w (m+2) := (E 0).le_iff_le.mp (by rw [hs]; linarith [g.1])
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
    simp only [id]; rw [hs] at g'; linarith [g'.1]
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
lemma tieDown (w0 : 0 ≤ w) {u : K} (u0 : 0 ≤ u) (uw : u ≤ w) (w1 : 16*(w+u) ≤ 1)
    {y : Fin 4} (yk : y ≠ k) (T : Near k y (σ k) (σ y))
    (P : ∀ i, i=0 ∨ i=1 → val k w σ (E i) k ≤ val k w σ (E i) y + u ∧
      val k w σ (E i) y + 9/10*u ≤ val k w σ (E i) k ∧
      ∀ z, z ≠ k → z ≠ y → val k w σ (E i) z + 1/10*u ≤ val k w σ (E i) y) :
    Solved (fun i => ⇑(E i)) := by
  have d0 : 0 ≤ 101/400*u := by linarith only [u0]
  have h : 16*(w + 101/400*u) ≤ 1 := by linarith only [u0, w1]
  have st (i) (hi : i=0 ∨ i=1) := abs_le.mp (val_short (k:=k) (σ:=σ) (F i hi) w0 d0 h)
  have fu (i) (hi : i=0 ∨ i=1) (j) (jk : j ≠ k) := abs_le.mp (val_full (k:=k) (σ:=σ) (F i hi) w0 d0 h jk)
  refine tie (w := w+101/400*u) copies F (by linarith only [w0, u0]) h yk T ?_ ?_ ?_
  · intro i hi z zk zy
    have a := P i hi
    linarith [a.1,a.2.1,a.2.2 z zk zy,(st i hi).1,(st i hi).2,(fu i hi z zk).2,(fu i hi y yk).1]
  · have a := P 0 (.inl rfl)
    linarith [a.1,(st 0 (.inl rfl)).2,(fu 0 (.inl rfl) y yk).1]
  have a := P 0 (.inl rfl)
  linarith [a.2.1,(st 0 (.inl rfl)).1,(fu 0 (.inl rfl) y yk).2]
end moves

section assembly

lemma cover : ∀ k S p q : Fin 4, D4 k S p q → ∀ j, j = k ∨ j = S ∨ j = p ∨ j = q := by
  unfold D4; decide

lemma perm4 {k S p q a s u v : Fin 4} (A : D4 k S p q) (G : D4 a s u v) :
    ∃ σ : Equiv.Perm (Fin 4), σ k = a ∧ σ S = s ∧ σ p = u ∧ σ q = v := by
  have all := cover k S p q A
  obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩ := A
  obtain ⟨g₁,g₂,g₃,g₄,g₅,g₆⟩ := G
  let g : Fin 4 → Fin 4 := fun j => if j = k then a else if j = S then s else if j = p then u else v
  have gk : g k = a := by simp [g]
  have gS : g S = s := by simp [g,a₁.symm]
  have gp : g p = u := by simp [g,a₂.symm,a₄.symm]
  have gq : g q = v := by simp [g,a₃.symm,a₅.symm,a₆.symm]
  have inj : Function.Injective g := by
    intro i j h
    rcases all i with rfl|rfl|rfl|rfl <;> rcases all j with rfl|rfl|rfl|rfl <;>
      first
        | rfl
        | (simp only [gk,gS,gp,gq] at h; exact absurd h (by assumption))
        | (simp only [gk,gS,gp,gq] at h; exact absurd h.symm (by assumption))
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp inj),gk,gS,gp,gq⟩

lemma others : ∀ k S : Fin 4, S ≠ k → ∃ p q, D4 k S p q ∧ (S = next k ∨ p = next k) := by
  unfold D4; decide

/-- which exchange is available, by the places of the three best gifts -/
lemma places : ∀ g₀ g₁ g₂ g₃ : Fin 4, D4 g₀ g₁ g₂ g₃ →
    ((g₀ = 3 ∨ g₁.val+1 = g₀.val ∨ g₀.val+1 = g₁.val) ∨
      (g₀ = 3 ∨ g₂.val+1 = g₀.val ∨ g₀.val+1 = g₂.val)) ∨
    ((g₀ = 3 ∨ g₃.val+1 = g₀.val ∨ g₀.val+1 = g₃.val) ∧
      (g₁ = 3 ∨ (g₂ = 3 ∧ (g₁ = 3 ∨ g₂.val+1 = g₁.val ∨ g₁.val+1 = g₂.val)))) := by
  unfold D4; decide

lemma gift_size {f : K → K} (F : Flat f) (k i : Fin 4) {w : K} (w0 : 0 ≤ w) (w1 : 16*w ≤ 1) :
    999/1000*w ≤ gift k f w i ∧ gift k f w i ≤ 1001/1000*w := by
  have key : ∃ x y, gift k f w i = f y - f x ∧ y - x = w ∧ 0 ≤ x ∧ y ≤ 1 := by
    fin_cases k <;> fin_cases i
    · exact ⟨0,w,rfl,by ring,le_rfl,by linarith only [w1]⟩
    · exact ⟨w,2*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨2*w,3*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨3*w,4*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/4,1/4+w,rfl,by ring,by norm_num,by linarith only [w1]⟩
    · exact ⟨1/4+w,1/4+2*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/4+2*w,1/4+3*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/4+3*w,1/4+4*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/2,1/2+w,rfl,by ring,by norm_num,by linarith only [w1]⟩
    · exact ⟨1/2+w,1/2+2*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/2+2*w,1/2+3*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1/2+3*w,1/2+4*w,rfl,by ring,by linarith only [w0],by linarith only [w1]⟩
    · exact ⟨1-w,1,rfl,by ring,by linarith only [w1],le_rfl⟩
    · exact ⟨1-2*w,1-w,rfl,by ring,by linarith only [w1],by linarith only [w0]⟩
    · exact ⟨1-3*w,1-2*w,rfl,by ring,by linarith only [w1],by linarith only [w0]⟩
    · exact ⟨1-4*w,1-3*w,rfl,by ring,by linarith only [w1],by linarith only [w0]⟩
  obtain ⟨x,y,e,d,x0,y1⟩ := key
  have a := F x y x0 (by linarith only [w0, d]) y1
  rw [d] at a; rw [e]; exact a

variable {E : Fin 4 → K ≃o K} (copies : ∀ j : Fin 2, E j.succ.succ = OrderIso.refl K)
  (F : ∀ i, i=0 ∨ i=1 → Flat (E i))
include copies F

lemma common {k S : Fin 4} (Sk : S ≠ k) (top : ∀ j, j ≠ k → qu (E 0) j ≤ qu (E 0) S) {w : K}
    (w0 : 0 ≤ w) (w1 : 64*w ≤ 1) (cut : rest k (E 0) w = qu (E 0) S) : Solved (fun i => ⇑(E i)) := by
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
  have w2 : 16*w ≤ 1 := by linarith only [w1]
  have w3 : ∀ U, U ≤ w → 16*(w+U) ≤ 1 := fun U h => by linarith only [w1, h]
  have mk0 : main k (E 0) w k = main k (E 0) w S := by
    unfold main; rw [if_pos rfl,if_neg Sk]; exact cut
  have mp : main k (E 0) w p ≤ main k (E 0) w S := by
    unfold main; rw [if_neg kp,if_neg Sk]; exact top p kp
  have mq : main k (E 0) w q ≤ main k (E 0) w S := by
    unfold main; rw [if_neg kq,if_neg Sk]; exact top q kq
  have rng := fun i => gift_size (F 0 (.inl rfl)) k i w0 w2
  -- the four transfers between the rows
  have up (r s : Fin 4) (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)) (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀)
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ w)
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
      exact bad (closeUp copies F w0 w2 rs U0 (by linarith only [U0, U1]) R ⟨j,hj,not_lt.mp h⟩)
    have q₁ := Q S Sk
    have q₂ := Q p kp
    have q₃ := Q q kq
    unfold val at q₁ q₂ q₃
    rw [e₁,e₂] at q₁; rw [e₁,e₃] at q₂; rw [e₁,e₄] at q₃
    exact ⟨q₁,q₂,q₃⟩
  have dn (r s : Fin 4) (rs : (r=0 ∧ s=1) ∨ (r=1 ∧ s=0)) (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀)
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ w)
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
      exact bad (closeDown copies F w0 U0 (w3 U U1) rs R ⟨j,hj,not_lt.mp h⟩)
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
      (hi : main k (E 0) w S + gift k (E 0) w (ρ s₀) ≤ main k (E 0) w k + gift k (E 0) w (ρ a₀) + w) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tie copies F w0 w2 (k:=k) (σ:=σ) Sk (by rw [e₁,e₂]; exact n) ?_ ?_ ?_)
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
      (hi : main k (E 0) w p + gift k (E 0) w (ρ u₀) ≤ main k (E 0) w k + gift k (E 0) w (ρ a₀) + w) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tie copies F w0 w2 (k:=k) (σ:=σ) kp (by rw [e₁,e₃]; exact n) ?_ ?_ ?_)
    · intro i hi z zk zS
      rcases all z zk with rfl|rfl|rfl
      · unfold val; rw [e₁,e₂,e₃]; exact (h i hi).1
      · exact absurd rfl zS
      · unfold val; rw [e₁,e₃,e₄]; exact (h i hi).2
    · unfold val; rw [e₁,e₃]; exact lo
    unfold val; rw [e₁,e₃]; exact hi
  have downS (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k S (ρ a₀) (ρ s₀))
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ w) (h : ∀ i, i=0 ∨ i=1 →
        main k (E i) w k + gift k (E i) w (ρ a₀) ≤ main k (E i) w S + gift k (E i) w (ρ s₀) + U ∧
        main k (E i) w S + gift k (E i) w (ρ s₀) + 9/10*U ≤ main k (E i) w k + gift k (E i) w (ρ a₀) ∧
        main k (E i) w p + gift k (E i) w (ρ u₀) + 1/10*U ≤ main k (E i) w S + gift k (E i) w (ρ s₀) ∧
        main k (E i) w q + gift k (E i) w (ρ v₀) + 1/10*U ≤ main k (E i) w S + gift k (E i) w (ρ s₀)) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tieDown copies F w0 U0 U1 (w3 U U1) (k:=k) (σ:=σ) Sk (by rw [e₁,e₂]; exact n) ?_)
    intro i hi
    unfold val; rw [e₁,e₂]
    refine ⟨(h i hi).1,(h i hi).2.1,?_⟩
    intro z zk zS
    rcases all z zk with rfl|rfl|rfl
    · exact absurd rfl zS
    · rw [e₃]; exact (h i hi).2.2.1
    · rw [e₄]; exact (h i hi).2.2.2
  have downP (a₀ s₀ u₀ v₀ : Fin 4) (g : D4 a₀ s₀ u₀ v₀) (n : Near k p (ρ a₀) (ρ u₀))
      (U : K) (U0 : 0 ≤ U) (U1 : U ≤ w) (h : ∀ i, i=0 ∨ i=1 →
        main k (E i) w k + gift k (E i) w (ρ a₀) ≤ main k (E i) w p + gift k (E i) w (ρ u₀) + U ∧
        main k (E i) w p + gift k (E i) w (ρ u₀) + 9/10*U ≤ main k (E i) w k + gift k (E i) w (ρ a₀) ∧
        main k (E i) w S + gift k (E i) w (ρ s₀) + 1/10*U ≤ main k (E i) w p + gift k (E i) w (ρ u₀) ∧
        main k (E i) w q + gift k (E i) w (ρ v₀) + 1/10*U ≤ main k (E i) w p + gift k (E i) w (ρ u₀)) :
      False := by
    obtain ⟨σ,e₁,e₂,e₃,e₄⟩ := perm4 A (dist g)
    refine bad (tieDown copies F w0 U0 U1 (w3 U U1) (k:=k) (σ:=σ) kp (by rw [e₁,e₃]; exact n) ?_)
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
  refine core b c w (main k (E 0) w p - main k (E 0) w S) (main k (E 0) w q - main k (E 0) w S)
    (main k (E 1) w S - main k (E 1) w k) (main k (E 1) w p - main k (E 1) w k)
    (main k (E 1) w q - main k (E 1) w k) w0 (by linarith only [mp]) (by linarith only [mq]) s₁ s₂ s₃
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
      ∀ U, 0 ≤ U → U ≤ w → ¬ ((b a ≤ b s+U ∧ b s+9/10*U ≤ b a ∧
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

lemma solve : Solved (fun i => ⇑(E i)) := by
  have F0 := F 0 (.inl rfl)
  obtain ⟨k,-,mk⟩ := (univ : Finset (Fin 4)).exists_max_image (qu (E 0)) ⟨0,mem_univ _⟩
  obtain ⟨k',-,mk'⟩ := (univ : Finset (Fin 4)).exists_max_image (qu (E 1)) ⟨0,mem_univ _⟩
  have zero (f : K → K) (j : Fin 4) : val k 0 (Equiv.refl _) f j = qu f j := by
    unfold val main
    fin_cases k <;> fin_cases j <;> simp [gift,rest,qu]
  by_cases e : k' = k
  swap
  · refine assign (w := 0) (σ := Equiv.refl _) (k := k) copies le_rfl (by norm_num) (.inl ⟨rfl,rfl⟩) ?_ ⟨k',e,?_⟩
    · intro j _; rw [zero,zero]; exact mk j (mem_univ _)
    rw [zero,zero]; exact mk' k (mem_univ _)
  obtain ⟨S,Sk,mS⟩ := (univ.filter fun j : Fin 4 => j ≠ k).exists_max_image (qu (E 0)) (by
    have : ∀ k : Fin 4, ∃ j, j ≠ k := by decide
    obtain ⟨j,h⟩ := this k; exact ⟨j,by simpa using h⟩)
  simp only [mem_filter,mem_univ,true_and] at Sk mS
  have size (j : Fin 4) : 999/4000 ≤ qu (E 0) j ∧ qu (E 0) j ≤ 1001/4000 := by
    have a := F0 0 (1/4) le_rfl (by norm_num) (by norm_num)
    have b := F0 (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num)
    have c := F0 (1/2) (3/4) (by norm_num) (by norm_num) (by norm_num)
    have d := F0 (3/4) 1 (by norm_num) (by norm_num) le_rfl
    fin_cases j <;> simp only [qu,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> constructor <;>
      linarith [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2]
  have lead : 0 ≤ qu (E 0) k - qu (E 0) S := by linarith [mk S (mem_univ _)]
  have lead' : qu (E 0) k - qu (E 0) S ≤ 1/1000 := by linarith [(size k).2,(size S).1]
  suffices ∃ w : K, 0 ≤ w ∧ 64*w ≤ 1 ∧ rest k (E 0) w = qu (E 0) S by
    obtain ⟨w,w0,w1,cut⟩ := this
    exact common copies F Sk mS w0 w1 cut
  have bump (x : K) (x0 : 0 ≤ x) (x1 : x ≤ 3/4) : ∃ w, 0 ≤ w ∧ 64*w ≤ 1 ∧
      E 0 (x+4*w) = E 0 x + (qu (E 0) k - qu (E 0) S) := by
    obtain ⟨y,hy⟩ := (E 0).surjective (E 0 x + (qu (E 0) k - qu (E 0) S))
    have xy : x ≤ y := (E 0).le_iff_le.mp (by rw [hy]; linarith only [lead])
    have g := F0 x (x+1/64) x0 (by linarith only []) (by linarith only [x1])
    have yx : y ≤ x+1/64 := (E 0).le_iff_le.mp (by rw [hy]; linarith [g.1])
    refine ⟨(y-x)/4,by linarith only [xy],by linarith only [yx],?_⟩
    rw [show x+4*((y-x)/4) = y by ring]; exact hy
  have drop : ∃ w, 0 ≤ w ∧ 64*w ≤ 1 ∧ E 0 (1-4*w) = E 0 1 - (qu (E 0) k - qu (E 0) S) := by
    obtain ⟨y,hy⟩ := (E 0).surjective (E 0 1 - (qu (E 0) k - qu (E 0) S))
    have xy : y ≤ 1 := (E 0).le_iff_le.mp (by rw [hy]; linarith only [lead])
    have g := F0 (1-1/64) 1 (by norm_num) (by norm_num) le_rfl
    have yx : 1-1/64 ≤ y := (E 0).le_iff_le.mp (by rw [hy]; linarith [g.1])
    refine ⟨(1-y)/4,by linarith only [xy],by linarith only [yx],?_⟩
    rw [show 1-4*((1-y)/4) = y by ring]; exact hy
  clear mk mk' e zero
  fin_cases k
  · obtain ⟨w,w0,w1,h⟩ := bump 0 le_rfl (by norm_num)
    refine ⟨w,w0,w1,?_⟩
    rw [zero_add] at h
    simp only [rest,Fin.zero_eta] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := bump (1/4) (by norm_num) (by norm_num)
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.mk_one] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := bump (1/2) (by norm_num) (by norm_num)
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.reduceFinMk] at h ⊢; rw [h]; simp only [qu]; ring
  · obtain ⟨w,w0,w1,h⟩ := drop
    refine ⟨w,w0,w1,?_⟩
    simp only [rest,Fin.reduceFinMk] at h ⊢; rw [h]; simp only [qu]; ring
end assembly

end
end CakeNear

theorem cake_four_near_uniform_field_allocation
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (B C : K ≃o K)
    (flat : ∀ E : K ≃o K, E = B ∨ E = C → ∀ x y : K, 0 ≤ x → x ≤ y → y ≤ 1 →
      999/1000*(y-x) ≤ E y - E x ∧ E y - E x ≤ 1001/1000*(y-x)) :
    let F : Fin 4 → K → K := ![⇑B,⇑C,id,id]
    ∃ (k : ℕ) (x : ℕ → K) (o : Fin k → Fin 4), x 0=0 ∧ x k=1 ∧
      (∀ j < k, x j ≤ x (j+1)) ∧
      (∀ i, (Finset.univ.filter fun j => o j=i).card ≤ 2) ∧
      ∀ i j, (∑ r : Fin k, if o r=j then F i (x (r.val+1)) - F i (x r.val) else 0) ≤
        ∑ r : Fin k, if o r=i then F i (x (r.val+1)) - F i (x r.val) else 0 := by
  intro F
  have h := CakeNear.solve (E := ![B,C,OrderIso.refl K,OrderIso.refl K]) (by intro j; fin_cases j <;> rfl) (by
    rintro i (rfl|rfl)
    · exact fun u v => flat B (.inl rfl) u v
    · exact fun u v => flat C (.inr rfl) u v)
  have e : (fun i => ⇑((![B,C,OrderIso.refl K,OrderIso.refl K] : Fin 4 → K ≃o K) i)) = F := by
    funext i; fin_cases i <;> rfl
  rw [e] at h
  exact h
