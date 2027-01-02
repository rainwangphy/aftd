import AFTD.Prelude
import AFTD.Kb.Tcs.UlamInsertionCardBound
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_insertion_votes

Topic: combinatorics   Node: c55894f04cce

Provenance: helper lemma. IN-3904, OP-4544, voting approach to the uniform stability step for arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/votes.md and experiment 101513. Reinforcement one describes duplicating one ordinary letter and reinforcement zero gives independent trials.

Take n, d with d+2 < n, a letter x and a finite indexed list of nonempty families F i of permutations of the n letters, each containing a representative b i. Suppose F i is contained in a family K i of size n in which every permutation induces the order of b i after deleting x. Require longest common subsequence length at least n−d for any two members of the original families, including within the same family. At each index start a two-color urn with total mass n, red mass equal to the size of F i. Draw r times, in descending order of indices r−1 to 0, with probabilities proportional to current masses. Replace the chosen ball and add the same color with a specified nonnegative real mass h l at draw l, common across indices. Apply at each index a Boolean rule f i to the subset of draw indices that were red. Whenever the two representative permutations have distance d after deleting x, require every winning subset of the first rule to intersect every winning subset of the second. Distance is the number of remaining letters minus their longest common subsequence length. For arbitrary real weights w i there are families G i each equal to the empty family, F i or K i, still satisfying the same common subsequence condition within and across all families, such that the weighted sum of their sizes divided by n is at least the weighted sum of the urn success probabilities.
-/

open Finset
open scoped Classical BigOperators
namespace UBallot
noncomputable section

def Cross (n : ℕ) (f g : Finset ℕ → Prop) :=
  ∀ A B : Finset ℕ, A ⊆ range n → B ⊆ range n → f A → g B → ¬ Disjoint A B

def variance (x : ℝ) := x*(1-x)

lemma cross_step {n : ℕ} {f g : Finset ℕ → Prop} (cross : Cross (n+1) f g) :
    Cross n (fun s => f (insert n s)) g ∧ Cross n f (fun s => g (insert n s)) ∧ Cross n f g := by
    have lt : Cross n (fun s => f (insert n s)) g := by
      intro A B ha hb a b d
      apply cross (insert n A) B _ _ a b
      · exact disjoint_insert_left.mpr ⟨fun h => (Nat.lt_irrefl _ (mem_range.mp (hb h))),d⟩
      · rw [range_add_one]
        exact insert_subset_insert n ha
      · exact hb.trans (range_mono (by omega))
    have rt : Cross n f (fun s => g (insert n s)) := by
      intro A B ha hb a b d
      apply cross A (insert n B) _ _ a b
      · exact disjoint_insert_right.mpr ⟨fun h => (Nat.lt_irrefl _ (mem_range.mp (ha h))),d⟩
      · exact ha.trans (range_mono (by omega))
      · rw [range_add_one]
        exact insert_subset_insert n hb
    have neither : Cross n f g := fun A B ha hb =>
      cross A B (ha.trans (range_mono (by omega))) (hb.trans (range_mono (by omega)))
    exact ⟨lt,rt,neither⟩

end
end UBallot

open Finset
open scoped Classical BigOperators
namespace UBallot
noncomputable section

def urn (h : ℕ → ℝ) : ℕ → ℝ → ℝ → (Finset ℕ → Prop) → ℝ
  | 0, _, _, f => if f ∅ then 1 else 0
  | n+1, j, m, f =>
      (1-j/m)*urn h n j (m+h n) f +
      j/m*urn h n (j+h n) (m+h n) (fun s => f (insert n s))

lemma urn_ok {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) {j m : ℝ} (jp : 0 < j) (jl : j ≤ m)
    (n : ℕ) (f : Finset ℕ → Prop) : 0 ≤ urn h n j m f ∧ urn h n j m f ≤ 1 := by
  induction n generalizing j m f with
  | zero => simp only [urn]; split <;> norm_num
  | succ n ih =>
    have net := hn n
    obtain ⟨a,b⟩ := ih jp (show j ≤ m + h n by linarith) f
    obtain ⟨c,d⟩ := ih (add_pos_of_pos_of_nonneg jp net) (show j + h n ≤ m + h n by linarith)
      (fun s => f (insert n s))
    have lo := (div_pos jp (jp.trans_le jl)).le
    have hi := sub_nonneg.mpr ((div_le_one (jp.trans_le jl)).mpr jl)
    rw [urn]
    exact ⟨add_nonneg (mul_nonneg hi a) (mul_nonneg lo c), by
      linarith only [mul_le_mul_of_nonneg_left b hi,mul_le_mul_of_nonneg_left d lo]⟩

lemma downstream {r s m j k : ℝ} (z : ℝ) (hn : 0 ≤ z)
    (jp : 0 < j) (kp : 0 < k) (jk : j+k ≤ m)
    (rel : r*s*(m-j)*(m-k) = j*k) :
    let R := r*(m-j)/(m-j+z)
    let S := s*(m-k)/(m-k+z)
    R*S*(m+z-j)*(m+z-k) = j*k ∧
    r*(S*((j+z)/j))*(m+z-(j+z))*(m+z-k) = (j+z)*k ∧
    (R*((k+z)/k))*s*(m+z-j)*(m+z-(k+z)) = j*(k+z) ∧
    (m-j-k)*R + k*(R*((k+z)/k)) = (m-j)*r ∧
    (m-j-k)*S + j*(S*((j+z)/j)) = (m-k)*s := by
  have pj : 0 < m-j+z := by linarith
  have pk : 0 < m-k+z := by linarith
  dsimp only
  rw [show m+z-j = m-j+z by ring,show m+z-k = m-k+z by ring,
      show m+z-(j+z) = m-j by ring,show m+z-(k+z) = m-k by ring]
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
    linarith only [rel]
  · field_simp
    linarith only [rel]
  · field_simp
    linarith only [rel]
  · field_simp
    ring
  · field_simp
    ring

set_option maxHeartbeats 800000 in
lemma merge {r s R S m j k u v a b c d U V : ℝ} (jp : 0 < j) (kp : 0 < k)
    (jk : j+k ≤ m) (rp : 0 < r) (rel : r*s*(m-j)*(m-k) = j*k)
    (left : (m-j-k)*R + k*U = (m-j)*r)
    (right : (m-j-k)*S + j*V = (m-k)*s)
    (base : 2*u*v*a*b ≤ R*u^2*variance a + S*v^2*variance b)
    (inc : 2*u*v*c*b ≤ r*u^2*variance c + V*v^2*variance b)
    (dec : 2*u*v*a*d ≤ U*u^2*variance a + s*v^2*variance d) :
    let A := (1-j/m)*a+j/m*c
    let B := (1-k/m)*b+k/m*d
    2*u*v*A*B ≤ r*u^2*variance A+s*v^2*variance B := by
  have mp := (show 0 < m by linarith)
  have blend : 2*u*v*((m-j-k)*a*b+j*c*b+k*a*d) ≤
      r*u^2*((m-j)*variance a+j*variance c) +
      s*v^2*((m-k)*variance b+k*variance d) := by
    linarith only [mul_le_mul_of_nonneg_left base (show 0 ≤ m-j-k by linarith),
      mul_le_mul_of_nonneg_left inc jp.le,mul_le_mul_of_nonneg_left dec kp.le,
      congrArg (fun t => t*u^2*variance a) left,congrArg (fun t => t*v^2*variance b) right]
  have correction (x y : ℝ) :
      2*j*k*x*y ≤ r*j*(m-j)*x^2+s*k*(m-k)*y^2 := by
    apply le_of_mul_le_mul_left _ (mul_pos (mul_pos rp jp) (show 0 < m-j by linarith))
    linarith only [sq_nonneg (r*j*(m-j)*x-j*k*y),
      congrArg (fun t => t*j*k*y^2) rel]
  dsimp only
  unfold variance at blend ⊢
  field_simp
  linarith only [mul_le_mul_of_nonneg_left blend mp.le,correction (u*(c-a)) (v*(d-b))]

open Finset
open scoped Classical BigOperators

set_option maxHeartbeats 800000 in
lemma urn_scales {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) {n : ℕ} {j k m r s : ℝ}
    (jp : 0 < j) (kp : 0 < k) (jk : j+k ≤ m) (rp : 0 < r) (sp : 0 < s)
    (rel : r*s*(m-j)*(m-k) = j*k)
    {f g : Finset ℕ → Prop} (cross : Cross n f g) (u v : ℝ) :
    2*u*v*urn h n j m f*urn h n k m g ≤
      r*u^2*variance (urn h n j m f)+s*v^2*variance (urn h n k m g) := by
  induction n generalizing j k m f g r s with
  | zero =>
    have e : f ∅ → g ∅ → False := fun a b =>
      cross ∅ ∅ (empty_subset _) (empty_subset _) a b (disjoint_empty_left _)
    simp only [urn,variance]
    split_ifs <;> simp_all
  | succ n ih =>
    obtain ⟨lt,rt,neither⟩ := cross_step cross
    have z := hn n
    have pj := show 0 < m-j by linarith
    have pk := show 0 < m-k by linarith
    obtain ⟨p,q,w,left,right⟩ := downstream _ z jp kp jk rel
    have L : 0 < r*(m-j)/(m-j+h n) := by positivity
    have H : 0 < s*(m-k)/(m-k+h n) := by positivity
    rw [urn,urn]
    exact merge jp kp jk rp rel left right
      (ih jp kp (by linarith) L H p neither)
      (ih (add_pos_of_pos_of_nonneg jp z) kp (by linarith) rp
        (mul_pos H (div_pos (add_pos_of_pos_of_nonneg jp z) jp)) q lt)
      (ih jp (add_pos_of_pos_of_nonneg kp z) (by linarith)
        (mul_pos L (div_pos (add_pos_of_pos_of_nonneg kp z) kp)) sp w rt)

end
end UBallot

open UBallot
theorem ulam_urn_odds {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i) {n : ℕ} {j k m : ℝ}
    (jp : 0 < j) (kp : 0 < k) (jk : j+k ≤ m)
    {f g : Finset ℕ → Prop} (cross : UBallot.Cross n f g) :
    let a := UBallot.urn h n j m f
    let b := UBallot.urn h n k m g
    a*b ≤ (j*k/((m-j)*(m-k)))*(1-a)*(1-b) := by
  intro a b
  let R := j*k/((m-j)*(m-k))
  have pos := mul_pos (show 0 < m-j by linarith) (show 0 < m-k by linarith)
  have rel : 1*R*(m-j)*(m-k) = j*k := by
    rw [one_mul,mul_assoc]
    exact div_mul_cancel₀ _ pos.ne'
  have rpos := div_pos (mul_pos jp kp) pos
  have calcS (u v) : 2*u*v*a*b ≤ 1*u^2*variance a+R*v^2*variance b :=
    urn_scales hn jp kp jk zero_lt_one rpos rel cross u v
  obtain ⟨an,al⟩ : 0 ≤ a ∧ a ≤ 1 := urn_ok hn jp (by linarith) n f
  obtain ⟨bn,bl⟩ : 0 ≤ b ∧ b ≤ 1 := urn_ok hn kp (by linarith) n g
  rcases (mul_nonneg an bn).eq_or_lt with e|e
  · rw [← e]
    exact mul_nonneg (mul_nonneg rpos.le (sub_nonneg.mpr al)) (sub_nonneg.mpr bl)
  have ap := pos_of_mul_pos_left e bn
  have va : 0 < variance a := by
    apply mul_pos ap
    apply sub_pos.mpr
    rcases al.eq_or_lt with he|he
    · exfalso
      have z := calcS (R*variance b+1) (a*b)
      have zero : variance a = 0 := by simp [variance,he]
      rw [zero] at z
      have p : 0 < (R*variance b+2)*(a*b)^2 :=
        mul_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg rpos.le (mul_nonneg bn (sub_nonneg.mpr bl))) (by norm_num))
          (sq_pos_of_pos e)
      linarith only [z,p]
    exact he
  have t := calcS (a*b) (variance a)
  apply le_of_mul_le_mul_left _ (mul_pos va e)
  change _ ≤ _ * (R * _ * _)
  unfold variance at t ⊢
  linarith only [t]

open Finset
open scoped Classical BigOperators
namespace UBallot
noncomputable section
variable {I : Type} [Fintype I]

def gain (a z : I → ℝ) (t : ℝ) := ∑ i, if t < a i then z i else 0

lemma layer (a z : I → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧ ∑ i, a i * z i ≤ gain a z t := by
  let T := ∑ i, a i*z i
  by_contra! no
  have edge (S : Finset ℝ) :
      ∀ b : ℝ, 0 < b → b ≤ 1 → (∀ i, 0 < a i → a i < b → a i ∈ S) →
        (∑ i, min b (a i)*z i) < b*T := by
    induction S using Finset.strongInductionOn
    · rename_i S ih
      intro b bp bu covers
      let L := insert (0:ℝ) (S.filter fun x => 0 < x ∧ x < b)
      have lne : L.Nonempty := ⟨0,mem_insert_self ..⟩
      let d := L.max' lne
      have dm : d ∈ L := L.max'_mem lne
      have dn : 0 ≤ d := L.le_max' _ (mem_insert_self ..)
      have db : d < b := by
        rcases mem_insert.mp dm with h|h
        · rwa [h]
        exact (mem_filter.mp h).2.2
      have low : (∑ i, min d (a i)*z i) ≤ d*T := by
        rcases dn.eq_or_lt with h|h
        · simp only [← h, min_eq_left (ha _).1,zero_mul,sum_const_zero,le_refl]
        have ds : d ∈ S := (mem_filter.mp ((mem_insert.mp dm).resolve_left h.ne')).1
        exact (ih (S.erase d) (erase_ssubset ds) d h (db.le.trans bu)
          (fun i pi lt => mem_erase.mpr ⟨lt.ne,covers i pi (lt.trans db)⟩)).le
      have step : (∑ i, min b (a i)*z i) =
          (∑ i, min d (a i)*z i) + (b-d)*gain a z d := by
        unfold gain
        rw [mul_sum,← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        by_cases e : d < a i
        · have l : b ≤ a i := by
            by_contra! h
            have pi := dn.trans_lt e
            exact e.not_ge (L.le_max' _ (mem_insert_of_mem
              (mem_filter.mpr ⟨covers i pi h,pi,h⟩)))
          rw [if_pos e,min_eq_left l,min_eq_left e.le]
          ring
        rw [if_neg e,min_eq_right (le_of_not_gt e),min_eq_right ((le_of_not_gt e).trans db.le)]
        ring
      rw [step]
      have v : gain a z d < T := no d dn (db.trans_le bu)
      linarith only [low,mul_lt_mul_of_pos_left v (sub_pos.mpr db)]
  have bound := edge (univ.image a) 1 zero_lt_one le_rfl (fun i _ _ => mem_image_of_mem a (mem_univ i))
  have simpmin (i) : min 1 (a i) = a i := min_eq_right (ha i).2
  simp only [simpmin,one_mul] at bound
  exact (lt_irrefl T) bound

def turn (p a : ℝ) : ℝ := if p < a then (a-p)/(1-p) else (p-a)/p
def changeTo (p a : ℝ) : ℝ := if p < a then 1 else 0

lemma basic {p a : ℝ} (hp : 0 < p) (_h : p ≤ 1) (an : 0 ≤ a) (al : a ≤ 1) :
    0 ≤ turn p a ∧ turn p a ≤ 1 ∧ p + turn p a * (changeTo p a - p) = a := by
  unfold turn changeTo
  by_cases e : p < a
  · have vp := sub_pos.mpr (e.trans_le al)
    rw [if_pos e,if_pos e,div_mul_cancel₀ _ vp.ne']
    exact ⟨div_nonneg (by linarith) vp.le, (div_le_iff₀ vp).mpr (by linarith),by ring⟩
  rw [if_neg e,if_neg e,zero_sub,mul_neg,div_mul_cancel₀ _ hp.ne']
  exact ⟨div_nonneg (by linarith) hp.le,(div_le_iff₀ hp).mpr (by linarith),by ring⟩

lemma charge {p q a b : ℝ} (hp : 0 < p) (pl : p < 1) (hq : 0 < q) (pq : p+q ≤ 1)
    (bn : 0 ≤ b)
    (cap : a*b ≤ (p*q/((1-p)*(1-q)))*(1-a)*(1-b)) (pa : p < a) :
    b < q ∧ turn p a ≤ turn q b := by
  have u := sub_pos.mpr pl
  have v : 0 < 1-q := by linarith
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ (mul_pos u v)] at cap
  have step : b*(1-p) ≤ q*(1-a) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [cap, mul_nonneg (mul_nonneg (sub_nonneg.mpr pa.le) (sub_nonneg.mpr pq)) bn]
  have l : b < q := by
    apply lt_of_mul_lt_mul_right _ u.le
    linarith only [step,mul_lt_mul_of_pos_left pa hq]
  refine ⟨l,?_⟩
  rw [turn,turn,if_pos pa,if_neg l.not_gt,div_le_div_iff₀ u hq]
  linarith only [step]

end
end UBallot

open Finset UBallot
open scoped Classical BigOperators

theorem ulam_urn_envelope {I : Type} [Fintype I] (edge : I → I → Prop)
    (n : ℕ) (m : ℝ) (w j : I → ℝ) (h : ℕ → ℝ) (f : I → Finset ℕ → Prop)
    (hn : ∀ i, 0 ≤ h i) (hj : ∀ i, 0 < j i ∧ j i ≤ m)
    (caps : ∀ i l, edge i l → j i + j l ≤ m)
    (validPair : ∀ i l, edge i l → UBallot.Cross n (f i) (f l)) :
    ∃ g : I → ℝ, (∀ i, g i = 0 ∨ g i = 1 ∨ g i = j i / m) ∧
      (∀ i l, edge i l → g i = 1 → g l = 0) ∧
      (∑ i, w i * UBallot.urn h n (j i) m (f i)) ≤ ∑ i, w i * g i := by
  let p (i : I) := j i / m
  let a (i : I) := urn h n (j i) m (f i)
  have hp (i : I) : 0 < p i ∧ p i ≤ 1 := by
    have mp := (hj i).1.trans_le (hj i).2
    exact ⟨div_pos (hj i).1 mp,(div_le_one mp).mpr (hj i).2⟩
  have valid (i : I) : 0 ≤ a i ∧ a i ≤ 1 := urn_ok hn (hj i).1 (hj i).2 n (f i)
  have cap (i l : I) (il : edge i l) : p i + p l ≤ 1 ∧
      a i*a l ≤ (p i*p l/((1-p i)*(1-p l)))*(1-a i)*(1-a l) := by
    have mp := (hj i).1.trans_le (hj i).2
    have pi := show 0 < m-j i by linarith only [caps i l il, (hj l).1]
    have pl := show 0 < m-j l by linarith only [caps i l il, (hj i).1]
    have rat : p i*p l/((1-p i)*(1-p l)) = j i * j l / ((m-j i)*(m-j l)) := by
      unfold p
      rw [show 1-j i/m = (m-j i)/m by field_simp,
        show 1-j l/m = (m-j l)/m by field_simp]
      field_simp
    rw [rat]
    exact ⟨by unfold p; rw [← add_div]; exact (div_le_one mp).mpr (caps i l il),
      ulam_urn_odds hn (hj i).1 (hj l).1 (caps i l il) (validPair i l il)⟩
  let d (i : I) := turn (p i) (a i)
  let z (i : I) := w i * (changeTo (p i) (a i) - p i)
  have ok (i) := basic (hp i).1 (hp i).2 (valid i).1 (valid i).2
  obtain ⟨t,_,_,pay⟩ := layer d z (fun i => ⟨(ok i).1,(ok i).2.1⟩)
  let g (i) := if t < d i then changeTo (p i) (a i) else p i
  change ∃ g : I → ℝ, (∀ i, g i = 0 ∨ g i = 1 ∨ g i = p i) ∧ _
  refine ⟨g,?_,?_,?_⟩
  · intro i
    unfold g changeTo
    split_ifs <;> simp
  · intro i j ij yes
    obtain ⟨c,bound⟩ := cap i j ij
    have pl : p i < 1 := by linarith only [c,(hp j).1]
    have hit : t < d i := by
      by_contra h
      rw [show g i = p i from if_neg h] at yes
      exact pl.ne yes
    have pa : p i < a i := by
      by_contra h
      simp [g,hit,changeTo,h] at yes
    obtain ⟨l,k⟩ := charge (a:=a i) (b:=a j) (hp i).1 pl (hp j).1 c
      (valid j).1 bound pa
    have forced : t < d j := hit.trans_le k
    simp [g,forced,changeTo,l.not_gt]
  · have l (i : I) : w i * a i = d i * z i + w i * p i := by
      have q : p i + d i * (changeTo (p i) (a i) - p i) = a i := (ok i).2.2
      unfold z
      linarith only [congrArg (fun r : ℝ => w i * r) q]
    have r (i : I) : w i * g i = (if t < d i then z i else 0) + w i * p i := by
      unfold g z
      split <;> ring
    change (∑ i, w i * a i) ≤ _
    simp_rw [l,r]
    rw [sum_add_distrib,sum_add_distrib]
    exact add_le_add pay le_rfl

open UBound UBallot Finset
open scoped Classical BigOperators

namespace UBallot

lemma off_bound {n d : ℕ} {x : Fin n} {a b u v : Word n}
    (hu : Same u a (univ \ {x})) (hv : Same v b (univ \ {x}))
    (pair : n - d ≤ ulam_lcs n a b) :
    UBound.dist u v (univ \ {x}) ≤ d := by
  let S : Pool n := univ \ {x}
  have zero (a b : Word n) (h : Same a b S) : UBound.dist a b S ≤ 0 := by
    apply le_trans (dist_le (U:=∅) (h.mono sdiff_subset))
    simp
  have lo := dist_mono a b (subset_univ S)
  have mid := dist_of_lcs pair
  change UBound.dist u v S ≤ d
  have head := dist_triangle u a v S
  have tail := dist_triangle a b v S
  have l := zero u a hu
  have r := zero b v hv.symm
  omega

lemma off_extend {n d : ℕ} {x : Fin n} {a b u v : Word n}
    (hu : Same u a (univ \ {x})) (hv : Same v b (univ \ {x}))
    (lt : UBound.dist u v (univ \ {x}) < d) :
    n - d ≤ ulam_lcs n a b := by
  obtain ⟨D,_,h,l⟩ := deletion u v (univ \ {x})
  have ok : Same a b (univ \ (D ∪ {x})) := by
    have sub : univ \ (D ∪ {x}) ⊆ (univ \ {x}) \ D := by
      intro y
      simp only [mem_sdiff,mem_union,mem_univ]
      tauto
    have sub' := sub.trans sdiff_subset
    exact (hu.symm.mono sub').trans ((l.mono sub).trans (hv.mono sub'))
  have cost := dist_le ok
  rw [dist_univ] at cost
  have sz := card_union_le D {x}
  rw [card_singleton] at sz
  omega

end UBallot

set_option maxHeartbeats 800000 in

theorem ulam_insertion_votes {I : Type} [Fintype I] {n d : ℕ} (hd : d+2 < n)
    (x : Fin n) (b : I → Word n) (F K : I → Fam n)
    (memF : ∀ i, b i ∈ F i) (sub : ∀ i, F i ⊆ K i)
    (full : ∀ i, (K i).card = n)
    (same : ∀ i, ∀ a ∈ K i, Same a (b i) (univ \ {x}))
    (anti : ∀ i j, ∀ a ∈ F i, ∀ c ∈ F j, n-d ≤ ulam_lcs n a c)
    (r : ℕ) (h : ℕ → ℝ) (hn : ∀ l, 0 ≤ h l)
    (w : I → ℝ) (f : I → Finset ℕ → Prop)
    (cross : ∀ i j, UBound.dist (b i) (b j) (univ \ {x}) = d →
      UBallot.Cross r (f i) (f j)) :
    ∃ G : I → Fam n,
      (∀ i, G i = ∅ ∨ G i = K i ∨ G i = F i) ∧
      (∀ i j, ∀ a ∈ G i, ∀ c ∈ G j, n-d ≤ ulam_lcs n a c) ∧
      (∑ i, w i * UBallot.urn h r (F i).card n (f i)) ≤
        ∑ i, w i * ((G i).card / (n:ℝ)) := by
  let edge (i j : I) := UBound.dist (b i) (b j) (univ \ {x}) = d
  let sizes (i : I) : ℝ := (F i).card
  have ok (i) : 0 < sizes i ∧ sizes i ≤ n := by
    unfold sizes
    have hi := (card_le_card (sub i)).trans (full i).le
    have lo := card_pos.mpr (show (F i).Nonempty from ⟨_,memF i⟩)
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  have caps (i j : I) (e : edge i j) : sizes i + sizes j ≤ n := by
    have h := ulam_insertion_card_bound (x:=x) (a:=b i) (b:=b j) (d:=d)
      (F i) (F j) ⟨_,memF i⟩ ⟨_,memF j⟩
      (fun a ha => same i a (sub i ha)) (fun a ha => same j a (sub j ha)) e (anti i j)
    unfold sizes
    exact_mod_cast h.trans hd.le
  obtain ⟨g,rangeG,ban,weight⟩ := ulam_urn_envelope edge r n w sizes h f hn ok caps cross
  let G (i : I) := if g i = 0 then (∅ : Fam n) else if g i = 1 then K i else F i
  have ne (i : I) (a : Word n) (ha : a ∈ G i) : g i ≠ 0 := by
    intro h
    simp [G,h] at ha
  have contained (i : I) (a : Word n) (ha : a ∈ G i) : a ∈ K i := by
    have nn := ne i a ha
    by_cases h : g i = 1
    · simpa [G,h] using ha
    exact sub i (by simpa [G,h,nn] using ha)
  have retain (i j : I) (e : edge i j) (a c : Word n) (ha : a ∈ G i) (hc : c ∈ G j) :
      a ∈ F i := by
    have h : g i ≠ 1 := fun l => ne j c hc (ban i j e l)
    simpa [G,h,ne i a ha] using ha
  refine ⟨G,?_,?_,weight.trans ?_⟩
  · intro i
    unfold G
    split_ifs <;> simp
  · intro i j a ha c hc
    have l := (same i a (contained i a ha)).symm
    have t := (same j c (contained j c hc)).symm
    have bound := off_bound (Same.refl (b i) (univ \ {x})) (Same.refl (b j) (univ \ {x}))
      (anti i j _ (memF i) _ (memF j))
    rcases bound.eq_or_lt with e|e
    · have rev : edge j i := (dist_symm _ _ _).trans e
      exact anti i j a (retain i j e a c ha hc) c (retain j i rev c a hc ha)
    exact off_extend l t e
  · apply le_of_eq
    refine sum_congr rfl fun i _ => ?_
    have np : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    by_cases z : g i = 0
    · simp [G,z]
    by_cases t : g i = 1
    · simp [G,t,full,np]
    have u := ((rangeG i).resolve_left z).resolve_left t
    simp only [G,if_neg z,if_neg t]
    rw [u]
