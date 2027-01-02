import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTwoStarOrders
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTransitiveChartCount
import AFTD.Kb.Tcs.UlamRelabelingAnticode

/-!
# ulam_unfold_cylinder

Topic: combinatorics   Node: 4ff1b35598d6

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

Let t ≥ 3, let F satisfy UBound.Anti F (n−t) and have at least n.descFactorial (n−t) words, and let S have t labels. Take labels x and y with y outside S. Suppose for each a in F either a or the word obtained by interchanging x and y in a has the same order on S as p. Then F is a cylinder prescribing an order on a set of t labels.
-/

set_option maxHeartbeats 1150000
open UBound Finset
namespace UFold
variable {n : ℕ} {x y : Fin n}

abbrev flipRow (x y : Fin n) (p : Word n) : Word n := Equiv.swap x y * p

lemma flipRow_twice (p : Word n) : flipRow x y (flipRow x y p) = p := by
  ext i
  simp [flipRow]

lemma flipped (p : Word n) (i : Fin n) :
    pos (flipRow x y p) (Equiv.swap x y i) = pos p i := by
  change (p.symm ((Equiv.swap x y) (Equiv.swap x y i))).val = (p.symm i).val
  simp

lemma fixed (p : Word n) {i : Fin n} (ix : i ≠ x) (iy : i ≠ y) :
    pos (flipRow x y p) i = pos p i := by
  simpa only [Equiv.swap_apply_of_ne_of_ne ix iy] using flipped (x:=x) (y:=y) p i

lemma preserve {a b : Word n} {S : Pool n} (h : Same a b S) :
    Same (flipRow x y a) (flipRow x y b) (S.image (Equiv.swap x y)) := by
  intro i hi j hj
  obtain ⟨i,h1,rfl⟩ := mem_image.mp hi
  obtain ⟨j,h2,rfl⟩ := mem_image.mp hj
  rw [flipped,flipped,flipped,flipped]
  exact h i h1 j h2

lemma swap_off (p : Word n) {S : Pool n} (nx : x ∉ S) (ny : y ∉ S) :
    Same (flipRow x y p) p S := by
  intro i hi j hj
  rw [fixed p (ne_of_mem_of_not_mem hi nx) (ne_of_mem_of_not_mem hi ny),
    fixed p (ne_of_mem_of_not_mem hj nx) (ne_of_mem_of_not_mem hj ny)]

lemma swap_mem (S : Pool n) (i : Fin n) :
    i ∈ S.image (Equiv.swap x y) ↔ Equiv.swap x y i ∈ S := by
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    simpa using hj
  intro h
  exact mem_image.mpr ⟨_,h,by simp⟩


-- Replace y by a copy of x, breaking ties by the original labels.
lemma adjacent (p : Word n) {S : Pool n} (xs : x ∈ S) (ny : y ∉ S) :
    ∃ a : Word n, Same a p S ∧ Same (flipRow x y a) p S ∧
      ¬ Same a (flipRow x y a) (insert y S) := by
  let k (i : Fin n) := if i = y then x else i
  obtain ⟨a,ha⟩ := UChart.realizing (fun i => pos p (k i))
  have test (i j) (ij : k i ≠ k j) : pos a i < pos a j ↔ pos p (k i) < pos p (k j) := by
    refine ⟨fun h => ?_,ha _ _⟩
    have ne : pos p (k i) ≠ pos p (k j) := fun e => ij (p.symm.injective (Fin.ext e))
    exact lt_of_not_ge fun g => (ha _ _ (lt_of_le_of_ne g ne.symm)).asymm h
  have normal (i) (hi : i ∈ S) : k i = i := if_neg (ne_of_mem_of_not_mem hi ny)
  have other (i) (hi : i ∈ S) : k (Equiv.swap x y i) = i := by
    by_cases e : i = x
    · simp [e,k]
    rw [Equiv.swap_apply_of_ne_of_ne e (ne_of_mem_of_not_mem hi ny),normal i hi]
  refine ⟨a,?_,?_,?_⟩
  · intro i hi j hj
    by_cases e : i = j
    · simp [e]
    simpa only [normal i hi,normal j hj] using test i j (by rwa [normal i hi,normal j hj])
  · intro i hi j hj
    by_cases e : i = j
    · simp [e]
    have key (z) : pos (flipRow x y a) z = pos a (Equiv.swap x y z) := by
      simpa using flipped (x:=x) (y:=y) a (Equiv.swap x y z)
    rw [key,key]
    simpa only [other i hi,other j hj] using test (Equiv.swap x y i) (Equiv.swap x y j)
      (by rwa [other i hi,other j hj])
  intro same
  have hs := same x (mem_insert_of_mem xs) y (mem_insert_self _ _)
  have one := flipped (x:=x) (y:=y) a x
  have two := flipped (x:=x) (y:=y) a y
  simp only [Equiv.swap_apply_left,Equiv.swap_apply_right] at one two
  have ne : pos a x ≠ pos a y := fun e =>
    ne_of_mem_of_not_mem xs ny (a.symm.injective (Fin.ext e))
  omega

end UFold
open UFold

theorem ulam_unfold_cylinder {n t : ℕ} (ht : 3 ≤ t) (F : Fam n) (ha : Anti F (n-t))
    (big : n.descFactorial (n-t) ≤ F.card) (x y : Fin n)
    (S : Pool n) (size : S.card = t) (ny : y ∉ S) (p : Word n)
    (folded : ∀ a ∈ F, Same a p S ∨ Same (Equiv.swap x y * a) p S) :
    ∃ T : Pool n, T.card = t ∧ ∃ w : Word n, F = cylinder w (univ \ T) := by
  classical
  by_cases xs : x ∈ S
  · let Q := insert y S
    have qsize : Q.card = t+1 := by rw [card_insert_of_notMem ny,size]
    have xs' : x ∈ Q := mem_insert_of_mem xs
    have ys : y ∈ Q := mem_insert_self _ _
    have shift : (S.image (Equiv.swap x y)) = Q.erase x := by
      ext i
      rw [swap_mem]
      by_cases e : i = x
      · simp [e,ny]
      by_cases f : i = y
      · simp [f,Q,(ne_of_mem_of_not_mem xs ny).symm,xs]
      simp [Q,Equiv.swap_apply_of_ne_of_ne e f,e,f]
    obtain ⟨a,ap,bp,diff⟩ := adjacent p xs ny
    have onY : Same a (flipRow x y a) (Q.erase y) := by
      rw [show Q.erase y = S from erase_insert ny]
      exact ap.trans bp.symm
    have onX : Same a (flipRow x y a) (Q.erase x) := by
      rw [← shift]
      simpa only [flipRow_twice] using preserve (x:=x) (y:=y) (bp.trans ap.symm)
    have count := ulam_two_star_orders Q x y xs' ys a _ diff onX onY F (by
      intro c hc
      rcases folded c hc with h|h
      · right
        rw [show Q.erase y = S from erase_insert ny]
        exact ap.trans h.symm
      left
      rw [← shift]
      simpa only [flipRow_twice] using preserve (x:=x) (y:=y) (bp.trans
        (show Same (flipRow x y c) p S from h).symm))
    obtain ⟨le,rig⟩ := ulam_twice_order_anticode ht Q qsize F ha (by omega)
    obtain ⟨z,hz,w,e⟩ := rig (le.antisymm big)
    exact ⟨Q.erase z,by rw [card_erase_of_mem hz,qsize,Nat.add_sub_cancel],w,e⟩
  have sub : F ⊆ cylinder p (univ \ S) := by
    intro a af
    apply mem_cylinder.mpr
    rw [show univ \ (univ \ S) = S by ext; simp]
    exact (folded a af).elim id fun h => (swap_off a xs ny).symm.trans h
  exact ⟨S,size,p,eq_of_subset_of_card_le sub (by
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,size]
    exact big)⟩
