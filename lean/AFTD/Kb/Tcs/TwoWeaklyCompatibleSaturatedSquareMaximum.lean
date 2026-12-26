import AFTD.Prelude
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSaturatedSquareBound
import AFTD.Kb.Tcs.SplitSidesTwoWeaklyCompatible
import AFTD.Kb.Tcs.SplitSidesProjectionLossAndSquares
import AFTD.Kb.Tcs.TwoWeaklyCompatibleSquareBound
import AFTD.Kb.Tcs.SplitSidesRunMiddleAttainment
import AFTD.Kb.Tcs.SplitSidesRunCompatibility
import AFTD.Kb.Tcs.SplitSidesPeripheralCard
import AFTD.Kb.Tcs.TwoWeaklyCompatibleUnionPeripheral
import AFTD.Kb.Tcs.SplitFourLabelExtremalOrder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_weakly_compatible_saturated_square_maximum

Topic: combinatorics   Node: f1149e39106b

Provenance: original. Related work: OP-3554. The forbidden configuration is from arXiv:2612.01710 §2. Uses the puncture method of Appendix A and the AFTD technique note 2026-12-13-op-2807-3 on sharp cardinalities. Theorem two_weakly_compatible_square_bound bounds the number of full squares in two directions. Experiments 79467 and 79489 identified the order in the AFTD two-run construction. The upper bound on the whole family under equality in that square bound is the new part.

For every natural number n at least 8, every 2-weakly compatible finite family S of subsets of Fin n and every three pairwise distinct labels x,y,r such that all members omit r and the iterated SplitPuncture.face of S first at x and then at y has cardinality n−2 satisfy |S| ≤ (3n²−11n+16)/2. Moreover there exist S,x,y,r satisfying these same conditions with equality. Each unordered split is represented by its side omitting r, and the empty side is permitted.
-/

namespace SplitOrder
open scoped Classical
open Finset SplitPuncture SplitRun SplitRun.Shape

variable {n : ℕ}

noncomputable def core (n : ℕ) : Finset (Finset (Fin n)) := by
  classical
  exact univ.filter (fun B => (∀ i ∈ B, (i : Fin n).val ≠ 0) ∧
    ∃ r ∈ rows, ∃ a b, limits r.2 (n-6) a b ∧ B = plot n r a b)

def small (hn : 8 ≤ n) :=
  (univ.erase (⟨0,by omega⟩ : Fin n)).powerset.filter (fun B => B.card ≤ 2 ∨ n-2 ≤ B.card)

noncomputable def wide (hn : 8 ≤ n) := core n ∪ small hn

lemma many (hn : 8 ≤ n) : split_sides_two_weakly_compatible (wide hn) ∧
    (∀ B ∈ wide hn, (⟨0,by omega⟩ : Fin n) ∉ B) ∧
    (3*n^2 - 11*n + 16)/2 ≤ (wide hn).card := by
  have g : split_sides_two_weakly_compatible (core n) := by
    apply split_sides_run_compatibility (by omega)
    intro B hb
    exact (mem_filter.mp hb).2.2
  have z : ∀ B ∈ small hn, B.card ≤ 2 ∨ n-2 ≤ B.card := fun _ h => (mem_filter.mp h).2
  refine ⟨two_weakly_compatible_union_peripheral _ _ g z,?_,?_⟩
  · intro B h
    rcases mem_union.mp h with h|h
    · exact fun u => (mem_filter.mp h).2.1 _ u rfl
    · exact fun u => notMem_erase _ _ (mem_powerset.mp (mem_filter.mp h).1 u)
  obtain ⟨m,b,c⟩ := middle_info hn
  have s : middle n ⊆ core n := by
    intro B hb
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_,c B hb⟩
    intro i hi e
    exact (b B hb).1 ((show i = ⟨0,by omega⟩ from Fin.ext e) ▸ hi)
  have d : Disjoint (middle n) (small hn) := by
    apply disjoint_left.mpr
    intro B h k
    have u := (b B h).2
    have v := z B k
    omega
  apply le_trans _ (card_le_card (show middle n ∪ small hn ⊆ wide hn from union_subset_union s Subset.rfl))
  rw [card_union_of_disjoint d,m]
  have p : (small hn).card = (n-1)*(n-2)/2+2*n := split_sides_peripheral_card n (by omega)
  have q : (n-1)*(n-2) + 3*n = n^2 + 2 := by
    obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le hn
    rw [h,show 8+u-1=7+u by omega,show 8+u-2=6+u by omega]
    ring
  have t : (n-6)^2 + 6*(n-6) + 6*n = n^2 := by
    have he : n-6+6 = n := by omega
    conv => rhs; rw [← he]
    nlinarith
  have := show 11*n ≤ 3*n^2 by nlinarith
  omega

def suffix (n j : ℕ) : Finset (Fin n) := univ.filter fun i => j ≤ i.val ∧ i.val ≠ 5

lemma wide_plot (hn : 8 ≤ n) {B : Finset (Fin n)} (bz : (⟨0,by omega⟩ : Fin n) ∉ B)
    (r : ℕ × Shape) (a b : ℕ) (hr : r ∈ rows) (hl : limits r.2 (n-6) a b)
    (e : B = plot n r a b) : B ∈ wide hn := by
  apply mem_union.mpr
  left
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_,r,hr,a,b,hl,e⟩
  intro i hi h
  exact bz ((show i = ⟨0,by omega⟩ from Fin.ext h) ▸ hi)
end SplitOrder

namespace SplitOrder
open Finset SplitPuncture SplitRun SplitRun.Shape SplitFour
variable {n : ℕ}

def enough (S : Finset (Finset (Fin n))) (x y : Fin n) (A : Finset (Fin n)) :=
  A ∈ S ∧ insert x A ∈ S ∧ rest x y \ A ∈ S ∧ insert x (rest x y \ A) ∈ S

lemma to_face {S : Finset (Finset (Fin n))} {x y r : Fin n} {A : Finset (Fin n)}
    (xy : x ≠ y) (rx : r ≠ x) (ry : r ≠ y) (ar : r ∉ A)
    (sx : x ∉ A) (sy : y ∉ A) (q : enough S x y A) :
    A ∈ face (face (S.image (turn univ r)) x) y := by
  obtain ⟨p,q,u,v⟩ := q
  have m : r ∈ rest x y \ A := by simp [rest_mem,rx,ry,ar]
  have e : turn univ r (insert x (rest x y \ A)) = insert y A := by
    rw [turn,if_pos (mem_insert_of_mem m)]
    ext i
    by_cases ix : i = x
    · subst i; simp [xy,sx]
    by_cases iy : i = y
    · subst i; simp [rest_mem,ix]
    simp [ix,iy,rest_mem]
  have f : turn univ r (rest x y \ A) = insert x (insert y A) := by
    rw [turn,if_pos m]
    ext i
    simp only [mem_sdiff,mem_univ,true_and,rest_mem,mem_insert]
    tauto
  refine mem_face.mpr ⟨mem_face.mpr ⟨?_,sx,?_⟩,sy,mem_face.mpr
    ⟨mem_image.mpr ⟨_,v,e⟩,by simp [xy,sx],mem_image.mpr ⟨_,u,f⟩⟩⟩
  · exact mem_image.mpr ⟨_,p,by simp [turn,ar]⟩
  · exact mem_image.mpr ⟨_,q,by simp [turn,rx,ar]⟩

lemma wide_small (hn : 8 ≤ n) {B : Finset (Fin n)}
    (bz : (⟨0,by omega⟩ : Fin n) ∉ B) (sz : B.card ≤ 2 ∨ n - 2 ≤ B.card) : B ∈ wide hn := by
  apply mem_union.mpr
  right
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun i hi => mem_erase.mpr
    ⟨ne_of_mem_of_not_mem hi bz,mem_univ _⟩),sz⟩

set_option maxHeartbeats 2500000 in
lemma enough_cut (hn : 8 ≤ n) (j : ℕ) (j2 : 2 ≤ j) (jn : j ≤ n) (j5 : j ≠ 5) :
    enough (wide hn) ⟨5,by omega⟩ ⟨0,by omega⟩ (suffix n j) := by
  let x : Fin n := ⟨5,by omega⟩
  let y : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  let t : Fin n := ⟨2,by omega⟩
  have eqb : rest x y \ suffix n 2 = {b} := by
    ext i
    simp [rest_mem,suffix,Fin.ext_iff,b,x,y]
    omega
  have eqt : rest x y \ suffix n 3 = {b,t} := by
    ext i
    simp [rest_mem,suffix,Fin.ext_iff,b,t,x,y]
    omega
  have xy : x ≠ y := by simp [x,y]
  have yx := xy.symm
  have u : y ∉ suffix n j := by simp [y,suffix]; omega
  have v : y ∉ insert x (suffix n j) := by simp [yx,u]
  have w : y ∉ rest x y \ suffix n j := by simp [rest_mem]
  have z : y ∉ insert x (rest x y \ suffix n j) := by simp [yx,w]
  change enough (wide hn) x y _
  have tiny : n - 2 ≤ (insert x (suffix n 2)).card := by
    have e : (insert x (suffix n 2))ᶜ = {y,b} := by
      ext i
      simp [x,y,b,Fin.ext_iff,suffix]
      omega
    have p := card_compl_add_card (insert x (suffix n 2))
    rw [e,Fintype.card_fin] at p
    have q : ({y,b} : Finset (Fin n)).card ≤ 2 := card_le_two
    omega
  rcases (show j = 2 ∨ j = 3 ∨ j = 4 ∨ 6 ≤ j by omega) with h|h|h|h
  · subst j
    refine ⟨wide_plot hn u (28,pre) 0 (n-6) (by decide) (by simp [limits]) ?_,
      wide_small hn v (.inr tiny),
      wide_small hn w (.inl (by rw [eqb]; simp)),
      wide_small hn z (.inl (by rw [eqb]; exact card_le_two))⟩
    all_goals
      ext i
      by_cases k : i.val < 6
      · interval_cases e : i.val <;>
          simp +decide [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,e]
      · simp [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,k] <;> omega
  · subst j
    refine ⟨wide_plot hn u (24,pre) 0 (n-6) (by decide) (by simp [limits]) ?_,
      wide_plot hn v (56,full) 0 (n-6) (by decide) (by simp [limits]) ?_,
      wide_small hn w (.inl (by rw [eqt]; exact card_le_two)),
      wide_plot hn z (38,zero) 0 0 (by decide) (by simp [limits]) ?_⟩
    all_goals
      ext i
      by_cases k : i.val < 6
      · interval_cases e : i.val <;>
          simp +decide [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,e]
      · simp [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,k] <;> omega
  · subst j
    refine ⟨wide_plot hn u (16,pre) 0 (n-6) (by decide) (by simp [limits]) ?_,
      wide_plot hn v (48,suf) 0 (n-6) (by decide) (by simp [limits]) ?_,
      wide_plot hn w (14,zero) 0 0 (by decide) (by simp [limits]) ?_,
      wide_plot hn z (46,tip) 0 0 (by decide) (by simp [limits]) ?_⟩
    all_goals
      ext i
      by_cases k : i.val < 6
      · interval_cases e : i.val <;>
          simp +decide [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,e]
      · simp [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,k] <;> omega
  · refine ⟨wide_plot hn u (0,seg) (j-6) (n-6) (by decide) (by simp [limits]; omega) ?_,
      wide_plot hn v (32,suf) (j-6) (n-6) (by decide) (by simp [limits]; omega) ?_,
      wide_plot hn w (30,pre) 0 (j-6) (by decide) (by simp [limits]; omega) ?_,
      wide_plot hn z (62,gap) (j-6) (n-6) (by decide) (by simp [limits]; omega) ?_⟩
    all_goals
      ext i
      by_cases k : i.val < 6
      · have no : ¬j ≤ i.val := by omega
        interval_cases e : i.val <;>
          simp +decide [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,e] <;> omega
      · simp [mem_plot,charAt,x,y,Fin.ext_iff,suffix,rest_mem,k] <;> omega

end SplitOrder

namespace SplitOrder
open Finset SplitPuncture

lemma sat_exists {n : ℕ} (hn : 8 ≤ n) :
    ∃ (S : Finset (Finset (Fin n))) (x y r : Fin n), x ≠ y ∧ r ≠ x ∧ r ≠ y ∧
      (∀ B ∈ S, r ∉ B) ∧ split_sides_two_weakly_compatible S ∧
      (face (face S x) y).card = n-2 ∧ S.card = (3*n^2 - 11*n + 16)/2 := by
  let x : Fin n := ⟨5,by omega⟩
  let y : Fin n := ⟨0,by omega⟩
  let r : Fin n := ⟨1,by omega⟩
  have xy : x ≠ y := by simp [x,y]
  have rx : r ≠ x := by simp [r,x]
  have ry : r ≠ y := by simp [r,y]
  let S := (wide hn).image (turn univ r)
  obtain ⟨p,q,u⟩ := many hn
  have hs : split_sides_two_weakly_compatible S := normalized p r
  have hr : ∀ B ∈ S, r ∉ B := miss _ _
  have eq : S.card = (wide hn).card :=
    turn_inj (fun _ _ => subset_univ _) q (mem_univ _) r
  have h : (face (face S x) y).card = n-2 := by
    refine le_antisymm (two_weakly_compatible_square_bound (by omega) S hs x y r xy rx ry hr) ?_
    let J := (Icc 2 n).erase 5
    have jc : J.card = n - 2 := by
      rw [show J = (Icc 2 n).erase 5 by rfl,card_erase_of_mem (by simp; omega),Nat.card_Icc]
      omega
    have less (i j : ℕ) (hi : i ∈ J) (hj : j ∈ J) (e : suffix n i = suffix n j) : j ≤ i := by
      simp only [J,mem_erase,mem_Icc] at hi hj
      by_cases l : i < n
      · let a : Fin n := ⟨i,l⟩
        have m : a ∈ suffix n i := by simp [suffix,a,hi.1]
        rw [e] at m
        exact (mem_filter.mp m).2.1
      omega
    have c : (J.image (suffix n)).card = n-2 := by
      rw [card_image_of_injOn,jc]
      exact fun i hi j hj e => le_antisymm (less j i hj hi e.symm) (less i j hi hj e)
    rw [←c]
    apply card_le_card
    intro B hb
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    simp only [J,mem_erase,mem_Icc] at hj
    apply to_face xy rx ry _ _ _ (enough_cut hn j hj.2.1 hj.2.2 hj.1)
    all_goals simp [suffix,x,r,y] <;> omega
  refine ⟨S,x,y,r,xy,rx,ry,hr,hs,h,?_⟩
  exact le_antisymm (two_weakly_compatible_saturated_square_bound hn S hs x y r xy rx ry hr h)
    (by rw [eq]; exact u)
end SplitOrder

theorem two_weakly_compatible_saturated_square_maximum (n : ℕ) (hn : 8 ≤ n) :
    (∀ (S : Finset (Finset (Fin n))), split_sides_two_weakly_compatible S →
      ∀ x y r : Fin n, x ≠ y → r ≠ x → r ≠ y → (∀ B ∈ S, r ∉ B) →
        (SplitPuncture.face (SplitPuncture.face S x) y).card = n-2 →
        S.card ≤ (3*n^2 - 11*n + 16)/2) ∧
    ∃ (S : Finset (Finset (Fin n))) (x y r : Fin n), x ≠ y ∧ r ≠ x ∧ r ≠ y ∧
      (∀ B ∈ S, r ∉ B) ∧ split_sides_two_weakly_compatible S ∧
      (SplitPuncture.face (SplitPuncture.face S x) y).card = n-2 ∧
      S.card = (3*n^2 - 11*n + 16)/2 := by
  exact ⟨two_weakly_compatible_saturated_square_bound hn,SplitOrder.sat_exists hn⟩
