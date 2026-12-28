import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mixed_manna_budget_sharp_six

Topic: fair_division   Node: e2920a35382a

Provenance: original. Related work: OP-13, arXiv:1807.10684 (two-agent EF1 and integral efficiency). IN-3215, testing joint utility thresholds with a floor on the center of the price square. Shared knapsack MMS, DOI 10.1007/s10878-025-01331-1 (two-agent lower bound 2/3 and impossibility above 93/95). For two leaves the bids of the outside agent serve as costs, and total cost minus its floor is the budget. Experiments 86643, 86652, 86655, 86664, 86668, 86671.

The notation MannaBudget.joint u v p K a b means that two disjoint subsets of the finite item set can be chosen, of combined cost at most K using item costs p, with value at least a to u on the first and at least b to v on the second. All rows are additive. Two claims hold together.
(1) For every natural m with m ≤ 5, all real rows u, v, p on Fin m and all real K, a, b, if MannaBudget.joint u u p K a a and MannaBudget.joint v v p K b b, then MannaBudget.joint u v p K a b. This part has no sign restriction.
(2) There exist u, v, p : Fin 6 → ℝ such that for every item i, 0 ≤ u i, 0 ≤ v i and 0 < p i. With budget 8, both MannaBudget.joint u u p 8 3 3 and MannaBudget.joint v v p 8 3 3 hold. For every real r, MannaBudget.joint u u p 8 r r implies r ≤ 3, and for every real r, MannaBudget.joint v v p 8 r r implies r ≤ 3. Also MannaBudget.joint u v p 8 2 3 holds. Finally for all real a and b, MannaBudget.joint u v p 8 a b implies a ≤ 2 or b ≤ 2.
-/

set_option maxHeartbeats 1300000
namespace MannaBudget
open Finset
variable {m : ℕ}
abbrev Row (m : ℕ) := Fin m → ℝ
abbrev Bag (m : ℕ) := Finset (Fin m)
noncomputable def val (v : Row m) (S : Bag m) := ∑ x ∈ S, v x

def joint (u v p : Row m) (K a b : ℝ) : Prop :=
  ∃ A B : Bag m, Disjoint A B ∧ val p A + val p B ≤ K ∧ a ≤ val u A ∧ b ≤ val v B

theorem plus {A B : Bag m} (d : Disjoint A B) (p : Row m) :
    val p (A ∪ B) = val p A + val p B := sum_union d

theorem remove {A B : Bag m} (h : A ⊆ B) (p : Row m) :
    val p (B \ A) + val p A = val p B := sum_sdiff h

theorem reverse {u v p : Row m} {K a b : ℝ} (h : joint u v p K a b) :
    joint v u p K b a := by
  obtain ⟨A,B,d,l,e,f⟩ := h
  exact ⟨B,A,d.symm,by linarith,f,e⟩

variable {u v p : Row m} {K a b : ℝ} {A B C D : Bag m}

theorem private_two (no : ¬ joint u v p K a b) (d : Disjoint A B)
    (c : val p A + val p B ≤ K) (l : a ≤ val u A) (r : a ≤ val u B)
    (hh : val p C ≤ K) (vv : 2*b ≤ val v C) :
    1 < ((A ∪ B) \ C).card := by
  have outside (X Y : Bag m) (dx : Disjoint X Y) (cx : val p X + val p Y ≤ K)
      (lx : a ≤ val u X) (ly : a ≤ val u Y) : ∃ t ∈ X, t ∉ C := by
    by_contra! h
    have sub : X ⊆ C := fun i hi => h i hi
    by_cases e : b ≤ val v X
    · exact no ⟨Y,X,dx.symm,by linarith,ly,e⟩
    exact no ⟨X,C \ X,disjoint_sdiff,by linarith [remove sub p],lx,
      by linarith [remove sub v]⟩
  obtain ⟨x,hx,nx⟩ := outside A B d c l r
  obtain ⟨y,hy,ny⟩ := outside B A d.symm (by linarith) r l
  refine one_lt_card.mpr ⟨x,mem_sdiff.mpr ⟨mem_union_left _ hx,nx⟩,y,
    mem_sdiff.mpr ⟨mem_union_right _ hy,ny⟩,?_⟩
  rintro rfl
  exact disjoint_left.mp d hx hy

theorem meet (no : ¬ joint u v p K a b)
    (c : val p A + val p B ≤ K) (l : a ≤ val u A) (r : a ≤ val u B)
    (d : val p C + val p D ≤ K) (s : b ≤ val v C) (t : b ≤ val v D) :
    ∃ x, (x ∈ A ∧ x ∈ C) ∨ (x ∈ B ∧ x ∈ D) := by
  by_contra! h
  have ac : Disjoint A C := disjoint_left.mpr (fun x hx hy => (h x).1 hx hy)
  have bd : Disjoint B D := disjoint_left.mpr (fun x hx hy => (h x).2 hx hy)
  by_cases f : val p A + val p C ≤ K
  · exact no ⟨A,C,ac,f,l,s⟩
  exact no ⟨B,D,bd,by linarith,r,t⟩

theorem five (hm : m ≤ 5) (x : joint u u p K a a) (y : joint v v p K b b) :
    joint u v p K a b := by
  by_contra no
  obtain ⟨A,B,ab,c,l,r⟩ := x
  obtain ⟨C,D,cd,d,s,t⟩ := y
  have p1 := private_two (C := C ∪ D) no ab c l r
      (by rw [plus cd]; exact d) (by rw [plus cd]; linarith)
  have p2 := private_two (C := A ∪ B) (fun h => no (reverse h)) cd d s t
      (by rw [plus ab]; exact c) (by rw [plus ab]; linarith)
  have lo : ((A ∪ B) ∩ (C ∪ D)).card ≤ 1 := by
    have e := card_sdiff_add_card_inter (A ∪ B) (C ∪ D)
    have f := card_sdiff_add_card_inter (C ∪ D) (A ∪ B)
    rw [inter_comm] at f
    have g := card_union_add_card_inter (A ∪ B) (C ∪ D)
    have top : ((A ∪ B) ∪ (C ∪ D)).card ≤ m := by
      simpa using card_le_univ ((A ∪ B) ∪ (C ∪ D))
    omega
  obtain ⟨x,hx⟩ := meet no c l r d s t
  obtain ⟨y,hy⟩ := meet no c l r (C := D) (D := C) (by linarith) t s
  have eq : x = y := by
    apply card_le_one.mp lo
    · simp only [mem_inter,mem_union]
      tauto
    simp only [mem_inter,mem_union]
    tauto
  subst y
  rcases hx with ⟨ha,hc⟩|⟨hb,hd⟩ <;> rcases hy with ⟨ha',hd'⟩|⟨hb',hc'⟩
  · exact disjoint_left.mp cd hc hd'
  · exact disjoint_left.mp ab ha hb'
  · exact disjoint_left.mp ab ha' hb
  exact disjoint_left.mp cd hc' hd

def w : Fin 3 → Fin 6 → ℤ :=
  ![![1,1,3,0,1,0], ![1,1,0,2,0,2], ![1,1,5,3,1,3]]
noncomputable def z (i : Fin 3) : Row 6 := fun j => (w i j : ℝ)
def bill (i : Fin 3) (S : Bag 6) := ∑ j ∈ S, w i j
theorem cast (i : Fin 3) (S : Bag 6) : val (z i) S = (bill i S : ℝ) := by
  simp only [z,val,bill,Int.cast_sum]

theorem at_three (i : Fin 3) (S T : Bag 6)
    (f : Disjoint S T ∧ bill 2 S + bill 2 T ≤ 8 ∧ 3 ≤ bill i S ∧ 3 ≤ bill i T) :
    joint (z i) (z i) (z 2) 8 3 3 := by
  refine ⟨S,T,f.1,?_,?_,?_⟩ <;> simp only [cast]
  · exact_mod_cast f.2.1
  · exact_mod_cast f.2.2.1
  exact_mod_cast f.2.2.2

theorem bound (i : Fin 3) (hi : i ≠ 2) (r : ℝ) (h : joint (z i) (z i) (z 2) 8 r r) :
    r ≤ 3 := by
  obtain ⟨A,B,d,_,a,b⟩ := h
  have total : ∀ i : Fin 3, i ≠ 2 → bill i univ = 6 := by decide +kernel
  have pos : ∀ i j, 0 ≤ w i j := by decide +kernel
  have e : val (z i) (A ∪ B) ≤ 6 := by
    rw [cast]
    have k : bill i (A ∪ B) ≤ bill i univ :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => pos i j)
    rw [total i hi] at k
    exact_mod_cast k
  rw [plus d] at e
  linarith

theorem stop (a b : ℝ) (h : joint (z 0) (z 1) (z 2) 8 a b) : a ≤ 2 ∨ b ≤ 2 := by
  have test : ∀ S : Bag 6, (2 < bill 0 S → (5 ≤ bill 2 S ∨
        (3 ≤ bill 2 S ∧ 0 ∈ S ∧ 1 ∈ S))) ∧
      (2 < bill 1 S → 4 ≤ bill 2 S) ∧
      (2 < bill 1 S → 0 ∉ S → 1 ∉ S → 6 ≤ bill 2 S) := by decide +kernel
  obtain ⟨S,T,d,c,l,r⟩ := h
  by_contra! hi
  simp only [cast] at c l r
  have e : 2 < bill 0 S := by exact_mod_cast (lt_of_lt_of_le hi.1 l)
  have f : 2 < bill 1 T := by exact_mod_cast (lt_of_lt_of_le hi.2 r)
  have k : bill 2 S + bill 2 T ≤ 8 := by exact_mod_cast c
  rcases (test S).1 e with g|⟨g,g0,g1⟩
  · linarith [(test T).2.1 f]
  linarith [(test T).2.2 f (disjoint_left.mp d g0) (disjoint_left.mp d g1)]

end MannaBudget
open MannaBudget

theorem mixed_manna_budget_sharp_six :
    (∀ (m : ℕ), m ≤ 5 → ∀ (u v p : Fin m → ℝ) (K a b : ℝ),
      MannaBudget.joint u u p K a a → MannaBudget.joint v v p K b b →
      MannaBudget.joint u v p K a b) ∧
    ∃ u v p : Fin 6 → ℝ,
      (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ 0 < p i) ∧
      MannaBudget.joint u u p 8 3 3 ∧ MannaBudget.joint v v p 8 3 3 ∧
      (∀ r, MannaBudget.joint u u p 8 r r → r ≤ 3) ∧
      (∀ r, MannaBudget.joint v v p 8 r r → r ≤ 3) ∧
      MannaBudget.joint u v p 8 2 3 ∧
      ∀ a b, MannaBudget.joint u v p 8 a b → a ≤ 2 ∨ b ≤ 2 := by
  refine ⟨fun _ hm _ _ _ _ _ _ => five hm,z 0,z 1,z 2,?_,?_,?_,
    bound 0 (by decide),bound 1 (by decide),?_,stop⟩
  · have test : ∀ i, 0 ≤ w 0 i ∧ 0 ≤ w 1 i ∧ 0 < w 2 i := by decide +kernel
    intro i
    unfold z
    exact_mod_cast test i
  · exact at_three 0 {2} {0,1,4} (by decide +kernel)
  · exact at_three 1 {0,3} {1,5} (by decide +kernel)
  refine ⟨{0,4},{1,3},by decide,?_,?_,?_⟩ <;> simp only [MannaBudget.cast]
  · have t : bill 2 {0,4} + bill 2 {1,3} ≤ 8 := by decide +kernel
    exact_mod_cast t
  · have t : 2 ≤ bill 0 {0,4} := by decide +kernel
    exact_mod_cast t
  have t : 3 ≤ bill 1 {1,3} := by decide +kernel
  exact_mod_cast t
