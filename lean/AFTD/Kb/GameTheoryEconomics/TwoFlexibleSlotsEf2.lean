import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AntipodalCubeCrossingParity
import AFTD.Kb.GameTheoryEconomics.TwoSlotWelfareFourPoint
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# two_flexible_slots_ef2

Topic: fair_division   Node: 3d9dd6c237fc

Provenance: original. Related work: OP-4563, IN-2947. Related to the assignment characterization in arXiv:2610.14994, Theorem 2.1, and the secretive-agent problem (https://cdn.aaai.org/ojs/3995/3995-13-7054-1-10-20190704.pdf). Experiments 83414 and 83456.

Consider n agents, two distinct slot indices a and b, arbitrary real weights w(i,k) for giving a fixed slot k to agent i, and monotone nonnegative valuations v on subsets of m goods. There is a subset S with the following property for both T = S and T = Sᶜ. For every permutation π assigning agents to slots, there is a subset R of T of size at most two and a permutation σ with σ(a) = π(a). The sum of weights at all slots other than a,b under π plus the value of T minus R to π(b) is at most the sum of weights at all slots other than a,b under σ plus the value of the complement of T to σ(b).
-/

set_option maxHeartbeats 2500000
namespace CircleOrder
open Finset

variable {n : ℕ}

lemma line (D : Fin n → Fin n → ℝ) (sym : ∀ i j, D i j = D j i)
    (S : Finset (Fin n))
    (ultra : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      D i k ≤ max (D i j) (D j k)) :
    ∃ t : Fin n → ℕ, Set.InjOn t ↑S ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, t i < t j → t j < t k →
        D i j ≤ D i k ∧ D j k ≤ D i k := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases few : ∀ i ∈ S, ∀ j ∈ S, i = j
    · refine ⟨fun i => i.val, fun _ _ _ _ e => Fin.ext e, ?_⟩
      intro i hi j hj k hk ij jk
      exact ((ne_of_lt ij) (congrArg Fin.val (few i hi j hj))).elim
    let F := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have non : F.Nonempty := by
      push Not at few
      obtain ⟨i,hi,j,hj,ij⟩ := few
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij⟩⟩
    obtain ⟨⟨x,a⟩,u,best⟩ := exists_min_image F (fun p => D p.1 p.2) non
    have hx : x ∈ S := (mem_product.mp (mem_filter.mp u).1).1
    have ha : a ∈ S := (mem_product.mp (mem_filter.mp u).1).2
    have xa : x ≠ a := (mem_filter.mp u).2
    have low (i j) (hi : i ∈ S) (hj : j ∈ S) (ij : i ≠ j) : D x a ≤ D i j :=
      best (i,j) (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij⟩)
    have twin (j) (hj : j ∈ S) (xj : x ≠ j) (aj : a ≠ j) : D x j = D a j := by
      apply le_antisymm
      · exact (ultra x hx a ha j hj xa xj aj).trans (max_le (low a j ha hj aj) le_rfl)
      · refine (ultra a ha x hx j hj xa.symm aj xj).trans (max_le ?_ le_rfl)
        rw [sym a x]
        exact low x j hx hj xj
    obtain ⟨s,inj,sorted⟩ := ih (S.erase x) (erase_ssubset hx)
      (fun i hi j hj k hk => ultra i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
        k (mem_of_mem_erase hk))
    let p := fun i => if i = x then a else i
    let t := fun i => 2 * s (p i) + if i = x then 1 else 0
    have inside (i) (hi : i ∈ S) : p i ∈ S.erase x := by
      by_cases h : i = x
      · rw [show p i = a from if_pos h]
        exact mem_erase.mpr ⟨xa.symm,ha⟩
      · rw [show p i = i from if_neg h]
        exact mem_erase.mpr ⟨h,hi⟩
    have width (i) : 2 * s (p i) ≤ t i ∧ t i ≤ 2 * s (p i) + 1 := by
      unfold t
      split <;> omega
    have project (i j) (lt : t i < t j) : s (p i) ≤ s (p j) := by
      have li := (width i).1
      have rj := (width j).2
      omega
    have collapsed (i j) (ne : i ≠ j) (h : p i = p j) : D i j = D x a := by
      by_cases ix : i = x
      · subst i
        have jx := ne.symm
        have aj : a = j := by simpa only [p,if_pos rfl,if_neg jx] using h
        rw [aj]
      have e : p i = i := if_neg ix
      by_cases jx : j = x
      · subst j
        have ia : i = a := by simpa only [p,if_neg ix,if_pos rfl] using h
        rw [ia,sym a x]
      exact (ne (e.symm.trans (h.trans (if_neg jx)))).elim
    have distinct (i j) (hi : i ∈ S) (hj : j ∈ S) (ne : p i ≠ p j) :
        D i j = D (p i) (p j) := by
      by_cases ix : i = x
      · subst i
        have xj : x ≠ j := fun e => ne (congrArg p e)
        rw [show p x = a from if_pos rfl, show p j = j from if_neg xj.symm] at ne ⊢
        exact twin j hj xj ne
      rw [show p i = i from if_neg ix] at ne ⊢
      by_cases jx : j = x
      · subst j
        rw [show p x = a from if_pos rfl] at ne ⊢
        exact (sym i x).trans ((twin i hi (Ne.symm ix) (Ne.symm ne)).trans (sym a i))
      rw [show p j = j from if_neg jx]
    refine ⟨t,?_,?_⟩
    · intro i hi j hj e
      have f : s (p i) = s (p j) := by
        have li := width i
        have rj := width j
        omega
      have g : p i = p j := inj (inside i hi) (inside j hj) f
      by_cases ix : i = x <;> by_cases jx : j = x
      · exact ix.trans jx.symm
      · simp only [t,if_pos ix,if_neg jx,f] at e
        omega
      · simp only [t,if_neg ix,if_pos jx,f] at e
        omega
      · simpa only [p,if_neg ix,if_neg jx] using g
    intro i hi j hj k hk ij jk
    have ik := lt_trans ij jk
    have diff : i ≠ k := fun h => (ne_of_lt ik) (congrArg t h)
    have pik : p i ≠ p k := by
      intro h
      have e := congrArg s h
      have li := (width i).1
      have rk := (width k).2
      omega
    have d := distinct i k hi hk pik
    by_cases eq : p i = p j
    · have h : p j ≠ p k := fun e => pik (eq.trans e)
      have ne : i ≠ j := fun e => (ne_of_lt ij) (congrArg t e)
      refine ⟨(collapsed i j ne eq).le.trans (low i k hi hk diff),?_⟩
      rw [distinct j k hj hk h,d,eq]
    by_cases eq' : p j = p k
    · have ne : j ≠ k := fun e => (ne_of_lt jk) (congrArg t e)
      refine ⟨?_,(collapsed j k ne eq').le.trans (low i k hi hk diff)⟩
      rw [distinct i j hi hj eq,d,eq']
    have v := sorted (p i) (inside i hi) (p j) (inside j hj) (p k) (inside k hk)
      (lt_of_le_of_ne (project i j ij) (fun e => eq (inj (inside i hi) (inside j hj) e)))
      (lt_of_le_of_ne (project j k jk) (fun e => eq' (inj (inside j hj) (inside k hk) e)))
    rw [distinct i j hi hj eq, distinct j k hj hk eq',d]
    exact v

lemma order (d : Fin n → Fin n → ℝ) (sym : ∀ i j, d i j = d j i)
    (pl : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k + d j l ≤ max (d i j + d k l) (d i l + d j k)) :
    ∃ t : Fin n → ℕ, Function.Injective t ∧
      ∀ i j k l, t i < t j → t j < t k → t k < t l →
        max (d i j + d k l) (d i l + d j k) ≤ d i k + d j l := by
  by_cases hn : 0 < n
  · let z : Fin n := ⟨0,hn⟩
    let D := fun i j => d i j - d i z - d j z
    let S := univ.erase z
    have ds (i j) : D i j = D j i := by
      unfold D
      linarith only [sym i j]
    have ultra : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
        D i k ≤ max (D i j) (D j k) := by
      intro i hi j hj k hk ij ik jk
      have h := pl i j k z ij ik (mem_erase.mp hi).1 jk (mem_erase.mp hj).1
        (mem_erase.mp hk).1
      rcases le_max_iff.mp h with h|h
      · exact le_max_of_le_left (by unfold D; linarith only [h])
      · exact le_max_of_le_right (by unfold D; linarith only [h])
    obtain ⟨s,inj,sorted⟩ := line D ds S ultra
    let t := fun i => if i = z then 0 else s i + 1
    have mem (i) (ne : i ≠ z) : i ∈ S := mem_erase.mpr ⟨ne,mem_univ _⟩
    have away (i j) (e : t i < t j) : j ≠ z := by
      intro h
      rw [show t j = 0 from if_pos h] at e
      exact Nat.not_lt_zero _ e
    have step (i j) (h : i ≠ z) (e : t i < t j) : s i < s j := by
      have h' := away i j e
      simpa [t,h,h'] using e
    refine ⟨t,?_,?_⟩
    · intro i j e
      by_cases iz : i = z <;> by_cases jz : j = z
      · exact iz.trans jz.symm
      · simp [t,iz,jz] at e
      · simp [t,iz,jz] at e
      · exact inj (mem i iz) (mem j jz) (by simpa [t,iz,jz] using e)
    intro i j k l ij jk kl
    have jz := away i j ij
    have kz := away j k jk
    have lz := away k l kl
    obtain ⟨u,v⟩ := sorted j (mem j jz) k (mem k kz) l (mem l lz)
      (step j k jz jk) (step k l kz kl)
    by_cases iz : i = z
    · subst i
      unfold D at u v
      exact max_le (by linarith only [v,sym z j,sym z k])
        (by linarith only [u,sym z k,sym z l])
    obtain ⟨a,b⟩ := sorted i (mem i iz) j (mem j jz) k (mem k kz)
      (step i j iz ij) (step j k jz jk)
    have tri := ultra i (mem i iz) k (mem k kz) l (mem l lz)
      (fun h => (ne_of_lt (lt_trans ij jk)) (congrArg t h))
      (fun h => (ne_of_lt (lt_trans (lt_trans ij jk) kl)) (congrArg t h))
      (fun h => (ne_of_lt kl) (congrArg t h))
    have first := add_le_add a v
    have second : D i l + D j k ≤ D i k + D j l := by
      rcases le_max_iff.mp tri with e|e
      · exact add_le_add e u
      linarith only [e,v,b]
    unfold D at first second
    exact max_le (by linarith only [first]) (by linarith only [second])
  refine ⟨fun i => i.val, fun _ _ e => Fin.ext e,?_⟩
  intro i
  exact (hn (Nat.zero_lt_of_lt i.isLt)).elim

end CircleOrder

namespace CrossChoice

structure Tip (n : ℕ) where
  row : Fin n
  key : Fin n
  value : ℝ
  distinct : key ≠ row

variable {n : ℕ} {d : Fin n → Fin n → ℝ} {t : Fin n → ℕ} {x y z w : Tip n}

def Beats (d : Fin n → Fin n → ℝ) (x y : Tip n) : Prop :=
  x.key ≠ y.row → d x.key y.row + y.value < d x.key x.row + x.value

lemma Beats.ne (hxz : Beats d x z) (hzx : Beats d z x) : x.row ≠ z.row := by
  intro e
  have a := hxz (e ▸ x.distinct : x.key ≠ z.row)
  have b := hzx (e.symm ▸ z.distinct : z.key ≠ x.row)
  rw [e] at a b
  linarith only [a,b]

noncomputable def D (d : Fin n → Fin n → ℝ) (x y : Tip n) : ℝ :=
  d x.row y.row + x.value + y.value

lemma D_swap (symm : ∀ i j, d i j = d j i) (x y : Tip n) : D d x y = D d y x := by
  unfold D
  rw [symm x.row y.row]
  ring

lemma Beats.bound (symm : ∀ i j, d i j = d j i)
    (four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k + d j l ≤ max (d i j + d k l) (d i l + d j k))
    (hxz : Beats d x z) (hxw : Beats d x w)
    (exz : x.row ≠ z.row) (exw : x.row ≠ w.row) (ezw : z.row ≠ w.row) :
    D d z w < max (D d x z) (D d x w) := by
  unfold D
  apply lt_max_iff.mpr
  by_cases h : x.key = z.row
  · left
    have g := hxw (h.symm ▸ ezw : x.key ≠ w.row)
    rw [h,symm z.row x.row] at g
    linarith only [g]
  have a := hxz h
  by_cases k : x.key = w.row
  · right
    rw [k,symm w.row z.row,symm w.row x.row] at a
    linarith only [a]
  have b := hxw k
  have c := four x.key z.row x.row w.row h x.distinct k exz.symm ezw exw
  rw [symm z.row x.row] at c
  rcases le_max_iff.mp c with g | g
  · right
    linarith only [a,g]
  · left
    linarith only [b,g]

lemma cross_sum {p q a b c e : ℝ}
    (h₁ : q < max a b) (h₂ : q < max c e) (h₃ : p < max a c) (h₄ : p < max b e) :
    p + q < max (a + e) (b + c) := by
  refine lt_of_not_ge fun h => ?_
  obtain ⟨u,v⟩ := max_le_iff.mp h
  rcases lt_max_iff.mp h₁ with A|A <;> rcases lt_max_iff.mp h₂ with B|B <;>
    rcases lt_max_iff.mp h₃ with C|C <;> rcases lt_max_iff.mp h₄ with E|E <;>
    linarith only [A,B,C,E,u,v]

lemma quad (symm : ∀ i j, d i j = d j i)
    (four : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k + d j l ≤ max (d i j + d k l) (d i l + d j k))
    (inj : Function.Injective t)
    (ord : ∀ i j k l, t i < t j → t j < t k → t k < t l →
      max (d i j + d k l) (d i l + d j k) ≤ d i k + d j l)
    (hxz : Beats d x z) (hxw : Beats d x w) (hyz : Beats d y z) (hyw : Beats d y w)
    (hzx : Beats d z x) (hzy : Beats d z y) (hwx : Beats d w x) (hwy : Beats d w y) :
    Bool.xor (Bool.xor (decide (t x.row < t z.row)) (decide (t x.row < t w.row)))
      (Bool.xor (decide (t y.row < t z.row)) (decide (t y.row < t w.row))) = false := by
  by_cases xy : x.row = y.row
  · simp [xy]
  by_cases zw : z.row = w.row
  · simp [zw]
  have xz := hxz.ne hzx
  have xw := hxw.ne hwx
  have yz := hyz.ne hzy
  have yw := hyw.ne hwy
  have h₁ := Beats.bound symm four hxz hxw xz xw zw
  have h₂ := Beats.bound symm four hyz hyw yz yw zw
  have h₃ := Beats.bound symm four hzx hzy xz.symm yz.symm xy
  have h₄ := Beats.bound symm four hwx hwy xw.symm yw.symm xy
  rw [D_swap symm z x,D_swap symm z y] at h₃
  rw [D_swap symm w x,D_swap symm w y] at h₄
  have gap : d x.row y.row + d z.row w.row <
      max (d x.row z.row + d y.row w.row) (d x.row w.row + d y.row z.row) := by
    apply lt_max_iff.mpr
    rcases lt_max_iff.mp (cross_sum h₁ h₂ h₃ h₄) with g|g
    · left
      unfold D at g
      linarith only [g]
    · right
      unfold D at g
      linarith only [g]
  have stop (i j k l : Fin n)
      (a : t i < t j) (b : t j < t k) (c : t k < t l)
      (g : d i k + d j l < max (d i j + d k l) (d i l + d j k)) : False :=
    g.not_ge (ord i j k l a b c)
  have ax := inj.ne xz
  have bx := inj.ne xw
  have ay := inj.ne yz
  have by' := inj.ne yw
  by_cases a : t x.row < t z.row <;> by_cases b : t x.row < t w.row <;>
    by_cases c : t y.row < t z.row <;> by_cases e : t y.row < t w.row <;>
    simp [a,b,c,e,Bool.xor]
  · exact stop x.row w.row y.row z.row b (by omega) c
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop x.row z.row y.row w.row a (by omega) e (by simpa only [symm] using gap)
  · exact stop y.row w.row x.row z.row e (by omega) a
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop w.row x.row z.row y.row (by omega) a (by omega)
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop y.row z.row x.row w.row c (by omega) b
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop z.row x.row w.row y.row (by omega) b (by omega)
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop w.row y.row z.row x.row (by omega) c (by omega)
      (by simpa only [symm,add_comm,max_comm] using gap)
  · exact stop z.row y.row w.row x.row (by omega) e (by omega)
      (by simpa only [symm,add_comm,max_comm] using gap)

end CrossChoice

namespace FlexPair
open Finset CrossChoice
variable {n m : ℕ}
abbrev Goods (m : ℕ) := Finset (Fin m)
abbrev Val (n m : ℕ) := Fin n → Goods m → ℝ

lemma split (a b : Fin n) (hab : a ≠ b) (v : Val n m)
    (hv : ∀ i, is_monotone_valuation (v i))
    (d : Fin n → Fin n → ℝ) (sym : ∀ i j, d i j = d j i)
    (pl : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      d i k + d j l ≤ max (d i j + d k l) (d i l + d j k)) :
    ∃ S : Goods m, ∀ T, T = S ∨ T = Sᶜ →
      ∀ i j, i ≠ j → ∃ R ⊆ T, R.card ≤ 2 ∧
        ∃ k, i ≠ k ∧ d i j + v j (T \ R) ≤ d i k + v k Tᶜ := by
  classical
  obtain ⟨t,inj,ord⟩ := CircleOrder.order d sym pl
  by_cases em : (univ : Goods m) = ∅
  · refine ⟨∅,fun T _ i j ne => ⟨∅,empty_subset _,by simp,j,ne,?_⟩⟩
    have eq : T = ∅ := Subset.antisymm ((subset_univ T).trans em.le) (empty_subset _)
    rw [eq]; simp [em]
  let Good := fun T : Goods m => ∀ i j, i ≠ j → ∃ R ⊆ T, R.card ≤ 2 ∧
    ∃ k, i ≠ k ∧ d i j + v j (T \ R) ≤ d i k + v k Tᶜ
  by_contra no
  have opp (X : Goods m) (h : Good X) : ¬ Good Xᶜ := by
    intro e
    apply no
    refine ⟨X,?_⟩
    rintro T (rfl|rfl)
    · exact h
    exact e
  have diff (X : Goods m) : X ≠ Xᶜ := by
    obtain ⟨g,hg⟩ := nonempty_iff_ne_empty.mpr em
    intro h
    have p := congrArg (fun S => g ∈ S) h
    simp only [mem_compl] at p
    tauto
  let num := Fintype.equivFin (Goods m)
  let s := fun X => decide (¬ Good X ∧ (Good Xᶜ ∨ num X < num Xᶜ))
  have hs (X) : s Xᶜ = !s X := by
    have ne := num.injective.ne (diff X)
    by_cases h : Good X
    · simp [s,h,opp X h]
    by_cases h' : Good Xᶜ
    · simp [s,h,h']
    rcases lt_or_gt_of_ne ne with lt|lt
    · simp [s,h,h',lt,lt.not_gt]
    simp [s,h,h',lt,lt.not_gt]
  have witness (X : Goods m) : ∃ q : Tip n, s X = true →
      (∀ R ⊆ X, R.card ≤ 2 → q.value ≤ v q.row (X \ R)) ∧
      (∀ k, q.key ≠ k → d q.key k + v k Xᶜ < d q.key q.row + q.value) := by
    by_cases e : s X = true
    · have bad : ¬ Good X := (of_decide_eq_true e).1
      unfold Good at bad
      push Not at bad
      obtain ⟨i,j,ne,loss⟩ := bad
      let M := X.powerset.filter fun R => R.card ≤ 2
      have init : ∅ ∈ M := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
      obtain ⟨R,mem,lo⟩ := exists_min_image M (fun D => v j (X \ D)) ⟨_,init⟩
      obtain ⟨sr,lim⟩ := mem_filter.mp mem
      exact ⟨⟨j,i,v j (X \ R),ne⟩,fun _ => ⟨fun D sub small =>
        lo _ (mem_filter.mpr ⟨mem_powerset.mpr sub,small⟩),
        loss R (mem_powerset.mp sr) lim⟩⟩
    exact ⟨⟨b,a,0,hab⟩,fun h => (e h).elim⟩
  choose q val using witness
  have beats (X Y : Goods m) (x : s X = true) (y : s Y = true)
      (small : (X ∩ Y).card ≤ 2) : Beats d (q X) (q Y) := by
    intro ne
    have weak := (val Y y).1 (X ∩ Y) (inter_subset_right) small
    have sub : Y \ (X ∩ Y) ⊆ Xᶜ := by
      intro i hi
      obtain ⟨hy,ni⟩ := mem_sdiff.mp hi
      exact mem_compl.mpr (fun hx => ni (mem_inter.mpr ⟨hx,hy⟩))
    exact lt_of_le_of_lt (add_le_add_right (weak.trans ((hv _).2 _ _ sub)) _)
      ((val X x).2 _ ne)
  have edge (X Y : Goods m) (x : s X = true) (y : s Y = false)
      (small : (X \ Y).card ≤ 2) : Beats d (q X) (q Yᶜ) ∧ Beats d (q Yᶜ) (q X) := by
    have z : s Yᶜ = true := by rw [hs,y]; rfl
    have t : (X ∩ Yᶜ).card ≤ 2 := by rwa [← sdiff_eq_inter_compl]
    exact ⟨beats X Yᶜ x z t,beats Yᶜ X z x (by rwa [inter_comm])⟩
  let g := fun X Y => decide (t (q X).row < t (q Yᶜ).row)
  refine antipodal_cube_crossing_parity s hs g ?_ ?_
  · intro X Y x y small
    have h := edge X Y x y small
    have ne := inj.ne (h.1.ne h.2)
    rcases lt_or_gt_of_ne ne with l|l <;> simp [g,l,l.not_gt]
  intro X Y Z W x y z w a₁ a₂ a₃ a₄
  obtain ⟨xz,zx⟩ := edge X Z x z a₁
  obtain ⟨xw,wx⟩ := edge X W x w a₂
  obtain ⟨yz,zy⟩ := edge Y Z y z a₃
  obtain ⟨yw,wy⟩ := edge Y W y w a₄
  exact CrossChoice.quad sym pl inj ord xz xw yz yw zx zy wx wy
end FlexPair



open Finset

theorem two_flexible_slots_ef2 {n m : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : Fin n → Fin n → ℝ) (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_monotone_valuation (v i)) :
    ∃ S : Finset (Fin m), ∀ T, T = S ∨ T = Sᶜ → ∀ π : Equiv.Perm (Fin n),
      ∃ R ⊆ T, R.card ≤ 2 ∧ ∃ σ : Equiv.Perm (Fin n), σ a = π a ∧
        (∑ k ∈ (univ.erase a).erase b, w (π k) k) + v (π b) (T \ R) ≤
        (∑ k ∈ (univ.erase a).erase b, w (σ k) k) + v (σ b) Tᶜ := by
  classical
  obtain ⟨d,sym,h,pl⟩ := two_slot_welfare_four_point w hab
  obtain ⟨S,s⟩ := FlexPair.split a b hab v hv d sym pl
  refine ⟨S,fun T e π => ?_⟩
  have ne := π.injective.ne hab
  obtain ⟨R,sub,small,k,nk,best⟩ := s T e _ _ ne
  obtain ⟨σ,p,q,val⟩ := (h _ _ nk).1
  refine ⟨R,sub,small,σ,p,?_⟩
  rw [q,← val]
  exact (add_le_add_left ((h _ _ ne).2 π rfl rfl) _).trans best
