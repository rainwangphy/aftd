import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOwnerOrderTransfer
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ef1_po_mixed_manna_signed_counts

Topic: fair_division   Node: ce6cdb874666

Provenance: original. Related work: IN-3334, OP-13, arXiv:1807.10684. Evidence for the common auxiliary row in the price-square approach, using an integer score that permits disagreement on ties. Compare ef1_po_mixed_manna_two_orderings, the identical and tertiary classes in arXiv:1911.11005, the scaled-identical case in arXiv:2608.20033 and the two item types of arXiv:2612.15762 section 7.

Take any finite set of agents with a designated agent k and any finite set of indivisible items. Utilities are additive with arbitrary real entries. Fix a common item score of +1 or −1 on each item. For every agent except k, whenever one bundle has strictly larger total score than another, its value is strictly larger as well. No restriction is made on the values of k, or on ties in the score for anyone. Then a complete Pareto efficient EF1 allocation exists, where EF1 means no envy after deleting at most one item total from the two bundles in each comparison.
-/

namespace MannaCount
open Finset MixedManna
set_option maxHeartbeats 1500000
variable {M N : Type} [Fintype M] [DecidableEq M] [DecidableEq N]
variable {u : M → ℤ} {v : N → M → ℝ} {k i j : N} {A : M → N}
def unit (u : M → ℤ) := ∀ t, u t = 1 ∨ u t = -1
def num (u : M → ℤ) (A : M → N) (i : N) := ∑ t ∈ allocation_bundle A i, u t
def refines (w : M → ℝ) (u : M → ℤ) :=
  ∀ S T : Finset M, (∑ t ∈ S, u t) < ∑ t ∈ T, u t →
    (∑ t ∈ S, w t) < ∑ t ∈ T, w t

def loss (v : N → M → ℝ) (A : M → N) (i j : N) :=
  value v A i i < value v A i j ∧
    ∀ t ∈ allocation_bundle A i ∪ allocation_bundle A j,
    (∑ g ∈ (allocation_bundle A i).erase t, v i g) <
      ∑ g ∈ (allocation_bundle A j).erase t, v i g

theorem swing (hu : unit u) (_ij : i ≠ j) (le : num u A i ≤ num u A j)
    (nz : num u A i < num u A j ∨ loss v A i j) :
    ∃ t, (A t = j ∧ u t = 1) ∨ (A t = i ∧ u t = -1) := by
  by_contra! neg
  have ni : num u A i = ((allocation_bundle A i).card : ℤ) := by
    unfold num
    calc
      _ = ∑ _t ∈ allocation_bundle A i, (1:ℤ) := by
        apply sum_congr rfl
        intro t ht
        exact (hu t).resolve_right ((neg t).2 (mem_filter.mp ht).2)
      _ = _ := by simp
  have nj : num u A j = -((allocation_bundle A j).card : ℤ) := by
    unfold num
    calc
      _ = ∑ _t ∈ allocation_bundle A j, (-1:ℤ) := by
        apply sum_congr rfl
        intro t ht
        exact (hu t).resolve_left ((neg t).1 (mem_filter.mp ht).2)
      _ = _ := by simp
  rcases nz with l|l
  · omega
  have a : allocation_bundle A i = ∅ := card_eq_zero.mp (by omega)
  have b : allocation_bundle A j = ∅ := card_eq_zero.mp (by omega)
  have e := l.1
  simp [value,a,b] at e

theorem update (A : M → N) (x : M) (l r : N) (u : M → ℤ) :
    num u (Function.update A x l) r =
      num u A r - (if A x = r then u x else 0) + (if l = r then u x else 0) := by
  simp only [num,allocation_bundle,sum_filter]
  rw [← add_sum_erase _ _ (mem_univ x),← add_sum_erase _ (fun t => if A t = r then u t else 0) (mem_univ x)]
  have f : (∑ t ∈ univ.erase x, if Function.update A x l t = r then u t else 0) =
      ∑ t ∈ univ.erase x, if A t = r then u t else 0 := by
    exact sum_congr rfl fun t h => by rw [Function.update_of_ne (mem_erase.mp h).1]
  rw [f, Function.update_self]
  omega

theorem shift (hu : unit u) (ij : i ≠ j) (le : num u A i ≤ num u A j)
    (nz : num u A i < num u A j ∨ loss v A i j) :
    ∃ B : M → N, num u B i = num u A i + 1 ∧ num u B j = num u A j - 1 ∧
      (∀ l, l ≠ i → l ≠ j → allocation_bundle B l = allocation_bundle A l) ∧
      (loss v A i j → value v A i i < value v B i j) := by
  obtain ⟨x,⟨hx,h⟩|⟨hx,h⟩⟩ := swing hu ij le nz
  · refine ⟨Function.update A x i,by simp [update,hx,ij.symm,h],
        by simp [update,hx,ij,h],?_,?_⟩
    · intro l li lj
      ext t
      by_cases xt : t = x <;> simp [allocation_bundle,xt,hx,li.symm,lj.symm]
    intro f
    have a : x ∈ allocation_bundle A j := mem_filter.mpr ⟨mem_univ _,hx⟩
    have b : x ∉ allocation_bundle A i := by simp [allocation_bundle,hx,ij.symm]
    have d := f.2 x (mem_union_right _ a)
    rw [erase_eq_of_notMem b] at d
    rw [change_owner,mute_value,if_pos hx,if_neg ij,add_zero]
    exact d.trans_eq (sum_erase_eq_sub a)
  refine ⟨Function.update A x j,by simp [update,hx,ij.symm,h],
    by simp [update,hx,ij,h,sub_eq_add_neg],?_,?_⟩
  · intro l li lj
    ext t
    by_cases xt : t = x <;> simp [allocation_bundle,xt,hx,li.symm,lj.symm]
  intro f
  have a : x ∈ allocation_bundle A i := mem_filter.mpr ⟨mem_univ _,hx⟩
  have b : x ∉ allocation_bundle A j := by simp [allocation_bundle,hx,ij]
  have d := f.2 x (mem_union_left _ a)
  rw [erase_eq_of_notMem b, sum_erase_eq_sub a] at d
  rw [change_owner,mute_value,if_neg (show A x ≠ j from hx.trans_ne ij),if_pos rfl]
  unfold value
  linarith

theorem smaller (hu : unit u) (r : refines (v i) u) (f : loss v A i j) :
    num u A i < num u A j := by
  have ij : i ≠ j := fun h => by subst j; exact (lt_irrefl _ f.1)
  have le : num u A i ≤ num u A j := le_of_not_gt fun z => (r _ _ z).not_ge f.1.le
  obtain ⟨B,_,dj,_,b⟩ := shift hu ij le (Or.inr f)
  have w : num u A i ≤ num u B j := le_of_not_gt fun z => (r _ _ z).not_ge (b f).le
  omega

theorem swapped (B : M → N) (i j r : N) :
    allocation_bundle (Equiv.swap i j ∘ B) r = allocation_bundle B (Equiv.swap i j r) := by
  ext t
  simp only [allocation_bundle,mem_filter,Function.comp_apply]
  rw [Equiv.swap_apply_eq_iff]

variable [Fintype N]
def budget (N : Type) [Fintype N] (u : M → ℤ) (x : ℤ) :=
  (∑ _i : N, x) ≤ ∑ t, u t

theorem total (u : M → ℤ) (A : M → N) :
    ∑ i, num u A i = ∑ t, u t := by
  simp only [num,allocation_bundle,sum_filter]
  rw [sum_comm]
  simp

theorem down {a b : ℤ} (h : a ≤ b) (e : budget N u b) : budget N u a :=
  (sum_le_sum (fun _ _ => h)).trans e

def evenRest (u : M → ℤ) (A : M → N) (k : N) :=
  ∀ i j, i ≠ k → j ≠ k → num u A j ≤ num u A i + 1

theorem even_choice (hu : unit u) (A : M → N) (k : N) :
    ∃ B : M → N, allocation_bundle B k = allocation_bundle A k ∧ evenRest u B k := by
  classical
  let L := univ.filter (fun B : M → N => allocation_bundle B k = allocation_bundle A k)
  have a : A ∈ L := mem_filter.mpr ⟨mem_univ _,rfl⟩
  obtain ⟨B,h,m⟩ := exists_min_image L (fun B => ∑ i, (num u B i)^2) ⟨A,a⟩
  have e := (mem_filter.mp h).2
  refine ⟨B,e,?_⟩
  intro i j ik jk
  by_contra! lt
  have z : num u B i < num u B j := by omega
  have ij : i ≠ j := fun eq => ne_of_lt z (congrArg (num u B) eq)
  obtain ⟨C,a,b,q,_⟩ := shift (v := fun _ _ => 0) hu ij z.le (Or.inl z)
  have hc : C ∈ L := mem_filter.mpr ⟨mem_univ _,(q k ik.symm jk.symm).trans e⟩
  have le := m C hc
  have hj : j ∈ (univ.erase i : Finset N) := mem_erase.mpr ⟨ij.symm,mem_univ j⟩
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase _ _ hj,
      ← add_sum_erase _ (fun l => (num u C l)^2) (mem_univ i),
      ← add_sum_erase _ (fun l => (num u C l)^2) hj] at le
  have rest : (∑ l ∈ (univ.erase i).erase j, (num u C l)^2) =
      ∑ l ∈ (univ.erase i).erase j, (num u B l)^2 := by
    apply sum_congr rfl
    intro l hl
    simp only [num, q l (mem_erase.mp (mem_erase.mp hl).2).1 (mem_erase.mp hl).1]
  rw [rest,a,b] at le
  nlinarith

def best (u : M → ℤ) (v : N → M → ℝ) (k : N) (A : M → N) :=
  budget N u (num u A k) ∧
  ∀ T : Finset M, budget N u (∑ t ∈ T, u t) →
    (∑ t ∈ T, v k t) ≤ value v A k k ∧
      (value v A k k ≤ ∑ t ∈ T, v k t → num u A k ≤ ∑ t ∈ T, u t)

theorem start (hu : unit u) (v : N → M → ℝ) (k : N) (p : ∃ l, l ≠ k) :
    ∃ A, best u v k A ∧ evenRest u A k := by
  classical
  obtain ⟨l,lk⟩ := p
  let D : M → N := fun _ => k
  obtain ⟨i,_,h⟩ := exists_min_image univ (num u D) ⟨k,mem_univ _⟩
  let F := univ.filter (fun T : Finset M => budget N u (∑ t ∈ T, u t))
  have a : allocation_bundle D i ∈ F := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold budget
    rw [← total u D]
    exact sum_le_sum h
  let f (T : Finset M) := ∑ t ∈ T, v k t
  obtain ⟨S,s,b⟩ := exists_max_image F f ⟨_,a⟩
  obtain ⟨T,t,c⟩ := exists_min_image (F.filter fun T => f S ≤ f T)
    (fun T => ∑ x ∈ T, u x) ⟨S,mem_filter.mpr ⟨s,le_rfl⟩⟩
  obtain ⟨tf,g⟩ := mem_filter.mp t
  let B : M → N := fun x => if x ∈ T then k else l
  obtain ⟨A,e,bal⟩ := even_choice hu B k
  have eq : allocation_bundle A k = T := by
    rw [e]
    ext x
    by_cases hx : x ∈ T <;> simp [allocation_bundle,B,hx,lk]
  refine ⟨A,?_,bal⟩
  unfold best num value
  rw [eq]
  refine ⟨(mem_filter.mp tf).2,?_⟩
  intro U r
  have uf : U ∈ F := mem_filter.mpr ⟨mem_univ _,r⟩
  exact ⟨(b U uf).trans g, fun e => c U (mem_filter.mpr ⟨uf,g.trans e⟩)⟩

theorem floor (e : best u v k A) (bal : evenRest u A k) (i : N) :
    num u A k ≤ num u A i := by
  by_contra! h
  have ik : i ≠ k := fun eq => ne_of_lt h (congrArg (num u A) eq)
  have cap := e.1
  unfold budget at cap
  apply cap.not_gt
  rw [← total u A]
  apply sum_lt_sum _ ⟨i,mem_univ _,h⟩
  intro l _
  by_cases lk : l = k
  · subst l; exact le_rfl
  have := bal i l ik lk
  omega

theorem ceiling (bal : evenRest u A k) (n : ¬ budget N u (num u A k + 1)) (j : N) :
    num u A j ≤ num u A k + 1 := by
  by_contra! lt
  have jk : j ≠ k := by intro eq; subst j; omega
  apply n
  unfold budget
  rw [← total u A]
  have hj : j ∈ (univ.erase k : Finset N) := mem_erase.mpr ⟨jk,mem_univ _⟩
  rw [← add_sum_erase _ _ (mem_univ k),← add_sum_erase _ _ hj,
    ← add_sum_erase _ (num u A) (mem_univ k),← add_sum_erase _ (num u A) hj]
  have l : (∑ _l ∈ (univ.erase k).erase j, (num u A k + 1)) ≤
      ∑ l ∈ (univ.erase k).erase j, num u A l := by
    apply sum_le_sum
    intro l hl
    have := bal l j (mem_erase.mp (mem_erase.mp hl).2).1 jk
    omega
  omega

theorem slack (hu : unit u) (e : best u v k A)
    (r : budget N u (num u A k + 1)) (j : N) : value v A k j ≤ value v A k k := by
  simp only [value,allocation_bundle,sum_filter]
  apply sum_le_sum
  intro t _
  rcases hu t with pos|neg <;> by_cases tk : A t = k
  all_goals
    first
    | have hk : t ∈ allocation_bundle A k := mem_filter.mpr ⟨mem_univ _,tk⟩
      have h := (e.2 ((allocation_bundle A k).erase t) (down (by
        rw [sum_erase_eq_sub hk]
        unfold num
        omega) r)).1
      rw [sum_erase_eq_sub hk] at h
      unfold value at h
      rw [if_pos tk]
      split <;> linarith
    | have hk : t ∉ allocation_bundle A k := by simp [allocation_bundle,tk]
      have h := (e.2 (insert t (allocation_bundle A k)) (down (by
        rw [sum_insert hk]
        unfold num
        omega) r)).1
      rw [sum_insert hk] at h
      unfold value at h
      rw [if_neg tk]
      split <;> linarith

theorem safe (hu : unit u) (e : best u v k A) (bal : evenRest u A k) :
    ¬ loss v A k j := by
  intro f
  have kj : k ≠ j := fun eq => by subst j; exact (lt_irrefl _ f.1)
  have le := floor e bal j
  obtain ⟨B,_,h,_,b⟩ := shift hu kj le (Or.inr f)
  have lt : num u A k + 1 < num u A j := by
    by_contra! small
    have hb : budget N u (num u B j) := down (by omega) e.1
    exact (b f).not_ge (e.2 _ hb).1
  by_cases r : budget N u (num u A k + 1)
  · exact f.1.not_ge (slack hu e r j)
  exact lt.not_ge (ceiling bal r j)

theorem share {B : M → N} (e : best u v k A) (eq : num u B k = num u A k)
    (w : value v B k k = value v A k k) : best u v k B := by
  unfold best at e ⊢
  rw [eq,w]
  exact e

theorem preserve (h : ∀ i, i ≠ k → refines (v i) u)
    (e : best u v k A) {B : M → N} (im : ∀ i, value v A i i ≤ value v B i i) :
    (∀ i, num u B i = num u A i) ∧ value v B k k = value v A k k := by
  have inc : ∀ i, num u A i ≤ num u B i := by
    intro i
    by_cases ik : i = k
    · subst i
      by_contra! l
      exact l.not_ge ((e.2 (allocation_bundle B k) (down l.le e.1)).2 (im k))
    exact le_of_not_gt fun l => (h i ik _ _ l).not_ge (im i)
  have eq (i : N) : num u B i = num u A i := by
    apply le_antisymm _ (inc i)
    by_contra! l
    have lt : ∑ i, num u A i < ∑ i, num u B i :=
      sum_lt_sum (fun j _ => inc j) ⟨i,mem_univ _,l⟩
    rw [total,total] at lt
    exact (lt_irrefl _ lt)
  exact ⟨eq,le_antisymm (e.2 (allocation_bundle B k) (down (eq k).le e.1)).1 (im k)⟩

theorem finish (hu : unit u) (h : ∀ i, i ≠ k → refines (v i) u)
    (e : best u v k A) (bal : evenRest u A k) :
    ∃ B, fair v B ∧ efficient v B := by
  classical
  let classA := fun B : M → N =>
    (∀ l, num u B l = num u A l) ∧ value v B k k = value v A k k
  let F := univ.filter classA
  have a : A ∈ F := mem_filter.mpr ⟨mem_univ _,fun _ => rfl,rfl⟩
  let poor := univ.filter (fun i => i ≠ k ∧ ∀ l, l ≠ k → num u A i ≤ num u A l)
  let gain (B : M → N) := ∑ i ∈ poor, value v B i i
  obtain ⟨C,c,maxC⟩ := exists_max_image F gain ⟨A,a⟩
  have c' : classA C := (mem_filter.mp c).2
  obtain ⟨B,po,im⟩ := improve v C
  obtain ⟨cb,cw⟩ := preserve h (share e (c'.1 k) c'.2) im
  have eq (l : N) := (cb l).trans (c'.1 l)
  have bw := cw.trans c'.2
  have eb := share e (eq k) bw
  have bb : evenRest u B k := by
    intro i j ik jk
    rw [eq,eq]
    exact bal i j ik jk
  have maxB (D : M → N) (hd : classA D) : gain D ≤ gain B :=
    (maxC D (mem_filter.mpr ⟨mem_univ _,hd⟩)).trans (sum_le_sum fun l _ => im l)
  refine ⟨B,?_,po⟩
  intro i j
  by_contra! hf
  have f : loss v B i j := hf
  by_cases ik : i = k
  · subst i
    exact safe hu eb bb f
  have lt := smaller hu (h i ik) f
  have jk : j ≠ k := by
    intro je
    subst j
    exact lt.not_ge (floor eb bb i)
  have ij : i ≠ j := fun z => by subst j; exact lt_irrefl _ lt
  have dj := bb i j ik jk
  have d : num u B j = num u B i + 1 := by omega
  have ip : i ∈ poor := by
    refine mem_filter.mpr ⟨mem_univ _,ik,?_⟩
    intro l lk
    rw [← eq i,← eq l]
    have := bb l j lk jk
    omega
  have jp : j ∉ poor := by
    intro p
    have q := (mem_filter.mp p).2.2 i ik
    rw [← eq,← eq] at q
    exact lt.not_ge q
  obtain ⟨D,di,dj,dr,dev⟩ := shift hu ij lt.le (Or.inr f)
  let E := Equiv.swap i j ∘ D
  have same (l : N) (li : l ≠ i) (lj : l ≠ j) :
      allocation_bundle E l = allocation_bundle B l := by
    unfold E
    rw [swapped,Equiv.swap_apply_of_ne_of_ne li lj,dr l li lj]
  have ec : classA E := by
    constructor
    · intro l
      rw [← eq l]
      by_cases li : l = i
      · subst l
        have ei : num u E i = num u D j := by simp only [num,E,swapped,Equiv.swap_apply_left]
        omega
      by_cases lj : l = j
      · subst l
        have ej : num u E j = num u D i := by simp only [num,E,swapped,Equiv.swap_apply_right]
        omega
      simp only [num,same l li lj]
    exact (show value v E k k = value v B k k by
      simp only [value,same k (Ne.symm ik) jk.symm]).trans bw
  have z : value v B i i < value v E i i := by
    simpa only [value,E,swapped,Equiv.swap_apply_left] using dev f
  refine (maxB E ec).not_gt (sum_lt_sum ?_ ⟨i,ip,z⟩)
  intro l lmem
  by_cases li : l = i
  · subst l; exact z.le
  have lj : l ≠ j := by rintro rfl; exact jp lmem
  simp only [value,same l li lj,le_refl]

end MannaCount

theorem ef1_po_mixed_manna_signed_counts {N M : Type}
    [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M]
    (v : N → M → ℝ) (k : N) (u : M → ℤ)
    (hu : ∀ t, u t = 1 ∨ u t = -1)
    (h : ∀ i, i ≠ k → ∀ S T : Finset M, (∑ t ∈ S, u t) < ∑ t ∈ T, u t →
      (∑ t ∈ S, v i t) < ∑ t ∈ T, v i t) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  by_cases p : ∃ l, l ≠ k
  · obtain ⟨A,e,b⟩ := MannaCount.start hu v k p
    exact MannaCount.finish hu h e b
  push Not at p
  obtain ⟨B,po,_⟩ := MixedManna.improve v (fun _ => k)
  refine ⟨B,?_,po⟩
  intro i j
  rw [p i,p j]
  exact Or.inl le_rfl
