import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfGainOrder
import AFTD.Kb.GameTheoryEconomics.MixedMannaGainOrderIff
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_first_threshold_obstruction

Topic: fair_division   Node: 7e63e738311e

Provenance: helper lemma. IN-3657, OP-13. First-test condition for mixed_manna_gain_selection after sign reduction. Compare arXiv:1807.10684 Theorem 2, arXiv:2607.17811 Theorem 4.3, and the unrestricted obstruction in mixed_manna_unrestricted_gain_obstruction. Experiments 96286, 96296, 96316, 96317, 96319.

Suppose three additive real agents have weakly common item signs, no simultaneous nonnegative allocation and a nonempty family of unfair efficient allocations admitting no first gain threshold. A first threshold is gained on one allowed move and each start has some allowed move avoiding its loss. Then the minimum utilities at starts with a failure directed elsewhere are all negative. In some cyclic order, for every consecutive triple i,j,k a family member with a failure from i to j meets all three minima and strictly beats the minimum at j. No reassignment raises i while preserving k weakly and still strictly beating that minimum at j. Each agent also has an efficient allocation reaching its individual maximum while meeting all three minima.
-/

namespace MannaFirst
open MixedManna MannaSplit MannaGain Finset
variable {m : ℕ}

def opening (v : Fin 3 → Fin m → ℝ) (S : Finset (Assignment m)) : Prop :=
  ∃ i : Fin 3, ∃ t : ℝ, (∃ A ∈ S, ∃ B, move v A B ∧ Utility v A i < t ∧ t ≤ Utility v B i) ∧
    ∀ A ∈ S, ∃ B, move v A B ∧ (t ≤ Utility v A i → t ≤ Utility v B i)

def low (v : Fin 3 → Fin m → ℝ) (S : Finset (Assignment m)) (L : Fin 3 → ℝ) (i j k : Fin 3) : Prop :=
  ∃ A ∈ S, efficient v A ∧ fails v A i j ∧ L j < Utility v A j ∧
    (∀ r, L r ≤ Utility v A r) ∧
    ∀ B, Utility v A i < Utility v B i → Utility v A k ≤ Utility v B k → Utility v B j ≤ L j

def high (v : Fin 3 → Fin m → ℝ) (L : Fin 3 → ℝ) (i : Fin 3) : Prop :=
  ∃ D, efficient v D ∧ (∀ r, L r ≤ Utility v D r) ∧ ∀ B, Utility v B i ≤ Utility v D i

def outside (v : Fin 3 → Fin m → ℝ) (A : Assignment m) (r : Fin 3) : Prop :=
  ∃ i j, fails v A i j ∧ j ≠ r

variable {v : Fin 3 → Fin m → ℝ} {S : Finset (Assignment m)} {L : Fin 3 → ℝ}
  {i j k : Fin 3} {A B : Assignment m}

lemma fail_some (a : bad v A) : ∃ i j, fails v A i j := by
  have h := a.2
  unfold fair at h
  push Not at h
  exact h

lemma step (f : fails v A i j) (p : Utility v A i < Utility v B i)
    (q : ∀ k, k ≠ i → k ≠ j → Utility v A k ≤ Utility v B k) :
    ∃ C, move v A C ∧ ∀ r, Utility v B r ≤ Utility v C r := by
  obtain ⟨C,c,g⟩ := improve v B
  exact ⟨C,⟨c,i,j,f,p.trans_le (g i),fun r ri rj => (q r ri rj).trans (g r)⟩,g⟩

lemma source (f : fails v A i j) :
    ∃ B, move v A B ∧ Utility v A i < Utility v B i ∧
      ∀ r, r ≠ j → Utility v A r ≤ Utility v B r := by
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨B,b,e⟩ := MannaBoundary.raise_own v A i j k ki.symm kj.symm f
  obtain ⟨C,c,d⟩ := step (B:=B) f b (by
    intro r ri rj
    have : r = k := by omega
    subst r; exact e.le)
  refine ⟨C,c,lt_of_lt_of_le b (d i),fun r rj => le_trans ?_ (d r)⟩
  rcases show r = i ∨ r = k by omega with rfl|rfl
  · exact b.le
  exact e.le

lemma park {v : Fin 3 → Fin m → ℝ} {A : Assignment m} {i j k : Fin 3}
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (f : fails v A i j)
    (h : ∃ D, Utility v A k < Utility v D k) :
    ∃ B, Utility v A i < Utility v B i ∧ Utility v A k < Utility v B k := by
  obtain ⟨D,d⟩ := h
  obtain ⟨x,hx⟩ : ∃ x, (if A x = k then v k x else 0) <
      (if D x = k then v k x else 0) := by
    by_contra! no
    apply d.not_ge
    simp only [Utility,value,allocation_bundle,sum_filter]
    exact sum_le_sum fun y _ => no y
  let B : Assignment m := fun y =>
    if y = x then (if D x = k then k else j)
    else if A y = j then i else if A y = k then k else j
  have ib : allocation_bundle B i = (allocation_bundle A j).erase x := by
    ext y
    by_cases yx : y = x
    · subst y
      by_cases dx : D x = k <;> simp [allocation_bundle,B,dx,ki,ij.symm]
    by_cases yj : A y = j
    · simp [allocation_bundle,B,yx,yj]
    by_cases yk : A y = k <;> simp [allocation_bundle,B,yx,yj,yk,ki,ij.symm,jk.symm]
  refine ⟨B,?_,?_⟩
  · change value v A i i < ∑ y ∈ allocation_bundle B i, v i y
    rw [ib]
    by_cases xj : A x = j
    · have p := f.2 x (mem_union_right _ (show x ∈ allocation_bundle A j by
        simp [allocation_bundle,xj]))
      rw [erase_value v A i i,xj,if_neg ij.symm,sub_zero] at p
      exact p
    rw [erase_eq_of_notMem (show x ∉ allocation_bundle A j by simp [allocation_bundle,xj])]
    exact f.1
  have atx : (if A x = k then v k x else 0) < (if B x = k then v k x else 0) := by
    by_cases dx : D x = k <;> simpa [B,dx,jk] using hx
  simp only [Utility,value,allocation_bundle,sum_filter]
  refine sum_lt_sum ?_ ⟨x,mem_univ _,atx⟩
  intro y _
  by_cases yx : y = x
  · subst y
    exact atx.le
  by_cases yj : A y = j
  · simp [B,yx,yj,jk,ki.symm]
  by_cases yk : A y = k <;> simp [B,yx,yj,yk,jk,jk.symm]

def bounds (v : Fin 3 → Fin m → ℝ) (S : Finset (Assignment m)) (L : Fin 3 → ℝ) : Prop :=
  ∀ r, (∀ A ∈ S, outside v A r → L r ≤ Utility v A r) ∧
    ((∃ A ∈ S, outside v A r) → ∃ A ∈ S, outside v A r ∧ L r = Utility v A r)

lemma minima (v : Fin 3 → Fin m → ℝ) (S : Finset (Assignment m)) : ∃ L, bounds v S L := by
  classical
  suffices h : ∀ r, ∃ l : ℝ, (∀ A ∈ S, outside v A r → l ≤ Utility v A r) ∧
      ((∃ A ∈ S, outside v A r) → ∃ A ∈ S, outside v A r ∧ l = Utility v A r) by
    choose L g using h
    exact ⟨L,g⟩
  intro r
  by_cases y : ∃ A ∈ S, outside v A r
  · obtain ⟨A,a,x⟩ := y
    obtain ⟨B,b,d⟩ := exists_min_image (S.filter (fun A => outside v A r))
      (fun A => Utility v A r) ⟨A,mem_filter.mpr ⟨a,x⟩⟩
    exact ⟨_,fun C c h => d C (mem_filter.mpr ⟨c,h⟩),
      fun _ => ⟨B,(mem_filter.mp b).1,(mem_filter.mp b).2,rfl⟩⟩
  exact ⟨0,fun A a h => (y ⟨A,a,h⟩).elim, fun h => (y h).elim⟩

lemma loss (s : ∀ A ∈ S, bad v A) (closed : ¬ opening v S)
    (a : A ∈ S) (b : move v A B) {t : ℝ} (l : Utility v A j < t) (u : t ≤ Utility v B j) :
    ∃ C ∈ S, t ≤ Utility v C j ∧ (∃ i, fails v C i j) ∧
      ∀ D, move v C D → Utility v D j < t := by
  classical
  have h : ¬ ∀ C ∈ S, ∃ D, move v C D ∧ (t ≤ Utility v C j → t ≤ Utility v D j) :=
    fun e => closed ⟨j,t,⟨A,a,B,b,l,u⟩,e⟩
  push Not at h
  obtain ⟨C,c,n⟩ := h
  obtain ⟨i,r,f⟩ := fail_some (s C c)
  obtain ⟨D,d,_,keep⟩ := source f
  have p := n D d
  have eq : r = j := by
    by_contra ne
    exact p.2.not_ge (p.1.trans (keep j (Ne.symm ne)))
  subst r
  exact ⟨C,c,p.1,⟨i,f⟩,fun E e => (n E e).2⟩

def emits (v : Fin 3 → Fin m → ℝ) (S : Finset (Assignment m)) (r : Fin 3) :=
  ∃ A ∈ S, ∃ i, fails v A r i

lemma initial (l : bounds v S L) (e : emits v S j) :
    ∃ A ∈ S, ∃ B, move v A B ∧ Utility v A j = L j ∧ L j < Utility v B j := by
  obtain ⟨X,x,u,f⟩ := e
  have uj : u ≠ j := by rintro rfl; exact lt_irrefl _ f.1
  obtain ⟨A,a,⟨r,t,g,tj⟩,p⟩ := (l j).2 ⟨X,x,j,u,f,uj⟩
  by_cases rj : r = j
  · subst r
    obtain ⟨B,b,h,_⟩ := source g
    exact ⟨A,a,B,b,p.symm,p.symm ▸ h⟩
  have rt : r ≠ t := by rintro rfl; exact lt_irrefl _ g.1
  obtain ⟨Y,_,q,_⟩ := source f
  have hy := lt_of_le_of_lt ((l j).1 X x ⟨j,u,f,uj⟩) q
  obtain ⟨D,d,w⟩ := park rt tj (Ne.symm rj) g ⟨Y,p ▸ hy⟩
  obtain ⟨B,b,h⟩ := step g d (by
    intro k kr kt
    have : k = j := by omega
    subst k; exact w.le)
  exact ⟨A,a,B,b,p.symm,p.symm ▸ w.trans_le (h j)⟩

lemma incoming (s : ∀ A ∈ S, bad v A) (closed : ¬ opening v S)
    (l : bounds v S L) (e : emits v S j) :
    ∃ i k, i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ low v S L i j k := by
  classical
  obtain ⟨A,a,B,b,p,q⟩ := initial l e
  obtain ⟨X,x,z⟩ := exists_min_image (univ.filter (fun D => L j < Utility v D j))
    (fun D => Utility v D j) ⟨B,mem_filter.mpr ⟨mem_univ _,q⟩⟩
  have lt := (mem_filter.mp x).2
  obtain ⟨C,c,r,⟨i,f⟩,h⟩ := loss s closed a b (p.trans_lt lt)
    (z B (mem_filter.mpr ⟨mem_univ _,q⟩))
  have ij : i ≠ j := by rintro rfl; exact lt_irrefl _ f.1
  obtain ⟨k,ki,kj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  refine ⟨i,k,ij,kj.symm,ki,C,c,(s C c).1,f,lt.trans_le r,?_,?_⟩
  · intro t
    by_cases jt : j = t
    · subst t; exact lt.le.trans r
    exact (l t).1 C c ⟨i,j,f,jt⟩
  intro D d u
  obtain ⟨E,y,w⟩ := step f d (by
    intro t ti tj
    have : t = k := by omega
    subst t; exact u)
  by_contra! no
  exact (h E y).not_ge (z E (mem_filter.mpr ⟨mem_univ _,no.trans_le (w j)⟩))

lemma asymm (same : MannaCycle.same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) (y : low v S L j i k) : False := by
  obtain ⟨A,_,_,f,_,l,h⟩ := x
  obtain ⟨B,_,_,g,_,p,q⟩ := y
  obtain ⟨D,a,b,w⟩ := MannaCycle.crossing v same i j k ij jk ki A B f g
  rcases le_total (Utility v A k) (Utility v B k) with r|r
  · exact (p j).trans_lt b |>.not_ge (h D a ((min_eq_left r).symm.le.trans w))
  exact (l i).trans_lt a |>.not_ge (q D b ((min_eq_right r).symm.le.trans w))

lemma rotate (same : MannaCycle.same v) (s : ∀ A ∈ S, bad v A)
    (closed : ¬ opening v S) (l : bounds v S L) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) : low v S L k i j := by
  have e : emits v S i := by
    obtain ⟨A,a,_,f,_⟩ := x
    exact ⟨A,a,j,f⟩
  obtain ⟨u,w,ui,iw,wu,y⟩ := incoming s closed l e
  rcases show (u = j ∧ w = k) ∨ (u = k ∧ w = j) by omega with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (asymm same ij jk ki x y).elim
  exact y

lemma merge (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (p : 0 < value v A i j)
    (stop : ∀ B, Utility v A i < Utility v B i → Utility v A k ≤ Utility v B k →
      Utility v B j ≤ L j) : 0 ≤ L j := by
  obtain ⟨B,a,b,c⟩ := transfer v A i j ij (allocation_bundle A j) Subset.rfl
  change Utility v B i = Utility v A i + value v A i j at a
  change Utility v B j = Utility v A j - Utility v A j at b
  have g := stop B (by rw [a]; exact lt_add_of_pos_right _ p) (c k ki jk.symm).ge
  rwa [b,sub_self] at g

lemma spread (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) (p : 0 ≤ L i) : 0 ≤ L j := by
  obtain ⟨A,_,_,f,_,l,h⟩ := x
  exact merge ij jk ki ((p.trans (l i)).trans_lt f.1) h

lemma negative (nn : ¬ ∃ D, ∀ r, 0 ≤ Utility v D r) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) (y : low v S L j k i) (z : low v S L k i j) : L i < 0 := by
  by_contra! p
  have q := spread ij jk ki x p
  have r := spread jk ki ij y q
  obtain ⟨A,_,_,_,_,l,_⟩ := z
  refine nn ⟨A,fun t => le_trans ?_ (l t)⟩
  rcases show t = i ∨ t = j ∨ t = k by omega with rfl|rfl|rfl <;> assumption

lemma peak (s : ∀ A ∈ S, bad v A) (closed : ¬ opening v S)
    (l : bounds v S L) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (x : low v S L i j k) (n : L j < 0) : high v L k := by
  classical
  obtain ⟨A,a,e,f,_,p,q⟩ := x
  have neg : Utility v A i < 0 :=
    lt_of_lt_of_le f.1 (le_of_not_gt fun h => n.not_ge (merge ij jk ki h q))
  obtain ⟨Y,_,top⟩ := exists_max_image (univ : Finset (Assignment m))
    (fun Y => Utility v Y k) univ_nonempty
  by_cases w : Utility v Y k ≤ Utility v A k
  · exact ⟨A,e,p,fun B => (top B (mem_univ B)).trans w⟩
  let D : Assignment m := fun x => if Y x = k then k else j
  have dp : allocation_bundle D k = allocation_bundle Y k := by
    ext t; simp [allocation_bundle,D,jk]
  have dz : allocation_bundle D i = ∅ := by
    ext t; by_cases o : Y t = k <;> simp [allocation_bundle,D,o,ki,ij.symm]
  have dm : Utility v D k = Utility v Y k := by simp only [Utility,value,dp]
  have dg : Utility v A i < Utility v D i := by simp only [Utility,value,dz,sum_empty]; exact neg
  have dk := lt_of_not_ge w
  obtain ⟨B,b,u⟩ := step f dg (by
    intro t ti tj
    have : t = k := by omega
    subst t; exact dk.le.trans dm.ge)
  obtain ⟨C,c,h,⟨r,g⟩,_⟩ := loss s closed a b dk (dm.ge.trans (u k))
  refine ⟨C,(s C c).1,fun t => ?_,fun E => (top E (mem_univ E)).trans h⟩
  by_cases kt : k = t
  · subst t; exact (p k).trans (dk.le.trans h)
  exact (l t).1 C c ⟨r,k,g,kt⟩
end MannaFirst
open MannaFirst MannaGain Finset

theorem mixed_manna_first_threshold_obstruction {m : ℕ} (v : Fin 3 → Fin m → ℝ)
    (same : MannaCycle.same v) (nn : ¬ ∃ D, ∀ i, 0 ≤ Utility v D i)
    (S : Finset (MannaSplit.Assignment m)) (ne : S.Nonempty)
    (s : ∀ A ∈ S, bad v A) (closed : ¬ opening v S) :
    ∃ (L : Fin 3 → ℝ) (i j k : Fin 3), i ≠ j ∧ j ≠ k ∧ k ≠ i ∧ bounds v S L ∧
      low v S L i j k ∧ low v S L j k i ∧ low v S L k i j ∧
      (∀ r, L r < 0) ∧ ∀ r, high v L r := by
  obtain ⟨L,l⟩ := minima v S
  obtain ⟨A,a⟩ := ne
  obtain ⟨j,u,f⟩ := fail_some (s A a)
  obtain ⟨i,k,ij,jk,ki,x⟩ := incoming s closed l (j:=j) ⟨A,a,u,f⟩
  have z := rotate same s closed l ij jk ki x
  have y := rotate same s closed l ki ij jk z
  have ni := negative nn ij jk ki x y z
  have nj := negative nn jk ki ij y z x
  have nk := negative nn ki ij jk z x y
  refine ⟨L,i,j,k,ij,jk,ki,l,x,y,z,fun t => ?_,fun t => ?_⟩
  · rcases show t = i ∨ t = j ∨ t = k by omega with rfl|rfl|rfl <;> assumption
  rcases show t = i ∨ t = j ∨ t = k by omega with rfl|rfl|rfl
  · exact peak s closed l jk ki ij y nk
  · exact peak s closed l ki ij jk z ni
  exact peak s closed l ij jk ki x nj
