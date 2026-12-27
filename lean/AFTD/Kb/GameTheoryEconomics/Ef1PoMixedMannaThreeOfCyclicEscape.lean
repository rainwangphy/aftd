import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.MixedMannaEf1PairAtEveryFloor
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.MixedMannaJointBoundary
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# ef1_po_mixed_manna_three_of_cyclic_escape

Topic: fair_division   Node: 26ac4ac59cc6

Provenance: original. Related work: OP-13, arXiv:1807.10684. Uses the joint boundary of projected failure sets, the opposite crossing lemma and the cyclic tests in 81183 and 81192. 81317 and 81318 show that one can need to exceed the utility of a slack outside agent. See the revised test in 81327.

Fix m and assume the following cyclic escape property. There are three agents with additive real utilities on m items. All assignments are complete. A failure from i toward j means i envies j even after any one deletion from the two bundles. Suppose signs are weakly common on each item, meaning all three values are nonnegative or all three nonpositive. Let q be three real utility thresholds. No allocation strictly beats all three, and in every failure at least one of the source and the outside agent is at or below its threshold. Take distinct i,j,k. For each direction from i toward j, j toward k, and k toward i, some allocation witnesses a failure with both the failing source and the outside agent at least at threshold. Then there is an escape. An escape consists of an agent t and a complete allocation B meeting t’s threshold and strictly exceeding the other two thresholds. For every failure from t at or above its own threshold, the agent outside that comparison must have strictly smaller own utility than in B. For every failure from l toward r within the other pair with t at or above its threshold, l must have strictly smaller own utility than in B. Under this hypothesis, every profile of arbitrary signed additive real utilities for three agents on m items admits an EF1 and Pareto-optimal allocation.
-/

namespace MannaUnify
open MannaSplit MixedManna Finset
variable {m : ℕ}

noncomputable def clip (v : (Fin 3) → Fin m → ℝ) :=
  fun (i : (Fin 3)) (x : Fin m) =>
    if ∀ j, v j x ≤ 0 then v i x else max (v i x) 0

theorem clip_sign (v : Fin 3 → Fin m → ℝ) :
    ∃ σ : Fin m → Bool, ∀ i x, if σ x then 0 ≤ clip v i x else clip v i x ≤ 0 := by
  refine ⟨fun x => if ∀ j, v j x ≤ 0 then false else true, ?_⟩
  intro i x
  by_cases hp : ∀ j, v j x ≤ 0
  · simpa only [clip,if_pos hp,Bool.false_eq_true,if_false] using hp i
  simp only [clip,if_neg hp,if_true]
  exact le_max_right _ _

theorem clip_point_le (v : (Fin 3) → Fin m → ℝ) (i : (Fin 3)) (x : Fin m) :
    v i x ≤ clip v i x := by
  unfold clip
  split
  · exact le_rfl
  exact le_max_left _ _

theorem clip_le (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (i : (Fin 3)) :
    value v A i i ≤ value (clip v) A i i :=
  sum_le_sum fun x _ => clip_point_le v i x

theorem clip_owned (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i : (Fin 3)) (x : Fin m) (hx : x ∈ allocation_bundle A i) :
    clip v i x = v i x := by
  by_cases hp : ∀ j, v j x ≤ 0
  · simp only [clip, if_pos hp]
  by_cases hv : 0 ≤ v i x
  · simp only [clip, if_neg hp, max_eq_left hv]
  have hz : clip v i x = 0 := by
    simp only [clip, if_neg hp, max_eq_right (lt_of_not_ge hv).le]
  obtain ⟨j,hj⟩ : ∃ j, 0 < clip v j x := by
    by_contra! hn
    exact hp (fun j => (clip_point_le v j x).trans (hn j))
  have hji : j ≠ i := by
    intro e
    subst j
    exact (ne_of_gt hj) hz
  obtain ⟨B,bj,bi,bk⟩ := MixedManna.transfer (clip v) A j i hji {x}
    (singleton_subset_iff.mpr hx)
  rw [sum_singleton] at bj
  rw [sum_singleton,hz,sub_zero] at bi
  have gain : value (clip v) A j j < value (clip v) B j j := by
    rw [bj]
    exact lt_add_of_pos_right _ hj
  exfalso
  refine h ⟨B,?_,j,gain⟩
  intro k
  by_cases kj : k = j
  · subst k
    exact gain.le
  by_cases ki : k = i
  · subst k
    exact bi.symm.le
  exact (bk k kj ki).symm.le

theorem clip_eq (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i : (Fin 3)) : value (clip v) A i i = value v A i i :=
  sum_congr rfl (clip_owned v A h i)

theorem clip_fail (v : (Fin 3) → Fin m → ℝ) (A : Assignment m) (h : efficient (clip v) A)
    (i j : (Fin 3)) (hv : fails v A i j) : fails (clip v) A i j := by
  constructor
  · rw [clip_eq v A h i]
    exact hv.1.trans_le (sum_le_sum fun x _ => clip_point_le v i x)
  intro x hx
  have he : (∑ y ∈ (allocation_bundle A i).erase x, clip v i y) =
      ∑ y ∈ (allocation_bundle A i).erase x, v i y :=
    sum_congr rfl fun y hy => clip_owned v A h i y (mem_of_mem_erase hy)
  rw [he]
  exact (hv.2 x hx).trans_le (sum_le_sum fun y _ => clip_point_le v i y)

theorem lower (v : Fin 3 → Fin m → ℝ) (A : Assignment m)
    (hf : fair (clip v) A) (hp : efficient (clip v) A) : fair v A ∧ efficient v A := by
  have eq := clip_eq v A hp
  constructor
  · intro i j
    by_contra! bad
    have hb := clip_fail v A hp i j bad
    rcases hf i j with h|⟨x,hx,h⟩
    · exact hb.1.not_ge h
    exact (hb.2 x hx).not_ge h
  rintro ⟨B,le,i,lt⟩
  exact hp ⟨B,fun k => (eq k).trans_le ((le k).trans (clip_le v B k)),i,
    (eq i).trans_lt (lt.trans_le (clip_le v B i))⟩
end MannaUnify

namespace MannaBoundary
open MannaSplit MixedManna
variable {m : ℕ}

def exitAt (v : Profile m) (q : Agent → ℝ) : Prop :=
  ∃ k B, q k ≤ own v k B ∧ (∀ i, i ≠ k → q i < own v i B) ∧
    (∀ A j l, j ≠ k → l ≠ k → l ≠ j → fails v A k j →
      q k ≤ own v k A → own v l A < own v l B) ∧
    (∀ A i j, i ≠ k → j ≠ k → fails v A i j →
      q k ≤ own v k A → own v i A < own v i B)

theorem resolve (v : Profile m) (q : Agent → ℝ)
    (h : ∀ j, rim v q j) (good : exitAt v q) : ∃ A, fair v A ∧ efficient v A := by
  obtain ⟨k,B,hk,hi,stop,high⟩ := good
  obtain ⟨A,po,le⟩ := improve v B
  have ka : q k ≤ own v k A := hk.trans (le k)
  have ia (i) (ne : i ≠ k) : q i < own v i A := (hi i ne).trans_le (le i)
  refine ⟨A,?_,po⟩
  intro i j
  by_contra! bad
  change fails v A i j at bad
  by_cases jk : j = k
  · subst j
    exact (h k).2 A i bad ia
  by_cases ik : i = k
  · subst i
    obtain ⟨l,lk,lj⟩ : ∃ l : Fin 3, l ≠ k ∧ l ≠ j := by
      by_cases b : (0 : Fin 3) ≠ k ∧ (0 : Fin 3) ≠ j
      · exact ⟨0,b⟩
      by_cases c : (1 : Fin 3) ≠ k ∧ (1 : Fin 3) ≠ j
      · exact ⟨1,c⟩
      exact ⟨2,by unfold Agent at *; omega⟩
    exact (stop A j l jk lk lj bad ka).not_ge (le l)
  exact (high A i j ik jk bad ka).not_ge (le i)
end MannaBoundary

namespace MannaCycle
open MixedManna MannaSplit MannaBoundary
variable {m : ℕ}
abbrev Levels := Fin 3 → ℝ
def same (v : Profile m) : Prop :=
  ∃ σ : Fin m → Bool, ∀ i x, if σ x then 0 ≤ v i x else v i x ≤ 0

def active (v : Profile m) (q : Levels) (i j k : Fin 3) (A : Assignment m) : Prop :=
  fails v A i j ∧ q i ≤ own v i A ∧ q k ≤ own v k A

def edge (v : Profile m) (q : Levels) (i j k : Fin 3) := ∃ A, active v q i j k A

def red (v : Profile m) (q : Levels) (i j k : Fin 3) :=
  ∃ A, active v q i j k A ∧ q k < own v k A

def closedAt (v : Profile m) (q : Levels) : Prop :=
  ¬ ∃ D, ∀ i, q i < own v i D

def quiet (v : Profile m) (q : Levels) : Prop :=
  ∀ X s t, fails v X s t → ¬ ∀ l, l ≠ t → q l < own v l X

def cycleStep (v : Profile m) : Prop :=
  ∀ (q : Levels) (i j k : Fin 3), i ≠ j → j ≠ k → k ≠ i → closedAt v q → quiet v q →
  edge v q i j k → edge v q j k i → edge v q k i j → exitAt v q

theorem relabel (v : Profile m) (e : Equiv.Perm (Fin 3)) (A : Assignment m) (i j : Fin 3)
    (hf : fails v A (e i) (e j)) : fails (v ∘ e) (e.symm ∘ A) i j := by
  have eq (u : Fin 3) : allocation_bundle (e.symm ∘ A) u = allocation_bundle A (e u) := by
    simpa only [e.symm_apply_apply] using bundle_relabel e.symm A (e u)
  simpa only [fails,value,eq,Function.comp_apply] using hf

theorem crossing (v : Profile m) (hs : same v) (i j k : Fin 3)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) (A B : Assignment m)
    (a : fails v A i j) (b : fails v B j i) :
    ∃ C, own v i A < own v i C ∧ own v j B < own v j C ∧
      min (own v k A) (own v k B) ≤ own v k C := by
  let f : Fin 3 → Fin 3 := ![i,j,k]
  have fi : Function.Injective f := by
    intro x y
    fin_cases x <;> fin_cases y <;> simp [f,ij,jk,ki,ij.symm,jk.symm,ki.symm]
  let e : Equiv.Perm (Fin 3) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi)
  obtain ⟨σ,s⟩ := hs
  obtain ⟨D,h0,h1,h2⟩ := mixed_manna_opposite_violations m (v ∘ e) σ (e.symm ∘ A)
    (e.symm ∘ B) (s i) (s j) (relabel v e A 0 1 a) (relabel v e B 1 0 b)
  change own (v ∘ e) 0 (e.symm ∘ A) < own (v ∘ e) 0 D at h0
  change own (v ∘ e) 1 (e.symm ∘ B) < own (v ∘ e) 1 D at h1
  change min (own (v ∘ e) 2 (e.symm ∘ A)) (own (v ∘ e) 2 (e.symm ∘ B)) ≤
    own (v ∘ e) 2 D at h2
  rw [rename_back,← utility_relabel v e] at h0 h1
  rw [rename_back,rename_back,← utility_relabel v e] at h2
  exact ⟨e ∘ D,h0,h1,h2⟩

variable {v : Profile m} {q : Levels} {i j k : Fin 3}
theorem incoming (h : ∀ t, rim v q t) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i) :
    edge v q i j k ∨ edge v q k j i := by
  obtain ⟨A,s,f,b⟩ := (h j).1
  have sn : s ≠ j := by rintro rfl; exact (lt_irrefl _ f.1)
  have e : s = i ∨ s = k := by omega
  rcases e with e|e
  · subst s; exact Or.inl ⟨A,f,b i ij,b k jk.symm⟩
  subst s; exact Or.inr ⟨A,f,b k jk.symm,b i ij⟩

def elusive (v : Profile m) := ¬ ∃ X, fair v X ∧ efficient v X

theorem joint (ns : quiet v q) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge v q i j k) : rim v q j := by
  obtain ⟨A,f,g,u⟩ := a
  refine ⟨⟨A,i,f,?_⟩,fun B s => ns B s j⟩
  intro l lj
  have e : l = i ∨ l = k := by unfold Agent at *; omega
  rcases e with rfl|rfl
  · exact g
  exact u

theorem noCycle (hn : elusive v) (step : cycleStep v) (cl : closedAt v q) (ns : quiet v q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge v q i j k) (b : edge v q j k i) (c : edge v q k i j) : False := by
  apply hn
  refine MannaBoundary.resolve v q ?_ (step q i j k ij jk ki cl ns a b c)
  intro l
  have e : l = i ∨ l = j ∨ l = k := by unfold Agent at *; omega
  rcases e with h|h|h <;> subst l
  · exact joint ns ki ij jk c
  · exact joint ns ij jk ki a
  exact joint ns jk ki ij b

def clears (v : Profile m) (q : Levels) (i j k : Fin 3) (X : Assignment m) :=
  ∀ A, active v q i j k A → own v i A < own v i X

theorem remaining (hn : elusive v) (h : ∀ t, rim v q t)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (X : Assignment m) (a : q i < own v i X) (b : q j < own v j X) (c : q k ≤ own v k X)
    (ca : clears v q i j k X) (cb : clears v q j i k X) :
    red v q k i j ∨ red v q k j i := by
  obtain ⟨D,po,le⟩ := improve v X
  have ai : q i < own v i D := a.trans_le (le i)
  have bj : q j < own v j D := b.trans_le (le j)
  have ck : q k ≤ own v k D := c.trans (le k)
  have nf : ¬ fair v D := fun hh => hn ⟨D,hh,po⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨s,t,f⟩ := nf
  change fails v D s t at f
  have st : s ≠ t := by rintro rfl; exact lt_irrefl _ f.1
  have tk : t ≠ k := by
    intro e; subst t
    apply (h k).2 D s f
    intro l lk
    have e' : l = i ∨ l = j := by unfold Agent at *; omega
    rcases e' with rfl|rfl
    · exact ai
    exact bj
  have cases : (s = i ∧ t = j) ∨ (s = j ∧ t = i) ∨ (s = k ∧ t = i) ∨ (s = k ∧ t = j) := by unfold Agent at *; omega
  rcases cases with ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩ <;> subst s <;> subst t
  · exact ((ca D ⟨f,ai.le,ck⟩).not_ge (le i)).elim
  · exact ((cb D ⟨f,bj.le,ck⟩).not_ge (le j)).elim
  · exact Or.inl ⟨D,⟨f,ck,bj.le⟩,bj⟩
  exact Or.inr ⟨D,⟨f,ck,ai.le⟩,ai⟩

theorem opposite (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge v q i j k) (b : edge v q j i k) :
    red v q k i j ∨ red v q k j i := by
  obtain ⟨A,ha,ma⟩ := chooseMax (active v q i j k) (own v i) a
  obtain ⟨B,hb,mb⟩ := chooseMax (active v q j i k) (own v j) b
  obtain ⟨X,ca,cb,cc⟩ := crossing v hs i j k ij jk ki A B ha.1 hb.1
  exact remaining hn h ij jk ki X (ha.2.1.trans_lt ca) (hb.2.1.trans_lt cb)
    ((le_min ha.2.2 hb.2.2).trans cc) (fun D d => (ma D d).trans_lt ca)
      (fun D d => (mb D d).trans_lt cb)

theorem reverseImpossible (hs : same v)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (r : red v q i j k) (C : Assignment m) (ck : q k < own v k C)
    (top : ∀ X, q i < own v i X → q k < own v k X → own v j X ≤ own v j C)
    (f : fails v C j i) : False := by
  obtain ⟨A,ha,ak⟩ := r
  obtain ⟨X,x,y,z⟩ := crossing v hs i j k ij jk ki A C ha.1 f
  exact y.not_ge (top X (ha.2.1.trans_lt x) ((lt_min ak ck).trans_le z))

theorem stopMiddle (hs : same v) (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : red v q i j k) (s : ℝ)
    (top : ∀ D, q i < own v i D → q k < own v k D → own v j D ≤ s)
    (B : Assignment m) (f : fails v B j i) (bk : q k < own v k B) :
    own v j B ≤ s := by
  obtain ⟨A,ha,ak⟩ := a
  obtain ⟨X,x,y,z⟩ := crossing v hs i j k ij jk ki A B ha.1 f
  exact y.le.trans (top X (ha.2.1.trans_lt x) ((lt_min ak bk).trans_le z))

theorem newRed (hn : elusive v) (step : cycleStep v) {p : Levels} (cl : closedAt v p) (ns : quiet v p)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (pi : p i = q i) (pk : p k = q k) (pj : p j ≤ q j)
    (r : red v q i j k) (b : edge v q j k i)
    (D : Assignment m) (dj : p j = own v j D)
    (f : fails v D k i) (dk : q k < own v k D) : False := by
  obtain ⟨A,ha,ak⟩ := r
  obtain ⟨B,hb⟩ := b
  exact noCycle hn step cl ns ij jk ki ⟨A,ha.1,pi.trans_le ha.2.1,pk.trans_le ha.2.2⟩
    ⟨B,hb.1,pj.trans hb.2.1,pi.trans_le hb.2.2⟩ ⟨D,f,pk.trans_le dk.le,dj.le⟩

theorem leaves (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t) (step : cycleStep v)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : red v q i j k) (b : red v q k j i)
    (c : edge v q j i k) (d : edge v q j k i)
    (C : Assignment m) (ci : q i < own v i C) (ck : q k < own v k C)
    (top : ∀ X, q i < own v i X → q k < own v k X → own v j X ≤ own v j C)
    (leaf : fails v C k i ∨ fails v C i k) : False := by
  let P := fun A => (fails v A k i ∧ q k < own v k A) ∨ (fails v A i k ∧ q i < own v i A)
  have hc : P C := leaf.imp (fun u => ⟨u,ck⟩) (fun u => ⟨u,ci⟩)
  obtain ⟨D,hd,maxD⟩ := chooseMax P (own v j) ⟨C,hc⟩
  let p := Function.update q j (own v j D)
  have pi : p i = q i := Function.update_of_ne ij _ _
  have pj : p j = own v j D := Function.update_self _ _ _
  have pk : p k = q k := Function.update_of_ne jk.symm _ _
  have lj : p j ≤ q j := by
    by_contra! t
    have gj : q j < own v j D := t.trans_eq pj
    rcases hd with ⟨f,g⟩|⟨f,g⟩
    · apply (h i).2 D k f
      intro l nl
      have eq : l = j ∨ l = k := by unfold Agent at *; omega
      rcases eq with rfl|rfl
      · exact gj
      exact g
    apply (h k).2 D i f
    intro l nl
    have eq : l = j ∨ l = i := by unfold Agent at *; omega
    rcases eq with rfl|rfl
    · exact gj
    exact g
  have up (X) (xi : q i < own v i X) (xk : q k < own v k X) : own v j X ≤ p j :=
    ((top X xi xk).trans (maxD C hc)).trans_eq pj.symm
  have cl' : closedAt v p := by
    rintro ⟨X,hX⟩
    exact (hX j).not_ge (up X (pi.symm.trans_lt (hX i)) (pk.symm.trans_lt (hX k)))
  have ns : quiet v p := by
    intro X s t f g
    have st : s ≠ t := by rintro rfl; exact lt_irrefl _ f.1
    by_cases tj : t = j
    · subst t
      apply (h j).2 X s f
      intro l nl
      rw [← show p l = q l from Function.update_of_ne nl _ _]
      exact g l nl
    have gj := g j (Ne.symm tj)
    have cases : (s = k ∧ t = i) ∨ (s = i ∧ t = k) ∨ (s = j ∧ t = i) ∨ (s = j ∧ t = k) := by omega
    apply gj.not_ge
    rcases cases with ⟨e,u⟩|⟨e,u⟩|⟨e,u⟩|⟨e,u⟩ <;> subst s <;> subst t
    · exact (maxD X (Or.inl ⟨f,pk.symm.trans_lt (g k ki)⟩)).trans_eq pj.symm
    · exact (maxD X (Or.inr ⟨f,pi.symm.trans_lt (g i ki.symm)⟩)).trans_eq pj.symm
    · exact stopMiddle hs ij jk ki a _ up X f (pk.symm.trans_lt (g k ki))
    exact stopMiddle hs jk.symm ij.symm ki.symm b _ (fun Y y z => up Y z y) X f
      (pi.symm.trans_lt (g i ki.symm))
  rcases hd with ⟨f,dk⟩|⟨f,di⟩
  · exact newRed hn step cl' ns ij jk ki pi pk lj a d D pj f dk
  exact newRed hn step cl' ns jk.symm ij.symm ki.symm pk pi lj b c D pj f di

theorem path (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t)
    (step : cycleStep v) (cl : closedAt v q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : red v q i j k) (b : red v q k j i)
    (c : edge v q j i k) (d : edge v q j k i) : False := by
  obtain ⟨A,ha,ak⟩ := a
  obtain ⟨X,hi,hk⟩ := raise_own v A i j k ki.symm jk ha.1
  let P := fun B => q i < own v i B ∧ q k < own v k B
  obtain ⟨B,⟨bi,bk⟩,top⟩ := chooseMax P (own v j) ⟨X,ha.2.1.trans_lt hi,ak.trans_eq hk⟩
  obtain ⟨C,po,le⟩ := improve v B
  have ci : q i < own v i C := bi.trans_le (le i)
  have ck : q k < own v k C := bk.trans_le (le k)
  have up (D) (di : q i < own v i D) (dk : q k < own v k D) : own v j D ≤ own v j C :=
    (top D ⟨di,dk⟩).trans (le j)
  have rev (D) (dk : q k < own v k D) (di : q i < own v i D) : own v j D ≤ own v j C :=
    up D di dk
  have nf : ¬ fair v C := fun hh => hn ⟨C,hh,po⟩
  unfold fair at nf
  push Not at nf
  obtain ⟨s,t,f⟩ := nf
  change fails v C s t at f
  have st : s ≠ t := by rintro rfl; exact lt_irrefl _ f.1
  have tj : t ≠ j := by
    intro e; subst t
    apply (h j).2 C s f
    intro l lj
    have e' : l = i ∨ l = k := by unfold Agent at *; omega
    rcases e' with rfl|rfl
    · exact ci
    exact ck
  have cases : (s = j ∧ t = i) ∨ (s = j ∧ t = k) ∨ (s = k ∧ t = i) ∨ (s = i ∧ t = k) := by unfold Agent at *; omega
  have a' : red v q i j k := ⟨A,ha,ak⟩
  rcases cases with ⟨e,g⟩|⟨e,g⟩|⟨e,g⟩|⟨e,g⟩ <;> subst s <;> subst t
  · exact reverseImpossible hs ij jk ki a' C ck up f
  · exact reverseImpossible hs jk.symm ij.symm ki.symm b C ci rev f
  · exact leaves hn hs h step ij jk ki a' b c d C ci ck up (Or.inl f)
  exact leaves hn hs h step ij jk ki a' b c d C ci ck up (Or.inr f)

theorem growing (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t)
    (step : cycleStep v) (cl : closedAt v q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (_a : edge v q i j k) (b : edge v q j i k) (r : red v q k j i) : False := by
  have deny : ¬ edge v q i k j := by
    obtain ⟨A,ha,_⟩ := r
    exact fun e => noCycle hn step cl (fun X s t => (h t).2 X s) jk.symm ij.symm ki.symm ⟨A,ha⟩ b e
  have d : edge v q j k i := (incoming h ki.symm jk.symm ij.symm).resolve_left deny
  have re : edge v q k j i := by obtain ⟨A,ha,_⟩ := r; exact ⟨A,ha⟩
  rcases opposite hn hs h jk ki ij d re with u|u
  · exact path hn hs h step cl ij jk ki u r b d
  obtain ⟨A,ha,_⟩ := u
  exact deny ⟨A,ha⟩

theorem antisym (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t)
    (step : cycleStep v) (cl : closedAt v q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge v q i j k) (b : edge v q j i k) : False := by
  rcases opposite hn hs h ij jk ki a b with r|r
  · exact growing hn hs h step cl ij.symm ki.symm jk.symm b a r
  exact growing hn hs h step cl ij jk ki a b r

theorem cyclic (hn : elusive v) (hs : same v) (h : ∀ t, rim v q t)
    (step : cycleStep v) (cl : closedAt v q)
    (ij : i ≠ j) (jk : j ≠ k) (ki : k ≠ i)
    (a : edge v q i j k) : False := by
  have c : edge v q k i j := (incoming h ij.symm ki.symm jk.symm).resolve_left
    (antisym hn hs h step cl ij jk ki a)
  have b : edge v q j k i := (incoming h ki.symm jk.symm ij.symm).resolve_left
    (antisym hn hs h step cl ki ij jk c)
  exact noCycle hn step cl (fun X s t => (h t).2 X s) ij jk ki a b c

theorem finish (hs : same v) (step : cycleStep v) : ∃ A, fair v A ∧ efficient v A := by
  by_contra hn
  rcases mixed_manna_joint_boundary m v with sol|⟨q,h,cl⟩
  · exact hn sol
  rcases incoming (i:=0) (j:=1) (k:=2) h (by decide) (by decide) (by decide) with a|a
  · exact cyclic hn hs h step cl (by decide) (by decide) (by decide) a
  exact cyclic hn hs h step cl (by decide) (by decide) (by decide) a
end MannaCycle

theorem ef1_po_mixed_manna_three_of_cyclic_escape (m : ℕ)
    (step : ∀ v : Fin 3 → Fin m → ℝ, MannaCycle.same v → MannaCycle.cycleStep v)
    (v : Fin 3 → Fin m → ℝ) :
    ∃ A, MixedManna.fair v A ∧ MixedManna.efficient v A := by
  have s : MannaCycle.same (MannaUnify.clip v) := MannaUnify.clip_sign v
  obtain ⟨A,h,p⟩ := MannaCycle.finish s (step _ s)
  exact ⟨A,MannaUnify.lower v A h p⟩
