import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxParetoLockValues

/-!
# efx_separated_marks_at_partial_maximum

Topic: fair_division   Node: 23615bd3443b

Provenance: original. Related work: OP-7, IN-3824, experiments 99002, 99004 and 99005. Uses the first three rows of the seven-good calibration in efx_pareto_lock_values, from arXiv:2002.05119 §5. The two additional seats have different functions. One sets thresholds and the next forces that seat into place. This decides the collision inference for actual restricted transfers at a partial maximum. It does not refute existence of complete EFX.

Using the definitions in EfxActualMark, the theorem has no hypotheses and asserts all of the following together. For every agent i and every item x, the item value u i x is strictly positive. For every agent i the additive value V i is injective on bundles. For all i in Fin 3 and g in Fin 7, base at i,g equals efx_pareto_lock_values at those indices (using the natural inclusions).
Feasible X holds. Every feasible T weakly improving the payment of every agent over X equals X. For every feasible T and every j, if 9 and 10 both belong to T j then T equals X. The union of X over all indices equals univ.erase 6. For each j, all i value X j at most as much as X i if and only if j is 0 or 1.
The named forced moves and stops all hold. These are Forced 0 (start 0) 1 {2,3,6} Y and Stop 0 1 Y, then Forced 1 (start 1) 2 {4,6} second, Forced 1 second 0 {5} third, Forced 1 third 0 {0,2} Z, and Stop 1 0 Z.
The union of Y is univ and its seats are pairwise disjoint. The union of Z is univ and its seats are pairwise disjoint. For all i and j each deletion from Y j has i-value at most d i, and each deletion from Z j has i-value at most r i. Both V 0 (Y 0) and V 0 (Y 1) are below d 0, which is below V 0 (X 0). Both V 1 (Z 0) and V 1 (Z 1) are below r 1, which is below V 1 (X 1). The four unique marks mark 0 3, mark 3 4, otherMark 1 3 and otherMark 3 4 hold. For every permutation σ of agents, Y composed with σ is infeasible. For every permutation σ of agents, Z composed with σ is infeasible.
The set pool equals Y 0 union Y 1. The cardinality of pool.powerset filtered by affordable equals 3. For every C in that powerset satisfying affordable, every row except 2 passes the test against all seats of assign C on her assigned seat. Row 2 passes on Y 2 against every seat of assign C except 1 and fails against pool minus C. The set back equals Z 0 union Z 1, and back.powerset filtered by buy equals the empty set. Finally Feasible sol holds and the union of sol is univ.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option synthInstance.maxSize 220
namespace EfxActualMark
open Finset
abbrev Agent := Fin 5
abbrev Item := Fin 11
abbrev Bag := Finset Item
abbrev Market := Agent → Bag

def base : Agent → Item → ℕ :=
  ![![81,21,121,21,1,171,11,162,1,1,1],
    ![51,1,91,41,101,1,31,151,1,1,1],
    ![1,1,1,1,91,101,21,100,1,1,1],
    ![1,1,1,1,1,1,1,100,100,199,1],
    ![1,1,1,1,1,1,1,1,1,30,30]]

def u (i : Agent) (x : Item) : ℕ := 2048 * base i x + 2^x.val
def V (i : Agent) (A : Bag) : ℕ := ∑ x ∈ A, u i x
def X : Market := ![{1,2,3},{0,4},{5},{7,8},{9,10}]
def Y : Market := ![{0,1,4},{2,3,6},{5},{7,8},{9,10}]
def Z : Market := ![{0,2},{1,3,5},{4,6},{7,8},{9,10}]
def test (i : Agent) (A B : Bag) : Prop := ∀ x ∈ B, V i (B.erase x) ≤ V i A
instance (i : Agent) (A B : Bag) : Decidable (test i A B) := by unfold test; infer_instance

def Feasible (W : Market) : Prop :=
  (∀ i j, i ≠ j → Disjoint (W i) (W j)) ∧
  (∀ i j, test i (W i) (W j))

instance (W : Market) : Decidable (Feasible W) := by unfold Feasible; infer_instance

def F : Market := ![{7},{7},{7},{9},{9,10}]
def Above (T : Market) : Prop := Feasible T ∧ ∀ i, V i (F i) ≤ V i (T i)

variable {T : Market}

lemma ban (h : Above T) {i j : Agent} {x : Item} (mem : x ∈ T i) (ne : i ≠ j) : x ∉ T j :=
  disjoint_left.mp (h.1.1 i j ne) mem

lemma cap (i : Agent) (L : Bag) (miss : ∀ x ∈ L, x ∉ T i) :
    V i (T i) ≤ V i (univ \ L) := by
  apply sum_le_sum_of_subset
  exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hx' => miss _ hx' hx⟩

lemma need (h : Above T) (i : Agent) (g : Item) (L : Bag)
    (miss : ∀ x ∈ L, x ∉ T i) (low : V i (univ \ insert g L) < V i (F i)) :
    g ∈ T i := by
  by_contra no
  have r : ∀ x ∈ insert g L, x ∉ T i := by rw [forall_mem_insert]; exact ⟨no,miss⟩
  exact low.not_ge ((h.2 i).trans (cap _ _ r))

lemma veto (h : Above T) (i j : Agent) (g : Item) (L S : Bag)
    (miss : ∀ x ∈ L, x ∉ T i) (held : ∀ x ∈ S, x ∈ T j) (has : g ∈ T j)
    (out : g ∉ S) (low : V i (univ \ L) < V i S) : False := by
  have sub : S ⊆ (T j).erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun e => out (e ▸ hx),held x hx⟩
  have r : V i S ≤ V i ((T j).erase g) := sum_le_sum_of_subset sub
  exact low.not_ge (r.trans ((h.1.2 i j _ has).trans (cap _ _ miss)))

lemma rigid (h : Above T) : T = X := by
  have a9 := need h 4 9 ∅ (by simp) (by decide +kernel)
  have a10 := need h 4 10 ∅ (by simp) (by decide +kernel)
  have m (i : Agent) (hi : i ≠ 4) : ∀ x ∈ ({9,10} : Bag), x ∉ T i := by
    simp [ban h a9 hi.symm,ban h a10 hi.symm]
  have a7 := need h 3 7 _ (m 3 (by decide)) (by decide +kernel)
  have a8 := need h 3 8 _ (m 3 (by decide)) (by decide +kernel)
  have sm (i : Agent) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      ∀ x ∈ ({7,8,9,10} : Bag), x ∉ T i := by
    simp [ban h a7 h3.symm,ban h a8 h3.symm,ban h a9 h4.symm,ban h a10 h4.symm]
  have t0 := sm 0 (by decide) (by decide)
  have t1 := sm 1 (by decide) (by decide)
  have t2 := sm 2 (by decide) (by decide)
  have a5 : 5 ∈ T 2 := by
    by_contra n5
    have a4 := need h 2 4 (insert 5 {7,8,9,10})
      (by rw [forall_mem_insert]; exact ⟨n5,t2⟩) (by decide +kernel)
    have a6 := need h 2 6 (insert 5 {7,8,9,10})
      (by rw [forall_mem_insert]; exact ⟨n5,t2⟩) (by decide +kernel)
    have cut : ∀ x ∈ ({4,6,7,8,9,10} : Bag), x ∉ T 1 := by
      rw [forall_mem_insert,forall_mem_insert]
      exact ⟨ban h a4 (by decide),ban h a6 (by decide),t1⟩
    have a0 := need h 1 0 _ cut (by decide +kernel)
    have a2 := need h 1 2 _ cut (by decide +kernel)
    have a3 := need h 1 3 _ cut (by decide +kernel)
    apply veto h 0 1 3 {0,2,3,4,6,7,8,9,10} {0,2} _ _ a3 (by decide) (by decide +kernel)
    · rw [forall_mem_insert,forall_mem_insert,forall_mem_insert,forall_mem_insert,forall_mem_insert]
      exact ⟨ban h a0 (by decide),ban h a2 (by decide),ban h a3 (by decide),
        ban h a4 (by decide),ban h a6 (by decide),t0⟩
    · simp [a0,a2]
  have a2 := need h 0 2 (insert 5 {7,8,9,10})
    (by rw [forall_mem_insert]; exact ⟨ban h a5 (by decide),t0⟩) (by decide +kernel)
  have a4 := need h 1 4 {2,5,7,8,9,10} (by
    rw [forall_mem_insert,forall_mem_insert]
    exact ⟨ban h a2 (by decide),ban h a5 (by decide),t1⟩) (by decide +kernel)
  have a0 : 0 ∈ T 1 := by
    by_contra n0
    have miss : ∀ x ∈ ({0,2,5,7,8,9,10} : Bag), x ∉ T 1 := by
      rw [forall_mem_insert,forall_mem_insert,forall_mem_insert]
      exact ⟨n0,ban h a2 (by decide),ban h a5 (by decide),t1⟩
    have a3 := need h 1 3 _ miss (by decide +kernel)
    have a6 := need h 1 6 _ miss (by decide +kernel)
    apply veto h 2 1 3 {4,6,7,8,9,10} {4,6} _ _ a3 (by decide) (by decide +kernel)
    · rw [forall_mem_insert,forall_mem_insert]
      exact ⟨ban h a4 (by decide),ban h a6 (by decide),t2⟩
    · simp [a4,a6]
  have rem : ∀ x ∈ ({0,4,5,7,8,9,10} : Bag), x ∉ T 0 := by
    rw [forall_mem_insert,forall_mem_insert,forall_mem_insert]
    exact ⟨ban h a0 (by decide),ban h a4 (by decide),ban h a5 (by decide),t0⟩
  have a1 := need h 0 1 _ rem (by decide +kernel)
  have a3 := need h 0 3 _ rem (by decide +kernel)
  have sub (i : Agent) : X i ⊆ T i := by
    fin_cases i <;> simp [X,insert_subset_iff,a0,a1,a2,a3,a4,a5,a7,a8,a9,a10]
  have lim (i j : Agent) (ne : i ≠ j) {x} (hx : x ∈ X j) : x ∉ T i :=
    ban h (sub j hx) ne.symm
  have all : ∀ i, 6 ∉ T i := by
    intro i gi
    have other (j : Agent) (ne : i ≠ j) : T j ⊆ X j := by
      intro x ht
      by_contra bad
      have cover : ∀ k : Agent, ∀ y : Item, y ∉ X k → y ≠ 6 → ∃ r, k ≠ r ∧ y ∈ X r := by
        decide +kernel
      obtain ⟨r,jr,hr⟩ := cover j x bad (fun e => ban h gi ne (e ▸ ht))
      exact lim j r jr hr ht
    have clause : ∀ k : Agent, ∃ r : Agent, k ≠ r ∧ ∃ y ∈ insert 6 (X k),
        V r (X r) < V r ((insert 6 (X k)).erase y) := by decide +kernel
    obtain ⟨r,ir,y,hy,lt⟩ := clause i
    have a : (insert 6 (X i)).erase y ⊆ (T i).erase y :=
      erase_subset_erase _ (insert_subset gi (sub i))
    have b : V r ((insert 6 (X i)).erase y) ≤ V r ((T i).erase y) := sum_le_sum_of_subset a
    have c : V r (T r) ≤ V r (X r) := sum_le_sum_of_subset (other r ir)
    exact lt.not_ge (b.trans ((h.1.2 r i y (insert_subset gi (sub i) hy)).trans c))
  funext i
  apply Subset.antisymm _ (sub i)
  intro x ht
  by_contra bad
  have cover : ∀ k : Agent, ∀ y : Item, y ∉ X k → y ≠ 6 → ∃ r, k ≠ r ∧ y ∈ X r := by
    decide +kernel
  obtain ⟨r,ir,hr⟩ := cover i x bad (fun e => all i (e ▸ ht))
  exact lim i r ir hr ht

lemma maxPay (h : Feasible T) (p : ∀ i, V i (X i) ≤ V i (T i)) : T = X := by
  have b : ∀ i, V i (F i) ≤ V i (X i) := by decide +kernel
  exact rigid ⟨h,fun i => (b i).trans (p i)⟩

lemma locked (h : Feasible T) (j : Agent) (gj : 9 ∈ T j) (hj : 10 ∈ T j) : T = X := by
  have single (i k : Agent) {x y : Item} (hx : x ∈ T k) (hy : y ∈ T k) (ne : x ≠ y) :
      V i {x} ≤ V i (T i) := by
    have sub : ({x} : Bag) ⊆ (T k).erase y :=
      singleton_subset_iff.mpr (mem_erase.mpr ⟨ne,hx⟩)
    exact (show V i {x} ≤ V i ((T k).erase y) from sum_le_sum_of_subset sub).trans (h.2 i k y hy)
  have eq : j = 4 := by
    by_contra ne
    have b : ∀ x ∈ ({9,10} : Bag), x ∉ T 4 := by
      simp [disjoint_left.mp (h.1 j 4 ne) gj,disjoint_left.mp (h.1 j 4 ne) hj]
    exact (show V 4 (univ \ {9,10}) < V 4 {9} by decide +kernel).not_ge
      ((single 4 j gj hj (by decide)).trans (cap _ _ b))
  subst j
  have d3 := single 3 4 gj hj (by decide)
  have must (x : Item) (cost : V 3 (univ \ {x,9,10}) < V 3 {9}) : x ∈ T 3 := by
    by_contra miss
    have dis := disjoint_left.mp (h.1 4 3 (by decide))
    have b : ∀ y ∈ ({x,9,10} : Bag), y ∉ T 3 := by simp [miss,dis gj,dis hj]
    exact cost.not_ge (d3.trans (cap _ _ b))
  have c (i : Agent) : V i {7} ≤ V i (T i) :=
    single i 3 (must 7 (by decide +kernel)) (must 8 (by decide +kernel)) (by decide)
  apply rigid
  refine ⟨h,?_⟩
  intro i
  have a : ({9,10} : Bag) ⊆ T 4 := insert_subset gj (singleton_subset_iff.mpr hj)
  fin_cases i
  · exact c 0
  · exact c 1
  · exact c 2
  · exact d3
  · exact sum_le_sum_of_subset a

def code (A : Bag) : ℕ := ∑ x ∈ A, 2^x.val

lemma code_inj : Function.Injective code := by
  have low : ∀ y : Item, code (univ.filter fun x => x < y) < 2^y.val := by decide +kernel
  have one (A B : Bag) (e : code A = code B) : A ⊆ B := by
    by_contra nsub
    have ne : (A \ B).Nonempty := sdiff_nonempty.mpr nsub
    have eq : code (A \ B) = code (B \ A) := by
      exact sum_sdiff_eq_sum_sdiff_iff.mpr e
    have any : ((A \ B) ∪ (B \ A)).Nonempty := ne.mono subset_union_left
    let x := ((A \ B) ∪ (B \ A)).max' any
    have compare (C D : Bag) (member : x ∈ C) (dis : x ∉ D)
        (mx : ∀ y ∈ D, y ≤ x) (same : code C = code D) : False := by
      have left : code {x} ≤ code C := sum_le_sum_of_subset (singleton_subset_iff.mpr member)
      have right : code D ≤ code (univ.filter fun y => y < x) := by
        apply sum_le_sum_of_subset
        exact fun y hy => mem_filter.mpr ⟨mem_univ _, lt_of_le_of_ne (mx y hy)
          (fun eq => dis (eq ▸ hy))⟩
      have b := left.trans (same.le.trans right)
      exact (low x).not_ge (by simpa [code] using b)
    have mem : x ∈ (A \ B) ∪ (B \ A) := max'_mem _ any
    rcases mem_union.mp mem with h|h
    · exact compare _ _ h (fun k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
        (fun y hy => le_max' _ _ (mem_union_right _ hy)) eq
    · exact compare _ _ h (fun k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1)
        (fun y hy => le_max' _ _ (mem_union_left _ hy)) eq.symm
  exact fun A B e => Subset.antisymm (one A B e) (one B A e.symm)

lemma generic (i : Agent) : Function.Injective (V i) := by
  have split (A : Bag) : V i A = 2048 * (∑ x ∈ A, base i x) + code A := by
    simp [V,u,code,sum_add_distrib,mul_sum]
  have bound (A : Bag) : code A < 2048 :=
    lt_of_le_of_lt (show code A ≤ code univ from sum_le_sum_of_subset (subset_univ _)) (by decide +kernel)
  intro A B h
  exact code_inj (by rw [split,split] at h; have := bound A; have := bound B; omega)

def pool : Bag := {0,1,2,3,4,6}
def d : Agent → ℕ := ![331904,311313,204928,408064,62464]
def affordable (C : Bag) : Prop := d 0 ≤ V 0 C ∧ V 1 C ≤ V 1 (pool \ C)
instance (C : Bag) : Decidable (affordable C) := by unfold affordable; infer_instance
def assign (C : Bag) : Market := ![C,pool \ C,Y 2,Y 3,Y 4]
def bids : Finset Bag := {{1,2,3},{0,1,2},{0,2}}
lemma cuts : pool.powerset.filter affordable = bids := by decide +kernel

def mark (i j : Agent) : Prop := (∃ x ∈ Y j, V i ((Y j).erase x) = d i) ∧
    ∀ k, k ≠ j → ∀ x ∈ Y k, V i ((Y k).erase x) < d i
instance (i j : Agent) : Decidable (mark i j) := by unfold mark; infer_instance

lemma noPerm (σ : Equiv.Perm Agent) : ¬ Feasible (Y ∘ σ) := by
  have reach : ∀ i : Agent, i ≠ 1 → ∀ j : Agent, j = 0 ∨ j = 1 →
      ∃ k : Agent, ¬ test i (Y j) (Y k) := by decide +kernel
  intro p
  have see (j : Agent) (hj : j = 0 ∨ j = 1) : σ.symm j = 1 := by
    by_contra n
    obtain ⟨k,no⟩ := reach _ n _ hj
    exact no (by simpa using p.2 (σ.symm j) (σ.symm k))
  exact absurd (σ.symm.injective ((see 0 (.inl rfl)).trans (see 1 (.inr rfl)).symm)) (by decide)


def sol : Market := ![{3,7,8},{1,2,4},{5,6},{0,9},{10}]
def start (e : Agent) : Market := Function.update X e (insert 6 (X e))
def second : Market := ![{1,2,3},{0,5},{4,6},{7,8},{9,10}]
def third : Market := ![{5},{0,1,2,3},{4,6},{7,8},{9,10}]

def Allowed (e : Agent) (W : Market) (i : Agent) (B : Bag) : Prop :=
  i ≠ e ∧ B ⊂ W e ∧ V i (W i) < V i B ∧ ∀ j, j ≠ e → test j (W j) B
instance (e W i B) : Decidable (Allowed e W i B) := by unfold Allowed; infer_instance

def keep (e : Agent) (W : Market) (i : Agent) (B : Bag) : Prop :=
  V e (W i) ≤ V e (X e) ∧ V e B ≤ V e (X e) ∧ ∀ x ∈ B, V e (B.erase x) < V e (X e)
instance (e W i B) : Decidable (keep e W i B) := by unfold keep; infer_instance

def replace (e : Agent) (W : Market) (i : Agent) (B : Bag) : Market :=
  Function.update (Function.update W i B) e ((W e \ B) ∪ W i)

def Forced (e : Agent) (W : Market) (a : Agent) (C : Bag) (R : Market) :=
  (∀ i B, Allowed e W i B ↔ i = a ∧ B = C) ∧ keep e W a C ∧ replace e W a C = R

def choices (e : Agent) (W : Market) : Finset (Agent × Bag) :=
  (univ ×ˢ (W e).powerset).filter (fun p => Allowed e W p.1 p.2)

lemma check {e W a C R}
    (c : choices e W = {(a,C)}) (k : keep e W a C) (s : ∀ i, replace e W a C i = R i) :
    Forced e W a C R := by
  refine ⟨fun i B => ?_,k,funext s⟩
  have iff : (i,B) ∈ choices e W ↔ Allowed e W i B :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr
      ⟨mem_product.mpr ⟨mem_univ _,mem_powerset.mpr h.2.1.1⟩,h⟩⟩
  rw [← iff,c,mem_singleton,Prod.mk.injEq]

lemma move1 : Forced 0 (start 0) 1 {2,3,6} Y := by apply check <;> decide +kernel
lemma move2 : Forced 1 (start 1) 2 {4,6} second := by apply check <;> decide +kernel
lemma move3 : Forced 1 second 0 {5} third := by apply check <;> decide +kernel
lemma move4 : Forced 1 third 0 {0,2} Z := by apply check <;> decide +kernel

def Stop (e a : Agent) (W : Market) : Prop :=
  (∀ i, i ≠ e → ∀ j, test i (W i) (W j)) ∧
  (∀ j, test a (W e) (W j)) ∧ V a (X a) < V a (W e) ∧ V a (X a) < V a (W a)

instance (e a W) : Decidable (Stop e a W) := by unfold Stop; infer_instance

def r : Agent → ℕ := ![393256,309376,208936,408064,62464]

def otherMark (i j : Agent) : Prop := (∃ x ∈ Z j, V i ((Z j).erase x) = r i) ∧
    ∀ k, k ≠ j → ∀ x ∈ Z k, V i ((Z k).erase x) < r i
instance (i j : Agent) : Decidable (otherMark i j) := by unfold otherMark; infer_instance
lemma noReverse (σ : Equiv.Perm Agent) : ¬ Feasible (Z ∘ σ) := by
  have reach : ∀ i : Agent, i ∈ ({1,3,4} : Finset Agent) → ∀ j : Agent, j ≠ 3 → j ≠ 4 →
      ∃ k : Agent, ¬ test i (Z j) (Z k) := by decide +kernel
  intro p
  have see (i : Agent) (hi : i ∈ ({1,3,4} : Finset Agent)) : σ i = 3 ∨ σ i = 4 := by
    by_contra! n
    obtain ⟨k,no⟩ := reach i hi _ n.1 n.2
    exact no (by simpa using p.2 i (σ.symm k))
  have count : ∀ x y z : Agent, (x = 3 ∨ x = 4) → (y = 3 ∨ y = 4) → (z = 3 ∨ z = 4) →
      x ≠ y → x ≠ z → y ≠ z → False := by decide +kernel
  exact count _ _ _ (see 1 (by decide)) (see 3 (by decide)) (see 4 (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))


def back : Bag := {0,1,2,3,5}
def buy (C : Bag) := r 1 ≤ V 1 C ∧ V 0 C ≤ V 0 (back \ C)
instance (C : Bag) : Decidable (buy C) := by unfold buy; infer_instance
lemma price : back.powerset.filter buy = ∅ := by decide +kernel

end EfxActualMark

open EfxActualMark Finset in

theorem efx_separated_marks_at_partial_maximum :
    (∀ i : Agent, ∀ x : Item, 0 < u i x) ∧ (∀ i, Function.Injective (V i)) ∧
    (∀ i : Fin 3, ∀ g : Fin 7,
       base i.castSucc.castSucc (g.castLE (by decide)) = efx_pareto_lock_values i.castSucc g.castSucc) ∧
    Feasible X ∧ (∀ T : Market, Feasible T → (∀ i, V i (X i) ≤ V i (T i)) → T = X) ∧
    (∀ T : Market, Feasible T → ∀ j, 9 ∈ T j → 10 ∈ T j → T = X) ∧
    (univ.biUnion X = univ.erase 6) ∧ (∀ j, (∀ i, V i (X j) ≤ V i (X i)) ↔ j = 0 ∨ j = 1) ∧
    Forced 0 (start 0) 1 {2,3,6} Y ∧ Stop 0 1 Y ∧
    Forced 1 (start 1) 2 {4,6} second ∧ Forced 1 second 0 {5} third ∧
    Forced 1 third 0 {0,2} Z ∧ Stop 1 0 Z ∧
    (univ.biUnion Y = univ) ∧ (∀ i j, i ≠ j → Disjoint (Y i) (Y j)) ∧
    (univ.biUnion Z = univ) ∧ (∀ i j, i ≠ j → Disjoint (Z i) (Z j)) ∧
    (∀ i j, ∀ x ∈ Y j, V i ((Y j).erase x) ≤ d i) ∧
    (∀ i j, ∀ x ∈ Z j, V i ((Z j).erase x) ≤ r i) ∧
    V 0 (Y 0) < d 0 ∧ V 0 (Y 1) < d 0 ∧ d 0 < V 0 (X 0) ∧
    V 1 (Z 0) < r 1 ∧ V 1 (Z 1) < r 1 ∧ r 1 < V 1 (X 1) ∧
    mark 0 3 ∧ mark 3 4 ∧ otherMark 1 3 ∧ otherMark 3 4 ∧
    (∀ σ : Equiv.Perm Agent, ¬ Feasible (Y ∘ σ)) ∧
    (∀ σ : Equiv.Perm Agent, ¬ Feasible (Z ∘ σ)) ∧
    pool = Y 0 ∪ Y 1 ∧ (pool.powerset.filter affordable).card = 3 ∧
    (∀ C ∈ pool.powerset, affordable C →
      (∀ i, i ≠ 2 → ∀ j, test i (assign C i) (assign C j)) ∧
      (∀ j, j ≠ 1 → test 2 (Y 2) (assign C j)) ∧ ¬ test 2 (Y 2) (pool \ C)) ∧
    back = Z 0 ∪ Z 1 ∧ back.powerset.filter buy = ∅ ∧
    Feasible sol ∧ univ.biUnion sol = univ := by
  refine ⟨?_,generic,?_,?_,fun _ => maxPay,fun _ => locked,?_,?_,
    move1,?_,move2,move3,move4,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,noPerm,noReverse,
    ?_,by rw [cuts]; decide +kernel,?_,?_,price,?_,?_⟩
  all_goals try
    intro C mem good
    have key : C ∈ pool.powerset.filter affordable := mem_filter.mpr ⟨mem,good⟩
    rw [cuts] at key
    simp only [bids,mem_insert,mem_singleton] at key
    rcases key with rfl | rfl | rfl <;> decide +kernel
  all_goals decide +kernel
