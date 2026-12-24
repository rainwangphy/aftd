import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsThreeLabelExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsThreeDistinctFailureBound
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualFull
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_fixed_label_extension

Topic: fair_division   Node: 7cce0c36b2c8

Provenance: original. Related work: OP-4106, session 5 of subadditive_half_mms. Generalizes the growth inequality of mms_three_label_extension to any fixed number of rows with sufficiently many labels. See experiments 75865 and 75866, state/campaigns/subadditive_half_mms/many_rows.md and arXiv:2502.05141 on subadditive ordinal shares.

For every fixed k ≥ 3 there exists a natural N depending only on k. For every natural n ≥ N, every type α of goods with decidable equality, and k+1 agents indexed by Fin (k+1), take n pairwise disjoint finite classes per agent with a monotone self-dual winning rule per class. Let P be the finite set of all feasible tuples of labels in Fin n for just the last k agents (indexed by i.succ for i in Fin k), and G the finite set of all feasible tuples for all k+1 agents. Then (n−k) * P.card ≤ G.card. A feasible tuple chooses one class per participating agent and admits pairwise disjoint winning sets for those labels. Tuples count once regardless of how many sets realize them.
-/

set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

namespace MmsPruning
open Classical Finset MmsTrio
noncomputable section
variable {α : Type} [DecidableEq α] {n k : ℕ}
variable {F : Fin k → Row α n} {E : Finset (Word k n)}

def Possible (F : Fin k → Row α n) (p : Word k n) : Prop :=
  ∃ X : Fin k → Finset α, (∀ i, ((F i).atL (p i)).W (X i)) ∧
    Pairwise fun i j => Disjoint (X i) (X j)

def Different (F : Fin k → Row α n) (p : Word k n) : Prop :=
  Pairwise fun i j => ((F i).atL (p i)).W ≠ ((F j).atL (p j)).W

lemma diff {p : Word k n} (h : Possible F p) : Different F p := by
  obtain ⟨X,g,d⟩ := h
  intro i j ne eq
  have b := g j
  rw [← eq] at b
  exact clash _ (g i) b (d ne)

lemma failed_of {p : Word k n} (no : ¬ Possible F p) (U : Finset α) :
    ¬ Pack F univ p U := by
  rintro ⟨X,h,g⟩
  exact no ⟨X,fun i => (h i (mem_univ _)).1,fun i j ne => g i (mem_univ _) j (mem_univ _) ne⟩

lemma core (x : Rule α) {S : Finset α} (w : x.W S) :
    ∃ U ⊆ S, x.W U ∧ ∀ y : Rule α, y.W = x.W → U ⊆ y.C := by
  let A := S.powerset.filter x.W
  obtain ⟨U,hU,m⟩ := exists_min_image A Finset.card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,w⟩⟩
  obtain ⟨u,win⟩ := mem_filter.mp hU
  have sub := mem_powerset.mp u
  refine ⟨U,sub,win,fun y eq => ?_⟩
  have b : x.W (y.C ∩ U) := by rw [← eq,mms_self_dual_local y.dual,eq]; exact win
  have c := m _ (mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_right.trans sub),b⟩)
  exact (eq_of_subset_of_card_le inter_subset_right c).symm.subset.trans inter_subset_left

def active (F : Fin k → Row α n) (i : Fin k) :=
  univ.filter fun a => ∃ j, ((F i).atL a).W ∉ rules (F j)

lemma activity {p : Word k n} (h : Different F p) (no : ¬Possible F p)
    (x y : Fin k) (xy : x ≠ y) :
    ∃ i, i ≠ x ∧ i ≠ y ∧ p i ∈ active F i := by
  by_contra! hh
  let a (i : Fin k) := (F i).atL (p i)
  obtain ⟨V,vx,vy⟩ := pair (a x) (a y) (h xy)
  let S (i : Fin k) := if i = x then V else if i = y then (a y).C \ V else (a i).C
  have win (i) : (a i).W (S i) := by
    by_cases e : i = x
    · subst i; simpa [S] using vx
    by_cases d : i = y
    · subst i; simpa [S,e] using vy
    simpa [S,e,d] using (mms_self_dual_full (a i).dual).2.1
  choose U sub ok small using fun i => core (a i) (win i)
  have sep {i j} (ne : i ≠ j) (ix : i ≠ x) (iy : i ≠ y) : Disjoint (U i) (U j) := by
    have hit : (a i).W ∈ rules (F j) :=
      Classical.byContradiction fun g => hh i ix iy (mem_filter.mpr ⟨mem_univ _,j,g⟩)
    obtain ⟨l,_,hl⟩ := mem_image.mp hit
    have ll : l ≠ p j := by
      intro eq
      subst l
      exact h ne hl.symm
    exact ((F j).sep _ _ ll).mono (small _ _ hl) (small _ _ rfl)
  have both : Disjoint (U x) (U y) := (off (a y).C V).symm.mono
    (by simpa [S] using sub x) (by simpa [S,xy.symm] using sub y)
  apply no
  refine ⟨U,ok,?_⟩
  intro i j ne
  by_cases ix : i = x
  · subst i
    by_cases jy : j = y
    · subst j; exact both
    exact (sep ne.symm ne.symm jy).symm
  by_cases iy : i = y
  · subst i
    by_cases jx : j = x
    · subst j; exact both.symm
    exact (sep ne.symm jx ne.symm).symm
  exact sep ne ix iy

lemma active_bound (F : Fin k → Row α n) (Z : Row α n) (b : ℕ)
    (bound : ∀ i, (avoid (F i) (rules Z)).card ≤ b) (i : Fin k) :
    (active F i).card ≤ k * (2*b) := by
  let D j := avoid (F i) (rules (F j))
  have est (j) : (D j).card ≤ 2*b := by
    have sub : rules (F i) \ rules (F j) ⊆
        (rules (F i) \ rules Z) ∪ (rules Z \ rules (F j)) := by
      intro t ht
      obtain ⟨a,c⟩ := mem_sdiff.mp ht
      by_cases g : t ∈ rules Z
      · exact mem_union_right _ (mem_sdiff.mpr ⟨g,c⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,g⟩)
    have x := card_sdiff_add_card_inter (rules Z) (rules (F j))
    have y := card_sdiff_add_card_inter (rules (F j)) (rules Z)
    rw [inter_comm,size] at x
    rw [size] at y
    have u := bound i
    have v := bound j
    unfold D
    rw [avoided] at u v ⊢
    have r := (card_le_card sub).trans (card_union_le _ _)
    omega
  have h : active F i ⊆ univ.biUnion D := by
    intro a ha
    obtain ⟨_,j,hj⟩ := mem_filter.mp ha
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  exact (card_le_card h).trans (card_biUnion_le.trans
    ((sum_le_sum (s:=univ) fun j _ => est j).trans_eq (by simp)))

lemma cylinder {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) (U : Finset (Fin n)) :
    (univ.filter fun p : ι → Fin n => p i ∈ U).card =
      U.card * n^(Fintype.card ι - 1) := by
  let J := univ.erase i
  let f (p : ι → Fin n) := (p i, fun z : ↥J => p z.val)
  have eq : (univ.filter fun p : ι → Fin n => p i ∈ U).card =
      (U ×ˢ (univ : Finset (↥J → Fin n))).card := by
    refine card_bij' (fun p _ => f p)
      (fun z _ j => if h : j = i then z.1 else z.2 ⟨j,mem_erase.mpr ⟨h,mem_univ _⟩⟩)
      (fun p hp => mem_product.mpr ⟨(mem_filter.mp hp).2,mem_univ _⟩) ?_ ?_ ?_
    · intro z hz
      simp [(mem_product.mp hz).1]
    · intro p _
      funext j
      by_cases h : j = i <;> simp [h,f]
    · intro z _
      apply Prod.ext
      · simp [f]
      funext j
      have h := (mem_erase.mp j.prop).1
      simp [f,h]
  rw [eq,card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
  rw [show J.card = Fintype.card ι - 1 by unfold J; rw [card_erase_of_mem (mem_univ i),card_univ]]

lemma projected_active {b : ℕ} (hd : Distinct F E)
    (fail : ∀ p ∈ E, ¬ Possible F p) (bound : ∀ i, (active F i).card ≤ b) :
    Projection E (k * (b * n^(k-3))) := by
  intro x y xy
  let I := ({x,y} : Finset (Fin k))ᶜ
  have size : Fintype.card ↥I = k-2 := by unfold I; rw [Fintype.card_coe,card_compl,card_pair xy,Fintype.card_fin]
  let D (i : ↥I) := univ.filter fun p : ↥I → Fin n => p i ∈ active F i.val
  have sub : E.image (skipTwo x y) ⊆ univ.biUnion D := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨j,jx,jy,hj⟩ := activity (hd p hp) (fail p hp) x y xy
    exact mem_biUnion.mpr ⟨⟨j,by simp [I,jx,jy]⟩,mem_univ _,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have c (i : ↥I) : (D i).card ≤ b * n^(k-3) := by
    unfold D
    erw [cylinder i (active F i.val),size,show k-2-1 = k-3 by omega]
    exact Nat.mul_le_mul_right _ (bound _)
  refine (card_le_card sub).trans (card_biUnion_le.trans
    ((sum_le_sum (s:=univ) fun i _ => c i).trans ?_))
  rw [sum_const,card_univ,size,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)

lemma repeats (F : Fin k → Row α n) (i : Fin k) (a : Fin n) :
    (univ.filter fun p : Word k n => p i = a ∧ ¬ Different F p).card ≤
      k^2 * n^(k-2) := by
  let S := univ.filter fun z : Fin k × Fin k => z.1 ≠ i ∧ z.1 ≠ z.2
  let X (z : Fin k × Fin k) := univ.filter fun p : Word k n =>
    p i = a ∧ ((F z.1).atL (p z.1)).W = ((F z.2).atL (p z.2)).W
  have cover : (univ.filter fun p : Word k n => p i = a ∧ ¬ Different F p) ⊆ S.biUnion X := by
    intro p hp
    obtain ⟨_,hi,d⟩ := mem_filter.mp hp
    by_contra no
    apply d
    intro j l jl e
    by_cases h : j = i
    · subst j
      exact no (mem_biUnion.mpr ⟨(l,i),mem_filter.mpr ⟨mem_univ _,jl.symm,jl.symm⟩,
        mem_filter.mpr ⟨mem_univ _,hi,e.symm⟩⟩)
    exact no (mem_biUnion.mpr ⟨(j,l),mem_filter.mpr ⟨mem_univ _,h,jl⟩,
      mem_filter.mpr ⟨mem_univ _,hi,e⟩⟩)
  have c (z : Fin k × Fin k) (hz : z ∈ S) : (X z).card ≤ n^(k-2) := by
    obtain ⟨j,l⟩ := z
    obtain ⟨_,ji,jl⟩ := mem_filter.mp hz
    change j ≠ i at ji
    change j ≠ l at jl
    have a1 : Set.InjOn (skipTwo (n:=n) i j) (X (j,l)) := by
      intro p hp q hq g
      obtain ⟨_,pi,ep⟩ := mem_filter.mp hp
      obtain ⟨_,qi,eq⟩ := mem_filter.mp hq
      have fix (r) (ne : r ≠ j) : p r = q r := by
        by_cases e : r = i
        · subst r; exact pi.trans qi.symm
        exact congrFun g ⟨r,by simp [e,ne]⟩
      funext r
      by_cases e : r = j
      · subst r
        apply distinct (F j)
        exact ep.trans ((congrArg (fun b => ((F l).atL b).W) (fix l jl.symm)).trans eq.symm)
      exact fix r e
    rw [←card_image_of_injOn a1]
    exact (card_le_univ _).trans_eq (by rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,card_compl,card_pair ji.symm,Fintype.card_fin])
  refine (card_le_card cover).trans (card_biUnion_le.trans ((sum_le_sum c).trans ?_))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp [sq]))

def loss (k : ℕ) := k^2 + factor k

lemma fixed_loss (hk : 3 ≤ k) (F : Fin k → Row α n) (i : Fin k) (a : Fin n) :
    (univ.filter fun p : Word k n => p i = a ∧ ¬ Possible F p).card ≤
      loss k * n^(k-2) := by
  let D := univ.filter fun p : Word k n => Different F p ∧ ¬ Possible F p
  have fail : Failed F D := fun p hp => failed_of (mem_filter.mp hp).2.2
  have one := count hk (fun p hp => (mem_filter.mp hp).2.1) fail
  have sub : (univ.filter fun p : Word k n => p i = a ∧ ¬ Possible F p) ⊆
      (univ.filter fun p => p i = a ∧ ¬ Different F p) ∪ D := by
    intro p hp
    obtain ⟨_,e,x⟩ := mem_filter.mp hp
    by_cases h : Different F p
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h,x⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,h⟩)
  unfold loss
  rw [add_mul]
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (repeats F i a) one))

lemma savings (hk : 3 ≤ k) (P : Finset (Word k n)) (hp : ∀ p, p ∈ P ↔ Possible F p)
    (A : Finset (Fin n)) (i : Fin k) :
    A.card * n^(k-1) ≤ (P.filter fun p => p i ∈ A).card +
      A.card * (loss k * n^(k-2)) := by
  let B (a) := univ.filter fun p : Word k n => p i = a ∧ ¬ Possible F p
  have h : (univ.filter fun p : Word k n => p i ∈ A) ⊆
      (P.filter fun p => p i ∈ A) ∪ A.biUnion B := by
    intro p hg
    have m := (mem_filter.mp hg).2
    by_cases b : Possible F p
    · exact mem_union_left _ (mem_filter.mpr ⟨(hp _).mpr b,m⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p i,m,mem_filter.mpr ⟨mem_univ _,rfl,b⟩⟩)
  have c := (card_le_card h).trans (card_union_le _ _)
  erw [cylinder i A,Fintype.card_fin] at c
  exact c.trans (Nat.add_le_add_left (card_biUnion_le.trans
    ((sum_le_sum (s:=A) fun a _ => fixed_loss hk F i a).trans_eq (by simp))) _)

def threshold (k : ℕ) := loss k + factor (k+1) * (k+1) * (k+1) * 2

def restRows (F : Fin (k+1) → Row α n) := fun i : Fin k => F i.succ

lemma pays (hk : 3 ≤ k) (hn : threshold k ≤ n) (F : Fin (k+1) → Row α n)
    (P : Finset (Word k n)) (hp : ∀ p, p ∈ P ↔ Possible (restRows F) p)
    (D : Finset (Word (k+1) n)) (hd : Distinct F D) (hf : ∀ p ∈ D, ¬ Possible F p) :
    ∃ i : Fin k, D.card ≤ (P.filter fun p => p i ∈ avoid (F i.succ) (rules (F 0))).card := by
  let A (i : Fin k) := avoid (F i.succ) (rules (F 0))
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i,_,h⟩ := exists_max_image univ (fun i => (A i).card) univ_nonempty
  let b := (A i).card
  have est (j : Fin (k+1)) : (avoid (F j) (rules (F 0))).card ≤ b := by
    cases j using Fin.cases with
    | zero => simp [avoided]
    | succ l => exact h l (mem_univ _)
  have cap := projected_active hd hf (active_bound F (F 0) b est)
  have d := count_proj cap (by omega) hd (fun p h => failed_of (hf p h))
  have c := savings hk P hp (A i) i
  have pay : D.card + b * (loss k * n^(k-2)) ≤ b * n^(k-1) := by
    refine (Nat.add_le_add_right d _).trans ?_
    rw [show k+1-3 = k-2 by omega]
    conv_rhs => rw [show k-1 = k-2+1 by omega,pow_succ]
    exact le_trans (le_of_eq (show _ = b * (n^(k-2) * threshold k) from by unfold threshold; ring))
      (Nat.mul_le_mul_left b (Nat.mul_le_mul_left _ hn))
  exact ⟨i,Nat.le_of_add_le_add_right (pay.trans c)⟩

def repeated (F : Fin (k+1) → Row α n) (p : Word k n) :=
  univ.filter fun a : Fin n =>
    ∃ j : Fin k, ((F j.succ).atL (p j)).W = ((F 0).atL a).W

lemma cost (F : Fin (k+1) → Row α n) (p : Word k n) (i : Fin k) :
    (repeated F p).card + (if p i ∈ avoid (F i.succ) (rules (F 0)) then 1 else 0) ≤ k := by
  let f (j : Fin k) := ((F j.succ).atL (p j)).W
  let A := univ.filter fun j => f j ∈ rules (F 0)
  have sub : (repeated F p).image (fun a => ((F 0).atL a).W) ⊆ A.image f := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨_,j,hj⟩ := mem_filter.mp ha
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,by unfold f; rw [hj]; exact MmsTrio.mem (F 0) a⟩,hj⟩
  have c := (card_le_card sub).trans card_image_le
  rw [card_image_of_injective _ (distinct _)] at c
  split
  next h =>
    have s : A ⊆ univ.erase i := by
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro e
      subst j
      exact (mem_filter.mp h).2 (mem_filter.mp hj).2
    have w := c.trans (card_le_card s)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at w
    have := i.isLt
    omega
  exact (Nat.add_zero _).le.trans (c.trans ((card_le_univ _).trans (by simp)))

def addFirst (k n : ℕ) : Fin n × Word k n ≃ Word (k+1) n :=
  Fin.consEquiv fun _ => Fin n

lemma new_diff {F : Fin (k+1) → Row α n} {p : Word k n} {a : Fin n}
    (g : Possible (restRows F) p) (nr : a ∉ repeated F p) :
    Different F (addFirst k n (a,p)) := by
  have d (j : Fin k) : ((F j.succ).atL (p j)).W ≠ ((F 0).atL a).W :=
    fun e => nr (mem_filter.mpr ⟨mem_univ _,j,e⟩)
  intro i j ne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · simpa [addFirst] using (d _).symm
  · simpa [addFirst] using d _
  · rename_i i j
    simpa [addFirst,restRows] using diff g (show i ≠ j from fun e => ne (congrArg Fin.succ e))

lemma extension (hk : 3 ≤ k) (hn : threshold k ≤ n) (F : Fin (k+1) → Row α n)
    (P : Finset (Word k n)) (G : Finset (Word (k+1) n))
    (hp : ∀ p, p ∈ P ↔ Possible (restRows F) p) (hg : ∀ p, p ∈ G ↔ Possible F p) :
    (n-k) * P.card ≤ G.card := by
  let D := univ.filter fun p : Word (k+1) n => Different F p ∧ ¬Possible F p
  obtain ⟨i,hi⟩ := pays hk hn F P hp D (fun p h => (mem_filter.mp h).2.1)
    (fun p h => (mem_filter.mp h).2.2)
  let rep (p) := (repeated F p).image (fun a => addFirst k n (a,p))
  let H := P.biUnion rep
  have m : H.card + D.card ≤ P.card * k := by
    have c := sum_le_sum (s:=P) fun p _ => cost F p i
    rw [sum_add_distrib,sum_boole,Nat.cast_id,sum_const,smul_eq_mul] at c
    have s : H.card ≤ ∑ p ∈ P, (repeated F p).card :=
      card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
    exact (Nat.add_le_add s hi).trans c
  have sub : (univ ×ˢ P).image (addFirst k n) ⊆ G ∪ (H ∪ D) := by
    intro q hq
    obtain ⟨⟨a,p⟩,h,rfl⟩ := mem_image.mp hq
    have u : p ∈ P := (mem_product.mp h).2
    by_cases won : Possible F (addFirst k n (a,p))
    · exact mem_union_left _ ((hg _).mpr won)
    apply mem_union_right
    by_cases r : a ∈ repeated F p
    · exact mem_union_left _ (mem_biUnion.mpr ⟨p,u,mem_image_of_mem _ r⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,new_diff ((hp _).mp u) r,won⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans m) _))
  rw [card_image_of_injective _ (addFirst k n).injective,card_product,card_univ,
    Fintype.card_fin,mul_comm P.card k] at h
  rw [Nat.sub_mul]
  omega

end
end MmsPruning

theorem mms_fixed_label_extension (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (α : Type) [DecidableEq α]
      (C : Fin (k+1) → Fin n → Finset α)
      (W : Fin (k+1) → Fin n → Finset α → Prop),
      (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) →
      (∀ i j, mms_self_dual (C i j) (W i j)) →
      ∀ (P : Finset (Fin k → Fin n)) (G : Finset (Fin (k+1) → Fin n)),
      (∀ p, p ∈ P ↔ ∃ X : Fin k → Finset α,
        (∀ i, W i.succ (p i) (X i)) ∧ Pairwise fun i j => Disjoint (X i) (X j)) →
      (∀ q, q ∈ G ↔ ∃ X : Fin (k+1) → Finset α,
        (∀ i, W i (q i) (X i)) ∧ Pairwise fun i j => Disjoint (X i) (X j)) →
      (n-k) * P.card ≤ G.card := by
  refine ⟨MmsPruning.threshold k,?_⟩
  intro n hn α inst C W sep dual P G hp hg
  let F (i : Fin (k+1)) := MmsTrio.make n (C i) (W i) (sep i) (dual i)
  exact MmsPruning.extension hk hn F P G hp hg
