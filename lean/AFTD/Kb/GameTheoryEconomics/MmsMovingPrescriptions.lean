import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsPrescribedTwoExtension
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_moving_prescriptions

Topic: fair_division   Node: 20e6c5a07b06

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/pivot.md, experiments 76652,76658. Extends the (4,3,1) case of arXiv:2502.05141 Theorem 3. Compare arXiv:2612.31277 §4.

Let α be a finite type of goods with decidable equality. Fix positive q and natural n≥q+2, m≥q+1, N≥0. There are two rows each of pairwise disjoint finite classes C,E indexed respectively by Fin n, Fin m, each class having a monotone self-dual rule U,V respectively. At every natural time t there are q further pairwise disjoint classes D t i with monotone self-dual rules R t i. For each step from t to t+1 with t<N, one index i changes to a disjoint class, preserving the classes and rules at every other index. For every index some step before N changes its class. Then at some time t≤N one can choose one label a of C and one b of E and find q+2 pairwise disjoint finite sets S,T and B i with U a winning on S, V b winning on T and each rule R t i winning on B i.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}
variable {A : Row α q} {X : Row α n} {Y : Row α m} {R : Finset α}

def whole (A : Row α q) (R : Finset α) :=
  ∀ i, A.C i ⊆ R ∨ Disjoint (A.C i) R

lemma agree (bad : ¬ served A X Y) (w : whole A R)
    {x : Fin n} {y : Fin m} (u : x ∈ safe A X univ) (v : y ∈ safe A Y univ) :
    X.W x R ↔ Y.W y R := by
  have no (S : Finset α) (d : whole A S) (a : X.W x S) (b : Y.W y Sᶜ) : False := by
    have dis : Disjoint (X.C x ∩ S) (Y.C y ∩ Sᶜ) :=
      Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
    obtain ⟨j,f⟩ := reject bad x y ((mms_self_dual_local (X.dual x) _).mpr a)
      ((mms_self_dual_local (Y.dual y) _).mpr b) dis
    have g := (mms_self_dual_local (A.dual j) _).mpr f
    rcases d j with e|e
    · apply (mem_filter.mp u).2 j (mem_univ _)
      refine (A.dual j).1 _ _ ?_ g
      intro z m
      obtain ⟨k,o⟩ := mem_inter.mp m
      exact (mem_inter.mp ((mem_union.mp o).resolve_right fun l =>
        mem_compl.mp (mem_inter.mp l).2 (e k))).1
    apply (mem_filter.mp v).2 j (mem_univ _)
    refine (A.dual j).1 _ _ ?_ g
    intro z m
    obtain ⟨k,o⟩ := mem_inter.mp m
    exact (mem_inter.mp ((mem_union.mp o).resolve_left fun l =>
      disjoint_left.mp e k (mem_inter.mp l).2)).1
  have c : whole A Rᶜ := by
    intro j
    rcases w j with a|a
    · exact Or.inr (Disjoint.mono_left a disjoint_compl_right)
    exact Or.inl fun _ u => mem_compl.mpr fun v => disjoint_left.mp a u v
  constructor
  · intro a
    exact (split Y y R).mpr (no R w a)
  intro b
  exact (split X x R).mpr (fun a => no Rᶜ c a (by simpa))

def value (A : Row α q) (X : Row α n) (R : Finset α) :=
  ∃ x ∈ safe A X univ, X.W x R

lemma read (bad : ¬ served A X Y) (size : q < m) (w : whole A R)
    {x : Fin n} (u : x ∈ safe A X univ) :
    value A X R ↔ X.W x R := by
  obtain ⟨y,v⟩ := card_pos.mp (show 0 < (safe A Y univ).card by
    have c := count A Y univ
    rw [card_univ,Fintype.card_fin] at c
    omega)
  constructor
  · rintro ⟨j,m,h⟩
    exact (agree bad w u v).mpr ((agree bad w m v).mp h)
  exact fun h => ⟨x,u,h⟩

lemma oneSpoiledByRow (A : Row α q) (X : Row α n) (i : Fin q) :
    (univ.filter fun j => A.W i (X.C j)).card ≤ 1 := by
  exact card_le_one.mpr fun _ h _ k => Classical.byContradiction fun n =>
    apart A i (mem_filter.mp h).2 (mem_filter.mp k).2 (X.sep n)

lemma common (A B : Row α q) (X : Row α n) (many : q+2 ≤ n)
    (i : Fin q) (eq : ∀ j, j ≠ i → A.W j = B.W j) :
    ∃ x ∈ safe A X univ, x ∈ safe B X univ := by
  have c := count A X univ
  rw [card_univ,Fintype.card_fin] at c
  by_contra! h
  have e : safe A X univ ⊆ (univ.filter fun j => B.W i (X.C j)) := by
    intro x m
    by_contra no
    apply h x m
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j g
    by_cases a : j=i
    · exact fun w => no (mem_filter.mpr ⟨mem_univ _,a ▸ w⟩)
    rw [←eq _ a]
    exact (mem_filter.mp m).2 j g
  have r := (card_le_card e).trans (oneSpoiledByRow B X i)
  omega
end
end MmsPivot

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}

def proj (A : Row α q) (X : Row α n) (S : Finset (Fin q)) :=
  value A X (S.biUnion A.C)

lemma view {A : Row α q} {X : Row α n} {Y : Row α m} (bad : ¬ served A X Y)
    (many : q+2 ≤ n) (size : q < m) {x : Fin n} (u : x ∈ safe A X univ)
    (S : Finset (Fin q)) (R : Finset α)
    (inS : ∀ j ∈ S, A.C j ⊆ R) (out : ∀ j ∉ S, Disjoint (A.C j) R) :
    proj A X S ↔ value A X R := by
  have w : whole A R := fun j => if h : j ∈ S then Or.inl (inS _ h) else Or.inr (out _ h)
  have w' : whole A (S.biUnion A.C) := by
    intro j
    by_cases g : j ∈ S
    · exact Or.inl fun _ l => mem_biUnion.mpr ⟨j,g,l⟩
    right
    apply disjoint_left.mpr
    intro z l m
    obtain ⟨k,p,q⟩ := mem_biUnion.mp m
    exact disjoint_left.mp (A.sep (show j ≠ k by rintro rfl; contradiction)) l q
  have sub : S.biUnion A.C ⊆ R := by
    intro z m
    obtain ⟨j,g,v⟩ := mem_biUnion.mp m
    exact inS _ g v
  -- On two unions of the same blocks, a common safe label has the same value.
  unfold proj
  rw [read bad size w' u,read bad size w u]
  refine ⟨(X.dual x).1 _ _ sub,?_⟩
  intro pos
  obtain ⟨z,mz⟩ := card_pos.mp (show 0 < ((safe A X univ).erase x).card by
    have c := count A X univ
    rw [card_univ,Fintype.card_fin] at c
    rw [card_erase_of_mem u]
    omega)
  obtain ⟨zx,v⟩ := mem_erase.mp mz
  let T := S.biUnion A.C ∪ (X.C x ∩ R)
  have ww : whole A T := by
    intro i
    by_cases p : i ∈ S
    · exact Or.inl fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨_,p,h⟩)
    exact Or.inr ((out i p).mono_right (union_subset sub inter_subset_right))
  have zt : X.W z T := (read bad size ww v).mp
    ⟨x,u,(X.dual x).1 _ _ subset_union_right ((mms_self_dual_local (X.dual x) R).mpr pos)⟩
  have st : X.C z ∩ T ⊆ S.biUnion A.C := by
    intro y h
    obtain ⟨g,d⟩ := mem_inter.mp h
    exact (mem_union.mp d).resolve_right fun r =>
      disjoint_left.mp (X.sep zx) g (mem_inter.mp r).1
  exact (read bad size w' u).mp
    ⟨z,v,(X.dual z).1 _ _ st ((mms_self_dual_local (X.dual z) T).mpr zt)⟩

lemma same_step {A B : Row α q} {X : Row α n} {Y : Row α m} (bad : ¬ served A X Y)
    (bad' : ¬ served B X Y) (many : q+2 ≤ n) (size : q < m)
    (i : Fin q) (eq : ∀ j, j ≠ i → A.W j = B.W j ∧ A.C j = B.C j)
    (apartAB : Disjoint (A.C i) (B.C i) ∨ A.C i = B.C i)
    (S T : Finset (Fin q)) (same : ∀ j, A.C j = B.C j → (j ∈ S ↔ j ∈ T)) :
    proj A X S ↔ proj B X T := by
  obtain ⟨x,a,b⟩ := common A B X many i (fun j p => (eq _ p).1)
  let R := S.biUnion A.C ∪ T.biUnion B.C
  have p (j) (u : j ∈ S) : A.C j ⊆ R :=
    fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨_,u,h⟩)
  have t (j) (u : j ∈ T) : B.C j ⊆ R :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨_,u,h⟩)
  have dist (j k) (d : j ≠ k) : Disjoint (A.C j) (B.C k) := by
    by_cases r : j=i
    · rw [←(eq k (by grind)).2]
      exact A.sep d
    rw [(eq _ r).2]
    exact B.sep d
  have f (j) (u : j ∉ S) : Disjoint (A.C j) R := by
    apply disjoint_left.mpr
    intro y e l
    rcases mem_union.mp l with h|h
    · obtain ⟨k,kT,c⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (A.sep (show j ≠ k by rintro rfl; contradiction)) e c
    obtain ⟨k,kT,c⟩ := mem_biUnion.mp h
    by_cases d : j=k
    · subst k
      have ne : A.C j ≠ B.C j := fun h => u ((same j h).mpr kT)
      have : j=i := Classical.byContradiction fun w => ne (eq j w).2
      subst j
      exact disjoint_left.mp (apartAB.resolve_right ne) e c
    exact disjoint_left.mp (dist _ _ d) e c
  have g (j) (u : j ∉ T) : Disjoint (B.C j) R := by
    apply disjoint_left.mpr
    intro y e l
    rcases mem_union.mp l with h|h
    · obtain ⟨k,kT,c⟩ := mem_biUnion.mp h
      by_cases d : k=j
      · subst k
        have ne : A.C j ≠ B.C j := fun h => u ((same j h).mp kT)
        have : j=i := Classical.byContradiction fun w => ne (eq j w).2
        subst j
        exact disjoint_left.mp (apartAB.resolve_right ne) c e
      exact disjoint_left.mp (dist _ _ d) c e
    obtain ⟨k,kT,c⟩ := mem_biUnion.mp h
    exact disjoint_left.mp (B.sep (show j ≠ k by rintro rfl; contradiction)) e c
  have u : whole A R := fun j => if h : j ∈ S then Or.inl (p _ h) else Or.inr (f _ h)
  have v : whole B R := fun j => if h : j ∈ T then Or.inl (t _ h) else Or.inr (g _ h)
  rw [view bad many size a S R p f,view bad' many size b T R t g,read bad size u a,read bad' size v b]
end
end MmsPivot

namespace MmsPivot
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] [Fintype α] {q n m : ℕ}
lemma path (A : ℕ → Row α q) (X : Row α n) (Y : Row α m) (N : ℕ)
    (many : q+2 ≤ n) (size : q < m)
    (steps : ∀ t < N, ∃ i, (∀ j, j ≠ i →
        (A t).W j = (A (t+1)).W j ∧ (A t).C j = (A (t+1)).C j) ∧
      Disjoint ((A t).C i) ((A (t+1)).C i))
    (moved : ∀ i, ∃ t < N, (A t).C i ≠ (A (t+1)).C i) :
    ∃ t ≤ N, served (A t) X Y := by
  by_contra! fail
  let S (t : ℕ) : Finset (Fin q) := univ.filter fun i =>
    ∃ a < t, (A a).C i ≠ (A (a+1)).C i
  have move (t) (h : t < N) : proj (A t) X (S t) ↔ proj (A (t+1)) X (S (t+1)) := by
    obtain ⟨i,b,u⟩ := steps t h
    apply same_step (fail t h.le) (fail (t+1) h) many size i b (.inl u)
    intro j e
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨a,c,f⟩
      exact ⟨a,by omega,f⟩
    rintro ⟨a,c,f⟩
    exact ⟨a,lt_of_le_of_ne (Nat.le_of_lt_succ c) (fun l => f (l ▸ e)),f⟩
  have start : ¬ proj (A 0) X (S 0) := by
    rintro ⟨x,_,g⟩
    have e : S 0 = ∅ := by simp [S]
    simp only [e,biUnion_empty] at g
    exact apart X x g g (by simp)
  have none (t) (u : t ≤ N) : ¬ proj (A t) X (S t) := by
    induction t with
    | zero => exact start
    | succ t ih => exact fun g => ih (by omega) ((move _ u).mpr g)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (safe (A N) X univ).card by
    have c := count (A N) X univ
    rw [card_univ,Fintype.card_fin] at c
    omega)
  exact none N le_rfl ((view (fail N le_rfl) many size hx (S N) univ
    (fun _ _ => subset_univ _) (fun j l =>
      (l (mem_filter.mpr ⟨mem_univ _,moved j⟩)).elim)).mpr ⟨x,hx,full X x⟩)
end
end MmsPivot

theorem mms_moving_prescriptions {α : Type} [DecidableEq α] [Fintype α]
    (q n m N : ℕ) (hq : 0 < q) (x : q+2 ≤ n) (y : q < m)
    (D : ℕ → Fin q → Finset α) (C : Fin n → Finset α) (E : Fin m → Finset α)
    (R : ℕ → Fin q → Finset α → Prop) (U : Fin n → Finset α → Prop) (V : Fin m → Finset α → Prop) :
    (∀ t, Pairwise fun i j => Disjoint (D t i) (D t j)) →
    (Pairwise fun i j => Disjoint (C i) (C j)) →
    (Pairwise fun i j => Disjoint (E i) (E j)) →
    (∀ t i, mms_self_dual (D t i) (R t i)) →
    (∀ i, mms_self_dual (C i) (U i)) →
    (∀ i, mms_self_dual (E i) (V i)) →
    (∀ t < N, ∃ i, (∀ j, j ≠ i → R t j = R (t+1) j ∧ D t j = D (t+1) j) ∧
      Disjoint (D t i) (D (t+1) i)) →
    (∀ i, ∃ t < N, D t i ≠ D (t+1) i) →
    ∃ t ≤ N, ∃ (a : Fin n) (b : Fin m) (S T : Finset α) (B : Fin q → Finset α),
      U a S ∧ V b T ∧ Disjoint S T ∧ (∀ i, R t i (B i) ∧ Disjoint (B i) (S ∪ T)) ∧
      Pairwise fun i j => Disjoint (B i) (B j) := by
  intro a c e f g h
  exact MmsPivot.path (fun t => ⟨D t,R t,a t,f t⟩) ⟨C,U,c,g⟩ ⟨E,V,e,h⟩ N x y
