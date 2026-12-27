import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsDegenerate
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorRepeatedRoots
import AFTD.Kb.GameTheoryEconomics.SlowColorExpandedBlockScores

/-!
# slow_color_degenerate_ratio_every_k

Topic: combinatorial_games   Node: 625176a118f5

Provenance: original. Related work: Extension of OP-4562, Hexagon 2612.07336v1, Question 7.1, second part. The known 36-vertex refutation covers degeneracy two. Corollary 1.3 of arXiv:1801.06754 gives upper bounds.

For each natural number k at least two, there is a finite simple k-degenerate graph G on exactly 3(k+1)(k+2) vertices whose optimal slow-color cost is at least one more than (k+2) times the number of vertices divided by two.
-/

set_option maxHeartbeats 1000000

namespace SCExpand

open Finset

abbrev V (p : ℕ) := Fin (p+2) × (Σ i : Ty, Fin (w p i))

def root (p : ℕ) (i : Fin (p+2)) : V p := (i, ⟨7, ⟨0, Nat.zero_lt_succ 0⟩⟩)

def cell (p : ℕ) (i : Fin (p+2)) (j : Ty) : Finset (V p) :=
  univ.image fun t : Fin (w p j) => ((i, ⟨j,t⟩) : V p)

lemma mem_cell (p : ℕ) (i : Fin (p+2)) (j : Ty) (x : V p) :
    x ∈ cell p i j ↔ x.1 = i ∧ x.2.1 = j := by
  constructor
  · intro h
    obtain ⟨t,_,rfl⟩ := mem_image.mp h
    exact ⟨rfl,rfl⟩
  · rcases x with ⟨a,b,t⟩
    rintro ⟨ha,hb⟩
    change a = i at ha
    change b = j at hb
    subst a
    subst b
    exact mem_image.mpr ⟨t,mem_univ _,rfl⟩

lemma card_cell (p : ℕ) (i : Fin (p+2)) (j : Ty) :
    (cell p i j).card = w p j := by
  unfold cell
  rw [card_image_of_injective,card_univ,Fintype.card_fin]
  intro a b h
  exact (Sigma.mk.inj_iff.mp (congrArg Prod.snd h)).2.eq

lemma cell_root (p : ℕ) (i : Fin (p+2)) :
    cell p i 7 = {root p i} := by
  have hx : root p i ∈ cell p i 7 := (mem_cell _ _ _ _).mpr ⟨rfl,rfl⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx)
    (by rw [card_cell,card_singleton]; exact le_rfl)).symm

private def extra : Ty → ℕ := ![0,0,0,0,0,0,0,0,1,1,1]

private lemma weight_split (p : ℕ) (j : Ty) :
    w p j = w 0 j + p * extra j := by
  fin_cases j <;> simp [w,extra,Nat.add_comm]

lemma card_V (p : ℕ) : Fintype.card (V p) = (p+2)*(3*p+9) := by
  have a : ∑ j : Ty, w 0 j = 9 := by decide +kernel
  have b : ∑ j : Ty, extra j = 3 := by decide +kernel
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
  simp only [Fintype.card_fin,weight_split p,sum_add_distrib,← mul_sum,a,b]
  ring

set_option maxHeartbeats 1000000 in
private lemma reflect_edge : ∀ i j : Ty, edge i j → edge j i := by
  unfold edge
  decide +kernel

def graph (p : ℕ) : SimpleGraph (V p) where
  Adj x y := (x.1 = y.1 ∧ x ≠ y ∧ (x.2.1 = y.2.1 ∨ edge x.2.1 y.2.1)) ∨
    (x.1 ≠ y.1 ∧ x.2.1 = 7 ∧ y.2.1 = 7)
  symm := ⟨fun _ _ h => h.elim
    (fun z => Or.inl ⟨z.1.symm,Ne.symm z.2.1,
      z.2.2.imp Eq.symm (reflect_edge _ _)⟩)
    (fun z => Or.inr ⟨Ne.symm z.1,z.2.2,z.2.1⟩)⟩
  loopless := ⟨fun _ h => h.elim (fun z => z.2.1 rfl) (fun z => z.1 rfl)⟩

lemma root_adj (p : ℕ) (i j : Fin (p+2)) (h : i ≠ j) :
    (graph p).Adj (root p i) (root p j) := Or.inr ⟨h,rfl,rfl⟩

-- Remove cells in the order Q, R, b, a, X, P, Y, S, T, Z, root.
private def pos : Ty → ℕ := ![3,2,5,0,1,7,8,10,4,6,9]

private def later (j : Ty) : Finset Ty :=
  univ.filter fun k => j = k ∨ edge j k ∧ pos j ≤ pos k

-- Including the current cell, the constant part is at most two and
-- at most one cell contributes a linear term.
set_option maxHeartbeats 2000000 in
private lemma later_count : ∀ j : Ty,
    (∑ k ∈ later j, w 0 k) ≤ 2 ∧ (∑ k ∈ later j, extra k) ≤ 1 := by
  decide +kernel

private lemma later_size (p : ℕ) (j : Ty) :
    (∑ k ∈ later j, w p k) ≤ p + 2 := by
  simp_rw [weight_split p]
  rw [sum_add_distrib,← mul_sum]
  have b := later_count j
  exact (Nat.add_le_add b.1 (Nat.mul_le_mul_left p b.2)).trans
    (by simp [Nat.add_comm])

lemma deg (p : ℕ) : simple_graph_is_degenerate (graph p) (p+1) := by
  intro S hs
  obtain ⟨x,hx,first⟩ :=
    Set.exists_min_image S (fun y => pos y.2.1) (Set.toFinite S) hs
  refine ⟨x,hx,?_⟩
  have cover : ∃ R : Finset (V p), x ∈ R ∧ R.card ≤ p+2 ∧
      ∀ y ∈ S, (graph p).Adj x y → y ∈ R := by
    by_cases e : x.2.1 = 7
    · have last : ∀ k : Ty, pos 7 ≤ pos k → k = 7 := by decide
      have allRoots (y : V p) (hy : y ∈ S) : y ∈ univ.image (root p) := by
        have le : pos 7 ≤ pos y.2.1 := by rw [← e]; exact first y hy
        have mem := (mem_cell p y.1 7 y).mpr ⟨rfl,last _ le⟩
        rw [cell_root,mem_singleton] at mem
        exact mem_image.mpr ⟨y.1,mem_univ _,mem.symm⟩
      exact ⟨univ.image (root p),allRoots _ hx,
        card_image_le.trans (by simp),fun y hy _ => allRoots y hy⟩
    · let R := (later x.2.1).biUnion (cell p x.1)
      refine ⟨R,mem_biUnion.mpr ⟨x.2.1,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩,
        (mem_cell _ _ _ _).mpr ⟨rfl,rfl⟩⟩,?_,?_⟩
      · calc
          R.card ≤ ∑ k ∈ later x.2.1, (cell p x.1 k).card := card_biUnion_le
          _ ≤ p + 2 := by simp only [card_cell]; exact later_size p _
      · intro y hy h
        rcases h with ⟨eq,_,adj⟩ | ⟨_,r,_⟩
        · exact mem_biUnion.mpr ⟨y.2.1,mem_filter.mpr ⟨mem_univ _,
            adj.imp_right (fun f => ⟨f,first y hy⟩)⟩,
            (mem_cell _ _ _ _).mpr ⟨eq.symm,rfl⟩⟩
        · exact (e r).elim
  obtain ⟨R,mem,b,sub⟩ := cover
  have inc : S ∩ (graph p).neighborSet x ⊆ (↑(R.erase x) : Set (V p)) := by
    rintro y ⟨hy,adj⟩
    have a : (graph p).Adj x y := adj
    exact mem_erase.mpr ⟨a.ne.symm,sub y hy a⟩
  have small : (R.erase x).card ≤ p + 1 := by
    rw [card_erase_of_mem mem]
    omega
  exact (Set.encard_le_encard inc).trans (by rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast small)

end SCExpand

namespace SCExpand
open Finset

def block (p : ℕ) (i : Fin (p+2)) := univ.biUnion (cell p i)

lemma block_mem (p : ℕ) (i : Fin (p+2)) (x : V p) :
    x ∈ block p i ↔ x.1 = i := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact ((mem_cell _ _ _ _).mp hj).1
  · intro h
    exact mem_biUnion.mpr ⟨x.2.1,mem_univ _, (mem_cell _ _ _ _).mpr ⟨h,rfl⟩⟩

lemma inside (p : ℕ) (i : Fin (p+2)) (C : Ty → Finset (V p))
    (sub : ∀ j, C j ⊆ cell p i j) : legal (graph p) C := by
  have f : ∀ j x, x ∈ C j → x.1 = i ∧ x.2.1 = j :=
    fun j x hx => (mem_cell _ _ _ _).mp (sub j hx)
  constructor
  · intro j l ne
    exact disjoint_left.mpr fun x hx hy => ne ((f j x hx).2.symm.trans (f l x hy).2)
  · intro j l e x hx y hy ne
    exact Or.inl ⟨(f j x hx).1.trans (f l y hy).1.symm,ne,by rw [(f j x hx).2,(f l y hy).2]; exact e⟩

def budget (p : ℕ) := (3 * total p + 14*p + 24)/2

lemma twice (p : ℕ) : 2 * budget p = 3 * total p + 14*p + 24 := by
  have e : 2 ∣ total p := by
    unfold total
    rcases Nat.even_or_odd p with ⟨a,ha⟩|⟨a,ha⟩
    · exact dvd_mul_of_dvd_left ⟨a,by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨a+1,by omega⟩ _
  obtain ⟨a,h⟩ := e
  unfold budget
  omega

lemma half {U : Type} [Fintype U] [DecidableEq U] {v : Ty → ℕ} {t : ℕ}
    (h : Win v (2*t)) (G : SimpleGraph U) (C : Ty → Finset U)
    (S : Finset U) (l : legal G C) (c : ∀ i, C i ⊆ S) (en : ∀ i, v i ≤ (C i).card) :
    t ≤ sumColorCost.aux G S.card S le_rfl :=
  Nat.le_of_mul_le_mul_left (h G C S l c en) (by decide)

lemma fullPrice (n : ℕ) : Win (w (n+1)) (2 * (budget (n+1)+2)) := by
  rw [Nat.mul_add,twice]
  exact (slow_color_expanded_block_scores n).2

lemma shortPrice (n : ℕ) : Win ![1,1,1,1,1,1,1,0,n+1,n+1,n+1+1] (2 * budget (n+1)) := by
  rw [twice]
  exact (slow_color_expanded_block_scores n).1


lemma deletedWeights (p : ℕ) :
    (![1,1,1,1,1,1,1,0,p,p,p+1] : Ty → ℕ) = fun j => if j = 7 then 0 else w p j := by
  funext j
  fin_cases j <;> rfl

lemma capacityLower (p : ℕ) (j : Ty) (c : ℕ)
    (h : j ≠ 7 → c = w p j) :
    (![1,1,1,1,1,1,1,0,p,p,p+1] : Ty → ℕ) j ≤ c := by
  rw [deletedWeights]
  change (if j = 7 then 0 else w p j) ≤ c
  by_cases e : j = 7
  · rw [if_pos e]
    exact Nat.zero_le c
  · rw [if_neg e]
    exact (h e).ge

lemma noRootCapacity (p : ℕ) (i : Fin (p+2)) (j : Ty) :
    (![1,1,1,1,1,1,1,0,p,p,p+1] : Ty → ℕ) j ≤ ((cell p i j).erase (root p i)).card := by
  refine capacityLower p j _ (fun e => ?_)
  have h : root p i ∉ cell p i j := fun hj => e ((mem_cell p i j (root p i)).mp hj).2.symm
  exact (congrArg Finset.card (erase_eq_of_notMem h)).trans (card_cell p i j)

lemma noRootSub (p : ℕ) (i : Fin (p+2)) (j : Ty) :
    (cell p i j).erase (root p i) ⊆ (block p i).erase (root p i) := by
  intro x hx
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  exact mem_erase.mpr ⟨ne,(block_mem p i x).mpr ((mem_cell p i j x).mp hx).1⟩

lemma scoreWithout (n : ℕ) (i : Fin (n+1+2)) :
    let p := n+1
    let S := (block p i).erase (root p i)
    budget p ≤ sumColorCost.aux (graph p) S.card S le_rfl := by
  let p := n+1
  let C := fun j => (cell p i j).erase (root p i)
  exact half (shortPrice n) (graph p) C ((block p i).erase (root p i))
    (inside p i C (fun _ => erase_subset _ _)) (noRootSub p i) (noRootCapacity p i)

lemma scoreWith (n : ℕ) (i : Fin (n+1+2)) :
    let p := n+1
    budget p + 2 ≤ sumColorCost.aux (graph p) (block p i).card (block p i) le_rfl := by
  let p := n+1
  have c : ∀ j, cell p i j ⊆ block p i := fun j x hx =>
    (block_mem p i x).mpr ((mem_cell p i j x).mp hx).1
  exact half (fullPrice n) (graph p) (cell p i) (block p i)
    (inside p i _ (fun _ => Subset.refl _)) c (fun j => (card_cell p i j).ge)

lemma leftBound (q a b : ℕ)
    (h : Fintype.card (Fin q) * a + (Fintype.card (Fin q) * (Fintype.card (Fin q) + 1) / 2 + 1) ≤ b) :
    q*a + (q*(q+1)/2+1) ≤ b := by
  simpa only [Fintype.card_fin] using h

lemma blocks (n : ℕ) :
    let p := n+1
    (p+2)*budget p + ((p+2)*(p+2+1)/2+1) ≤ sumColorCost (graph p) := by
  intro p
  have dis (i j : Fin (p+2)) (ne : i ≠ j) : Disjoint (block p i) (block p j) :=
    disjoint_left.mpr fun x hx hy =>
      ne (((block_mem p i x).mp hx).symm.trans ((block_mem p j x).mp hy))
  have mem (i : Fin (p+2)) : root p i ∈ block p i := (block_mem p i (root p i)).mpr rfl
  exact leftBound (p+2) (budget p) (sumColorCost (graph p))
    (slow_color_repeated_roots (graph p) (block p) (root p) (budget p)
      dis mem (root_adj p) (scoreWithout n) (scoreWith n) (by simp))

end SCExpand

theorem slow_color_degenerate_ratio_every_k (k : ℕ) (hk : 2 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V),
      Fintype.card V = 3 * (k+1) * (k+2) ∧ simple_graph_is_degenerate G k ∧
      (k+2) * Fintype.card V + 2 ≤ 2 * sumColorCost G := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hk
  let p := n+1
  refine ⟨SCExpand.V p, inferInstance, inferInstance, SCExpand.graph p, ?_, SCExpand.deg p, ?_⟩
  · rw [SCExpand.card_V]
    unfold p
    ring
  rw [SCExpand.card_V]
  have le := SCExpand.blocks n
  change (p+2)*SCExpand.budget p + ((p+2)*(p+2+1)/2+1) ≤ sumColorCost (SCExpand.graph p) at le
  have eq : 2 * ((p+2)*(p+2+1)/2) = (p+2)*(p+2+1) := by
    have d := SCExpand.twice (p+2)
    unfold SCExpand.budget SCExpand.total at d
    omega
  have alg : (n+2+2)*((p+2)*(3*p+9))+2 =
      (p+2)*(3 * SCExpand.total p + 14*p + 24) + (p+2)*(p+2+1) + 2 := by
    unfold SCExpand.total p
    ring
  rw [alg,← SCExpand.twice,← eq]
  apply le_trans _ (Nat.mul_le_mul_left 2 le)
  apply le_of_eq
  ring
