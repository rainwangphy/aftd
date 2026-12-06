import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalShortRowExtensionBound
import AFTD.Kb.Tcs.SingleLeafOneRepresentativeWeight
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.G

/-!
# uniform_transversal_overfull_leaf_pair_bound

Topic: combinatorics   Node: 1cba94ac34b4

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The full weight of adjoining a leaf exceeds the exact one-representative average by at most the number of pairs of visible leaf colors divided by s². In particular the average is exact if the leaf meets the entire core in at most one color.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem leaf_fibers (F : Finset (Finset V)) (B T : Finset V) (ht : T ∈ minima (insert B F)) :
    (∃ c∈B,T∩B={c}) ∨ ∃ P∈(TransversalLeaf.visible F B).powersetCard 2,P⊆T := by
  classical
  have hh := (mem_filter.mp ht).2.1 B (mem_insert_self ..)
  obtain ⟨x,xt,xb⟩ := not_disjoint_iff.mp hh
  let K := TransversalLeaf.visible F B
  by_cases e : (T∩B).card = 1
  · obtain ⟨c,eq⟩ := card_eq_one.mp e
    have ctb : c∈T∩B := eq ▸ mem_singleton_self c
    exact Or.inl ⟨c,(mem_inter.mp ctb).2,eq⟩
  · have m := card_pos.mpr (show (T∩B).Nonempty from ⟨x,mem_inter.mpr ⟨xt,xb⟩⟩)
    obtain ⟨P,tp,pc⟩ := exists_subset_card_eq (s:=T∩B) (show 2≤(T∩B).card by omega)
    refine Or.inr ⟨P,mem_powersetCard.mpr ⟨?_,pc⟩,tp.trans inter_subset_left⟩
    intro y hy
    obtain ⟨yt,yb⟩ := mem_inter.mp (tp hy)
    obtain ⟨R,r,yy⟩ := private_witness ht yt
    have rf : R∈F := (mem_insert.mp r).resolve_left (by rintro rfl; exact e (by simp [yy]))
    exact mem_inter.mpr ⟨yb,mem_biUnion.mpr ⟨R,rf,(mem_inter.mp (yy ▸ mem_singleton_self y)).2⟩⟩

theorem leaf_upper (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V) (hb : B.card=s)
    (hF : ∀ E∈F,E.card≤ s) :
    uniform_minimal_transversal_weight s (insert B F) ≤
      (∑ c∈B,TransversalLeaf.value s F B {c})/s +
        ((TransversalLeaf.visible F B).powersetCard 2).card*(1/(s:ℝ))^2 := by
  classical
  let H := minima (insert B F)
  let K := (TransversalLeaf.visible F B).powersetCard 2
  let w (T : Finset V) := (1/(s:ℝ))^T.card
  let f (c : V) (T : Finset V) := if T∩B={c} then w T else 0
  let g (P T : Finset V) := if P⊆T then w T else 0
  have f0 (c T) : 0≤f c T := by dsimp [f,w]; split <;> positivity
  have g0 (P T) : 0≤g P T := by dsimp [g,w]; split <;> positivity
  have all (T) (ht : T∈H) : w T ≤ (∑ c∈B,f c T) + ∑ P∈K,g P T := by
    rcases leaf_fibers F B T ht with ⟨c,cb,eq⟩|⟨P,p,pt⟩
    · have one := single_le_sum (fun y (_ : y∈B) => f0 y T) cb
      rw [show f c T=w T from if_pos eq] at one
      linarith [sum_nonneg (fun y (_ : y∈K) => g0 y T)]
    · have one := single_le_sum (fun y (_ : y∈K) => g0 y T) p
      rw [show g P T=w T from if_pos pt] at one
      linarith [sum_nonneg (fun y (_ : y∈B) => f0 y T)]
  have single (c : V) (cb : c∈B) : ∑ T∈H,f c T ≤ TransversalLeaf.value s F B {c}/s := by
    have eq : TransversalLeaf.residual (insert B F) B {c} = TransversalLeaf.residual F B {c} := by
      simp [TransversalLeaf.residual,filter_insert,cb]
    have z := fiber_bound s (insert B F) B {c}
    simp only [TransversalLeaf.value,eq,card_singleton,pow_one] at z
    dsimp only [f,w,H]; rw [←sum_filter]
    simpa [TransversalLeaf.value,div_eq_mul_inv,mul_comm] using z
  have pair (P : Finset V) (p : P∈K) : ∑ T∈H,g P T ≤ (1/(s:ℝ))^2 := by
    have z := extension_bound s hs (insert B F) (by intro E he; rcases mem_insert.mp he with rfl|h; exact hb.le; exact hF _ h) P
    dsimp only [g,w,H]; rw [←sum_filter,(mem_powersetCard.mp p).2] at * <;> assumption
  rw [weight_eq]
  change (∑ T∈H,w T)≤_
  calc _ ≤ ∑ T∈H,((∑ c∈B,f c T)+∑ P∈K,g P T) := sum_le_sum all
       _ = (∑ c∈B,∑ T∈H,f c T) + ∑ P∈K,∑ T∈H,g P T := by rw [sum_add_distrib]; congr 1 <;> exact sum_comm
       _ ≤ (∑ c∈B,TransversalLeaf.value s F B {c}/s) + ∑ _∈K,(1/(s:ℝ))^2 := add_le_add (sum_le_sum single) (sum_le_sum pair)
       _ = _ := by rw [←sum_div]; simp [K]

theorem singleton_exact (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V) (hb : B.card=s)
    (hF : ∀ E∈F,E.card≤ s) (h : (TransversalLeaf.visible F B).card≤1) :
    uniform_minimal_transversal_weight s (insert B F) = (∑ c∈B,TransversalLeaf.value s F B {c})/s := by
  have u := leaf_upper s hs F B hb hF
  have no : (TransversalLeaf.visible F B).powersetCard 2 = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr; intro P hp
    have a := card_le_card (mem_powersetCard.mp hp).1; rw [(mem_powersetCard.mp hp).2] at a; omega
  rw [no,card_empty,Nat.cast_zero,zero_mul,add_zero] at u
  exact le_antisymm u (single_leaf_one_representative_weight s hs F B hb)
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_overfull_leaf_pair_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V) (hb : B.card=s)
    (hF : ∀ E∈F,E.card≤ s) :
    uniform_minimal_transversal_weight s (insert B F) ≤
      (∑ c∈B,TransversalLeaf.value s F B {c})/s +
        ((TransversalLeaf.visible F B).powersetCard 2).card*(1/(s:ℝ))^2 := by
  exact TransversalBernoulli.leaf_upper s hs F B hb hF
