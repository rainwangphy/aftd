import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalFixedDeficitRationalInterval
import AFTD.Kb.Tcs.UniformTransversalColorSubsamplingIdentity
import AFTD.Kb.Tcs.FinsetTransversalNumber
import AFTD.Kb.Tcs.UniformTransversalUniformCloneInvariance
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.TransversalPoissonCoreSubsamplingDomination
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.Tau
import AFTD.Kb.Tcs.Weight

/-!
# uniform_transversal_all_large_uniformities

Topic: combinatorics   Node: 7648a83d7b29

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

At every sufficiently large prescribed common row size m, finite families at deficit at most k approximate the entire fixed-deficit problem to additive error 8/n. The threshold and row-count bound are explicit polynomials.
-/

open Finset
namespace TransversalSampling
open scoped Classical
open TransversalBernoulli TransversalClone
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem empty_marks (s : ℕ) (F : Finset (Finset V)) :
    poisson_leaf_core_objective s F ∅=uniform_minimal_transversal_weight s F := by
  rw [poisson_all]; simp [avg,TransversalLeaf.value,TransversalLeaf.residual]
theorem raise_width (r m : ℕ) (hr : 0 < r) (hm : r ≤ m) (F : Finset (Finset V)) (sz : ∀ E∈F,E.card=r) :
    ∃ (N : ℕ) (G : Finset (Finset (Fin N))),(∀ E∈G,E.card=m) ∧ G.card ≤ F.card ∧
      finset_transversal_number F ≤ finset_transversal_number G ∧
      uniform_minimal_transversal_weight m G ≤ uniform_minimal_transversal_weight r F + (F.card*r:ℕ)/(m:ℝ) := by
  classical
  let q := m/r
  have q0 : 0 < q := Nat.div_pos hm hr
  have qm : q*r ≤ m := Nat.div_mul_le_self .. 
  let C := F.image (row q)
  have ce : C.card=F.card := card_image_of_injective _ (inj q q0)
  have cz : ∀ E∈C,E.card=q*r := by
    intro E e; obtain ⟨R,z,rfl⟩ := mem_image.mp e; simp [row,sz _ z,Nat.mul_comm]
  have cn : ∀ E∈C,E.Nonempty := fun E e => card_pos.mp ((cz E e).symm ▸ Nat.mul_pos q0 hr)
  obtain ⟨N,G,P,gz,cg,p0,_,le_,w⟩ := fill m (hr.trans_le hm) C ∅ univ cn (fun E e => by simp [cz E e,qm])
  have emp : P=∅ := card_eq_zero.mp (by simpa using p0)
  have cut_c : cut C univ=C := by simp [cut]
  simp [emp] at le_
  simp only [emp,cut_c,empty_marks,inter_univ] at w
  have c_tau := tau q q0 F (fun E e => card_pos.mp ((sz E e).symm ▸ hr))
  have mono_ : uniform_minimal_transversal_weight m C ≤ uniform_minimal_transversal_weight (q*r) C := by
    rw [weight_eq,weight_eq]
    apply sum_le_sum; intro T _
    exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast qm)) _
  have gap : ∑ E∈C,(m-E.card) ≤ F.card*r := by
    have small : m-q*r ≤ r := by
      have rem := Nat.mod_lt m hr
      have e := Nat.mod_add_div m r
      change m-(m/r)*r ≤ r; rw [Nat.mul_comm]
      omega
    calc _ ≤ ∑ _∈C,r := sum_le_sum (fun E z => by rw [cz E z]; exact small)
         _ = _ := by simp [ce]
  refine ⟨N,G,gz,cg.trans_eq ce,c_tau ▸ le_,?_⟩
  rw [show uniform_minimal_transversal_weight (q*r) C=uniform_minimal_transversal_weight r F from weight q r q0 F] at mono_
  exact w.trans (add_le_add mono_ (div_le_div_of_nonneg_right (by exact_mod_cast gap) (by positivity)))
theorem all_large_widths (k n s m : ℕ) (hn : 3 ≤ n) (hs : 0 < s)
    (hm : max (width_limit k n) (n*ground_limit k n) ≤ m) (A : Finset (Finset V))
    (sz : ∀ E∈A,E.card=s) (df : A.card-finset_transversal_number A ≤ k) :
    ∃ G : Finset (Finset (Fin (row_limit k n*m))),(∀ E∈G,E.card=m) ∧
      G.card ≤ row_limit k n ∧ G.card-finset_transversal_number G ≤ k ∧
      uniform_minimal_transversal_weight m G ≤ uniform_minimal_transversal_weight s A+8/(n:ℝ) := by
  obtain ⟨r,F,r0,rc,szF,sc,de,er⟩ := finite_approx k n s hn hs A sz df
  have rm := rc.trans ((le_max_left ..).trans hm)
  have m0 := r0.trans_le rm
  have n0 : 0<n := by omega
  obtain ⟨N,H,hz,hc,ht,hp⟩ := raise_width r m r0 rm F szF
  obtain ⟨G,gz,gc,gt,gp⟩ := compact_ground m (row_limit k n*m) m0 H hz (Nat.mul_le_mul_right m (hc.trans sc))
  have gn : (F.card*r)*n ≤ m := by
    rw [Nat.mul_comm (F.card*r) n]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul sc rc)).trans ((le_max_right ..).trans hm)
  have cost : (F.card*r:ℕ)/(m:ℝ) ≤ 1/(n:ℝ) := by
    apply (div_le_div_iff₀ (by exact_mod_cast m0) (by exact_mod_cast n0)).mpr
    rw [one_mul]; exact_mod_cast gn
  refine ⟨G,gz,gc.le.trans (hc.trans sc),by rw [gc,gt]; omega,?_⟩
  rw [gp]; simp only [div_eq_mul_inv] at hp er cost ⊢
  linarith only [hp,er,cost]
end TransversalSampling

open TransversalBernoulli TransversalSampling Finset in
open scoped Classical in
theorem uniform_transversal_all_large_uniformities {V : Type*} [Fintype V] [DecidableEq V] (k n s m : ℕ) (hn : 3 ≤ n) (hs : 0 < s)
    (hm : max (width_limit k n) (n*ground_limit k n) ≤ m) (A : Finset (Finset V))
    (sz : ∀ E∈A,E.card=s) (df : A.card-finset_transversal_number A ≤ k) :
    ∃ G : Finset (Finset (Fin (row_limit k n*m))),(∀ E∈G,E.card=m) ∧
      G.card ≤ row_limit k n ∧ G.card-finset_transversal_number G ≤ k ∧
      uniform_minimal_transversal_weight m G ≤ uniform_minimal_transversal_weight s A+8/(n:ℝ) := by
  exact TransversalSampling.all_large_widths k n s m hn hs hm A sz df
