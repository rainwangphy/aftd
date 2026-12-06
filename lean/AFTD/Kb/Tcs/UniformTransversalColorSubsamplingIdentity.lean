import AFTD.Prelude
import AFTD.Kb.Tcs.UniformTransversalIndependentMarkingDomination
import AFTD.Kb.Tcs.FiniteBernoulliRowCoverageProductBound
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.C

/-!
# uniform_transversal_color_subsampling_identity

Topic: combinatorics   Node: 1c92b797e928

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

Independent subsampling of a palette at rate p multiplies the activity of a minimal transversal contained in that palette by p per selected color.
-/

open Finset
namespace TransversalBernoulli
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
def cut (F : Finset (Finset V)) (K : Finset V) := F.image (fun E => E∩K)
theorem cut_hits (F : Finset (Finset V)) (K T : Finset V) : hits (cut F K) T ↔ hits F (T∩K) := by
  constructor
  · intro h E e; obtain ⟨x,xt,xek⟩ := not_disjoint_iff.mp (h _ (mem_image_of_mem _ e))
    exact not_disjoint_iff.mpr ⟨x,mem_inter.mpr ⟨xt,(mem_inter.mp xek).2⟩,(mem_inter.mp xek).1⟩
  · intro h R r; obtain ⟨E,e,rfl⟩ := mem_image.mp r
    obtain ⟨x,xtk,xe⟩ := not_disjoint_iff.mp (h E e)
    exact not_disjoint_iff.mpr ⟨x,(mem_inter.mp xtk).1,mem_inter.mpr ⟨xe,(mem_inter.mp xtk).2⟩⟩
theorem cut_minima (F : Finset (Finset V)) (K : Finset V) :
    minima (cut F K)=(minima F).filter (fun T => T⊆K) := by
  classical
  ext T; simp only [minima,mem_filter,mem_univ,true_and,cut_hits]
  constructor
  · rintro ⟨hh,sm⟩
    have sub : T⊆K := by
      by_contra h
      have neq : T∩K≠T := by rintro e; exact h (e ▸ (inter_subset_right : T∩K⊆K))
      exact sm _ (Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,neq⟩) (by simpa using hh)
    rw [inter_eq_left.mpr sub] at hh
    exact ⟨⟨hh,fun U ut hu => sm U ut (by rwa [inter_eq_left.mpr (ut.le.trans sub)])⟩,sub⟩
  · rintro ⟨⟨hh,sm⟩,sub⟩
    rw [inter_eq_left.mpr sub]
    exact ⟨hh,fun U ut hu => sm U ut (by rwa [inter_eq_left.mpr (ut.le.trans sub)] at hu)⟩
theorem subset_sample (r : ℕ) (p : ℝ) (F : Finset (Finset V)) (D : Finset V)
    (support : ∀ E∈F,E⊆D) :
    avg p D (fun Q => uniform_minimal_transversal_weight r (cut F Q)) =
      ∑ T∈minima F,(p*(1/(r:ℝ)))^T.card := by
  classical
  have term (Q : Finset V) : uniform_minimal_transversal_weight r (cut F Q) =
      ∑ T∈minima F,(if T⊆Q then (1:ℝ) else 0)*(1/(r:ℝ))^T.card := by
    rw [weight_eq,cut_minima,sum_filter]; apply sum_congr rfl; intro T _; split <;> simp_all
  simp_rw [term]; rw [add_sum]; apply sum_congr rfl; intro T t
  have td : T⊆D := by
    have e : cut F D=F := by
      change F.image _ = F
      calc _ = F.image id := image_congr (fun E he => inter_eq_left.mpr (support E he))
           _ = _ := image_id
    have tm : T∈minima (cut F D) := by rw [e]; exact t
    rw [cut_minima] at tm; exact (mem_filter.mp tm).2
  rw [scalar,containment p D T td,mul_pow]
theorem cut_value_mono (s : ℕ) (F : Finset (Finset V)) (K : Finset V) :
    uniform_minimal_transversal_weight s (cut F K) ≤ uniform_minimal_transversal_weight s F := by
  rw [weight_eq,weight_eq,cut_minima]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)
theorem compound (p q : ℝ) (D : Finset V) (g : Finset V → ℝ) :
    avg p D (fun K => avg q K g) = avg (p*q) D g := by
  classical
  induction D using Finset.induction_on generalizing g with
  | empty => simp [avg]
  | @insert x D hx ih =>
    rw [add_bit p D x hx,add_bit (p*q) D x hx,ih]
    have sub : avg p D (fun Q => avg q (insert x Q) g) =
        (1-q)*avg (p*q) D g + q*avg (p*q) D (fun T => g (insert x T)) := by
      rw [←ih,←ih]
      calc _ = avg p D (fun Q => (1-q)*avg q Q g + q*avg q Q (fun T => g (insert x T))) := by
                 apply congr_on; intro Q qd; exact add_bit q Q x (fun h => hx (qd h)) g
           _ = _ := by
                 dsimp only [avg]; simp_rw [mul_add]; rw [sum_add_distrib,mul_sum,mul_sum]; congr 1 <;> apply sum_congr rfl <;> intro T ht <;> ring
    rw [sub]; ring
theorem parameter_mono (p q : ℝ) (p0 : 0≤p) (pq : p≤q) (q1 : q≤1) (D : Finset V) (g : Finset V → ℝ)
    (gm : Monotone g) : avg p D g ≤ avg q D g := by
  classical
  induction D using Finset.induction_on generalizing g with
  | empty => simp [avg]
  | @insert x D hx ih =>
    rw [add_bit p D x hx,add_bit q D x hx]
    have a := ih g gm
    have b := ih (fun T => g (insert x T)) (fun _ _ h => gm (insert_subset_insert x h))
    have c := mono q (p0.trans pq) q1 D (f:=g) (g:=fun T => g (insert x T)) (fun T _ => gm (subset_insert x T))
    nlinarith only [mul_le_mul_of_nonneg_left a (show 0≤1-p by linarith),mul_le_mul_of_nonneg_left b p0,
      mul_nonneg (sub_nonneg.mpr pq) (sub_nonneg.mpr c)]
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem uniform_transversal_color_subsampling_identity {V : Type*} [Fintype V] [DecidableEq V] (r : ℕ) (p : ℝ) (F : Finset (Finset V)) (D : Finset V)
    (support : ∀ E∈F,E⊆D) :
    avg p D (fun Q => uniform_minimal_transversal_weight r (cut F Q)) =
      ∑ T∈minima F,(p*(1/(r:ℝ)))^T.card := by
  exact TransversalBernoulli.subset_sample r p F D support
