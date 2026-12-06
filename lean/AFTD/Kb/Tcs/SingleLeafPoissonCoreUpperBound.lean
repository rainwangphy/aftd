import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteLeafDrawUpperByPoissonMarks
import AFTD.Kb.Tcs.UniformTransversalOverfullLeafPairBound
import AFTD.Kb.Tcs.SingleLeafPoissonCoreLowerBound
import AFTD.Kb.Tcs.PoissonLeafCoreObjective
import AFTD.Kb.Tcs.UniformMinimalTransversalWeight
import AFTD.Kb.Tcs.G

/-!
# single_leaf_poisson_core_upper_bound

Topic: combinatorics   Node: f87c1236aa3c

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

The full weight after adjoining one uniform leaf is at most its Poisson-marked core objective plus three halves of its squared visible fraction.
-/

open Finset
namespace TransversalLeaf
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem poisson_upper (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V)
    (hb : B.card=s) (hF : ∀ E∈F,E.card ≤ s) :
    uniform_minimal_transversal_weight s (insert B F) ≤
      poisson_leaf_core_objective s F B + 3*(((visible F B).card:ℝ)/s)^2/2 := by
  let K := visible F B
  let g := value s F B
  have hK : K⊆B := inter_subset_left
  have hsize (Q : Finset V) : ∀ R ∈ residual F B Q, R.card≤ s := by
    rintro R hR
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hR
    exact (card_le_card sdiff_subset).trans (hF _ (mem_filter.mp hd).1)
  have ranged (Q : Finset V) (_ : Q⊆K) : 0≤ g Q ∧ g Q≤ 1 := bounded_weight s hs _ (hsize Q)
  have outside_const (c : V) (hc : c ∈ B\K) : g {c}=g ∅ := by
    have hn : c∉F.biUnion id := fun h => (mem_sdiff.mp hc).2 (mem_inter.mpr ⟨(mem_sdiff.mp hc).1,h⟩)
    have hf : F.filter (fun E => Disjoint E {c})=F := by
      apply filter_true_of_mem
      intro E hE
      exact disjoint_singleton_right.mpr (fun he => hn (mem_biUnion.mpr ⟨E,hE,he⟩))
    dsimp only [g,value,residual]
    rw [hf]
    simp
  have part := Finset.sum_sdiff hK (f:=fun c => g {c})
  have he : ∑ c ∈ B\K, g {c} = (((B\K).card:ℝ)*g ∅) := by
    rw [sum_congr rfl outside_const,sum_const,nsmul_eq_mul]
  rw [he,card_sdiff_of_subset hK,hb,Nat.cast_sub ((card_le_card hK).trans_eq hb)] at part
  have hs' : (s:ℝ) ≠0 := by exact_mod_cast hs.ne'
  have he' : (1-(K.card:ℝ)/s)*g ∅+(∑ c∈K,g {c})/s = (∑ c∈B,g {c})/s := by
    rw [←part]
    field_simp <;> ring
  have avg := average_upper s hs K g ranged
  rw [he'] at avg
  have excess := TransversalBernoulli.leaf_upper s hs F B hb hF
  change uniform_minimal_transversal_weight s (insert B F) ≤ (∑ c∈B,g {c})/s + (K.powersetCard 2).card*(1/(s:ℝ))^2 at excess
  have co : ((K.powersetCard 2).card:ℝ) ≤ (K.card:ℝ)^2/2 := by
    rw [card_powersetCard]
    simpa using (Nat.choose_le_pow_div (α:=ℝ) 2 K.card)
  have co' := mul_le_mul_of_nonneg_right co (sq_nonneg (1/(s:ℝ)))
  change uniform_minimal_transversal_weight s (insert B F) ≤ marking s K g + 3*((K.card:ℝ)/s)^2/2
  have algebra : (K.card:ℝ)^2/2*(1/(s:ℝ))^2=((K.card:ℝ)/s)^2/2 := by ring
  rw [algebra] at co'
  linarith only [excess,avg,co']
end TransversalLeaf

open TransversalLeaf Finset in
open scoped Classical in
theorem single_leaf_poisson_core_upper_bound {V : Type*} [Fintype V] [DecidableEq V] (s : ℕ) (hs : 0 < s) (F : Finset (Finset V)) (B : Finset V)
    (hb : B.card=s) (hF : ∀ E∈F,E.card ≤ s) :
    uniform_minimal_transversal_weight s (insert B F) ≤
      poisson_leaf_core_objective s F B + 3*(((visible F B).card:ℝ)/s)^2/2 := by
  exact TransversalLeaf.poisson_upper s hs F B hb hF
