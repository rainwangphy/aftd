import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteDenseEndpointsSplitOneVacancyPair
import AFTD.Kb.Tcs.SupertokenGraphPartitionWalkLengths
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.F

/-!
# supertoken_graph_high_density_reduces_to_two_boundaries

Topic: graphs   Node: 9d235a48d0df

Provenance: original. Related work: Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

Let G be any simple graph on Fin n with n positive, and m a natural number. Assume that for all site capacities a≥2, vacancy counts 0<b<a, and token counts j with j+b=na, whenever b=1 or b+1=a every pair of capacity-a j-label configurations on G admits a walk of length at most jm. Then for every s≥2, 0<h<s, and k+h=ns, every pair of capacity-s k-label configurations on G admits a walk of length at most km.
-/

open SimpleGraph Finset TokenCycleBalanced
namespace DenseCapacityRoute
variable {n : ℕ} [NeZero n]
abbrev inherited {k₀ : ℕ} (G : SimpleGraph (Fin n)) (m a j : ℕ) (x₀ y₀ : Fin k₀→Fin n) :=
  ∀ f : Fin j ↪ Fin k₀, ∀ X Y : C n j a, (∀ i,X.val i=x₀ (f i) ∧ Y.val i=y₀ (f i)) →
    ∃ p : (supertoken_graph G j a).Walk X Y, p.length ≤ j*m

theorem reduce {k₀ : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) (x₀ y₀ : Fin k₀→Fin n)
    (s₀ h₀ : ℕ) (pair : ∀ j,j+1=n*2 → inherited G m 2 j x₀ y₀)
    (edge : ∀ a j b, 2 ≤ a → 0<b → b<a → j+b=n*a → a+2*h₀=s₀+2*b →
      (b=1 ∨ b+1=a) → inherited G m a j x₀ y₀)
    (s k h : ℕ) (hs : 2 ≤ s) (hh : 0<h) (lt : h<s) (tot : k+h=n*s)
    (inv : s+2*h₀=s₀+2*h) : inherited G m s k x₀ y₀ := by
  classical
  induction s using Nat.strong_induction_on generalizing k h with
  | h s ih =>
    by_cases boundary : h=1 ∨ h+1=s
    · exact edge s k h hs hh lt tot inv boundary
    intro f x y matchXY
    obtain ⟨F,fc,cx,cy⟩ := finite_dense_endpoints_split_one_vacancy_pair n k s h (by omega) (by omega) x y tot
    let R := univ \ F
    have sz : R.card+F.card=k := by simpa [R] using card_sdiff_add_card_eq_card (subset_univ F)
    have cs : 2+(s-2)=s := by omega
    obtain ⟨x₁,y₁,x₂,y₂,xy₁,xy₂,glue⟩ := supertoken_graph_partition_walk_lengths G 2 (s-2) cs x y F cx cy
    have total : R.card+(h-1)=n*(s-2) := by rw [Nat.mul_sub]; omega
    obtain ⟨p,pb⟩ := pair F.card fc ((F.orderEmbOfFin rfl).toEmbedding.trans f) x₁ y₁ (by
      intro i; exact ⟨(xy₁ i).1.trans (matchXY _).1,(xy₁ i).2.trans (matchXY _).2⟩)
    obtain ⟨q,qb⟩ := ih (s-2) (by omega) R.card (h-1) (by omega) (by omega) (by omega) total
      (by omega) ((R.orderEmbOfFin rfl).toEmbedding.trans f) x₂ y₂ (by
        intro i; exact ⟨(xy₂ i).1.trans (matchXY _).1,(xy₂ i).2.trans (matchXY _).2⟩)
    obtain ⟨w,len⟩ := glue p q
    have cost := congrArg (·*m) sz
    rw [Nat.add_mul] at cost
    exact ⟨w,by omega⟩
end DenseCapacityRoute
open DenseCapacityRoute

theorem supertoken_graph_high_density_reduces_to_two_boundaries {n : ℕ} [NeZero n]
    (G : SimpleGraph (Fin n)) (m : ℕ)
    (boundary : ∀ a j b, 2 ≤ a → 0<b → b<a → j+b=n*a → (b=1 ∨ b+1=a) →
      ∀ X Y : TokenCycleBalanced.C n j a, ∃ p : (supertoken_graph G j a).Walk X Y,p.length ≤ j*m)
    (s k h : ℕ) (hs : 2 ≤ s) (hh : 0<h) (lt : h<s) (tot : k+h=n*s) (x y : TokenCycleBalanced.C n k s) :
    ∃ w : (supertoken_graph G k s).Walk x y,w.length ≤ k*m := by
  exact reduce G m x.val y.val s h
    (fun j sz _ X Y _ => boundary 2 j 1 (by decide) (by decide) (by decide) sz (Or.inl rfl) X Y)
    (fun a j b ha hb lt sz _ edge _ X Y _ => boundary a j b ha hb lt sz edge X Y)
    s k h hs hh lt tot rfl (Function.Embedding.refl _) x y (by simp)
