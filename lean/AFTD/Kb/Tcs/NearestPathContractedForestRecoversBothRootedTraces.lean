import AFTD.Prelude
import AFTD.Kb.Tcs.C

/-!
# nearest_path_contracted_forest_recovers_both_rooted_traces

Topic: graphs   Node: 32bb6e1262a7

Provenance: helper lemma. Fixed-core tree reconstruction, arXiv:2612.02091v1, Conjecture 4.4. Structural step for the two-time nearest-layer approach.

At the projection of a fixed root onto a nearest-tip path, the multisets of branch types traversed on the two legs are determined by the contracted forest inventory when the two leg types have disjoint minimum-height ranges.
-/

open Finset
namespace ContractionTraces
variable {I : Type*} [Fintype I] [DecidableEq I]
def remaining (base : I → ℤ) (child : I → I → ℕ) (trace : I → ℤ) (i : I) :=
  base i-trace i+∑ j,trace j*(child j i : ℤ)

theorem invert (base : I → ℤ) (size : I → ℕ) (limit : ℕ) (bound : ∀ i,size i≤limit)
    (child : I → I → ℕ) (smaller : ∀ i j,child j i≠0 → size i<size j)
    (u v : I → ℤ) (equal : remaining base child u=remaining base child v) : u=v := by
  have one (n : ℕ) : ∀ i,limit-size i=n → u i=v i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi
      have same (j : I) : u j*(child j i : ℤ)=v j*(child j i : ℤ) := by
        by_cases z:child j i=0
        · simp [z]
        · have lt:=smaller i j z
          have bj:=bound j
          rw [ih (limit-size j) (by omega) j rfl]
      have eq := congrFun equal i
      simp only [remaining,same] at eq
      omega
  funext i; exact one _ i rfl
end ContractionTraces

open ContractionTraces in
theorem ContractionTraces.separate
    {I : Type*} [Fintype I] [DecidableEq I] (base : I → ℤ) (size height : I → ℕ)
    (bound h : ℕ) (bounded : ∀ i,size i≤bound)
    (child : I → I → ℕ) (smaller : ∀ i j,child j i≠0 → size i<size j)
    (x y t u : I → ℤ)
    (site1 : ∀ i,height i≤h → x i=0) (site2 : ∀ i,height i≤h → y i=0)
    (tip1 : ∀ i,h<height i → t i=0) (tip2 : ∀ i,h<height i → u i=0)
    (forest : remaining base child (fun i => x i+t i)=remaining base child (fun i => y i+u i)) :
    x=y ∧ t=u := by
  have eq:=invert base size bound bounded child smaller _ _ forest
  have both (i : I) : x i=y i ∧ t i=u i := by
    have c:=congrFun eq i
    change x i+t i=y i+u i at c
    by_cases low:height i≤h
    · simp [site1 i low,site2 i low] at c ⊢
      exact c
    · have hi:=Nat.lt_of_not_ge low
      simp [tip1 i hi,tip2 i hi] at c ⊢
      exact c
  exact ⟨funext fun i => (both i).1,funext fun i => (both i).2⟩

namespace ContractionTraces
def counts {I} [DecidableEq I] (P : List I) (i : I) : ℤ := (P.count i : ℤ)
private theorem order {I} [DecidableEq I] (size : I → ℕ) (P Q : List I)
    (p : P.Pairwise (fun i j => size j<size i)) (q : Q.Pairwise (fun i j => size j<size i))
    (eq : counts P=counts Q) : P=Q := by
  have perm : P.Perm Q := List.perm_iff_count.mpr fun i => by
    have h:=congrFun eq i
    change (P.count i : ℤ)=(Q.count i : ℤ) at h
    exact_mod_cast h
  exact perm.eq_of_pairwise (fun i j _ _ h₁ h₂ => by omega) p q
end ContractionTraces

open ContractionTraces in
theorem nearest_path_contracted_forest_recovers_both_rooted_traces
    {I : Type*} [Fintype I] [DecidableEq I] (base : I → ℤ) (size height : I → ℕ)
    (bound h : ℕ) (bounded : ∀ i,size i≤bound)
    (child : I → I → ℕ) (smaller : ∀ i j,child j i≠0 → size i<size j)
    (x y t u : List I) (sorted : ∀ L∈[x,y,t,u],L.Pairwise (fun i j => size j<size i))
    (site1 : ∀ i∈x,h<height i) (site2 : ∀ i∈y,h<height i)
    (tip1 : ∀ i∈t,height i≤h) (tip2 : ∀ i∈u,height i≤h)
    (forest : remaining base child (fun i => counts x i+counts t i)=
      remaining base child (fun i => counts y i+counts u i)) : x=y ∧ t=u := by
  have site (L : List I) (s : ∀ i∈L,h<height i) (i : I) (low : height i≤h) : counts L i=0 := by
    have miss : i∉L := fun hi => (not_lt_of_ge low) (s i hi)
    simp [counts,List.count_eq_zero.mpr miss]
  have tips (L : List I) (s : ∀ i∈L,height i≤h) (i : I) (high : h<height i) : counts L i=0 := by
    have miss : i∉L := fun hi => (not_lt_of_ge (s i hi)) high
    simp [counts,List.count_eq_zero.mpr miss]
  obtain ⟨a,b⟩:=separate base size height bound h bounded child smaller _ _ _ _
    (site x site1) (site y site2) (tips t tip1) (tips u tip2) forest
  exact ⟨order size x y (sorted _ (by simp)) (sorted _ (by simp)) a,
    order size t u (sorted _ (by simp)) (sorted _ (by simp)) b⟩
