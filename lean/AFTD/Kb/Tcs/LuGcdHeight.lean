import AFTD.Prelude

/-!
# lu_gcd_height

Topic: graphs   Node: 6d5330f9067d

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Univariate elimination for the cofactor determinant count.

For a finite field F of order q and E/F of degree j, the number of x in E where P(x) and Q(x) do not both vanish equals q^j minus the degree of gcd(X^(q^j)−X,P,Q).
-/

namespace LUExact
open Polynomial Finset Classical
noncomputable section
variable {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {j : ℕ} {P : F[X]}

def ht (j : ℕ) (P Q : F[X]) : ℕ :=
  Nat.card F^j - (gcd (X^(Nat.card F^j)-X) (gcd P Q)).natDegree

lemma bound (h : P≠0) (s : Finset E) (hs : ∀ x∈s, aeval x P=0) : s.card ≤ P.natDegree := by
  have nz := map_ne_zero (f:=algebraMap F E) h
  rw [←natDegree_map (f:=algebraMap F E)]
  apply card_le_degree_of_subset_roots
  intro x hx
  change x ∈ s at hx
  rw [mem_roots nz]
  rw [IsRoot,eval_map,←aeval_def]
  exact hs _ hx

end
end LUExact

open Polynomial Finset Classical LUExact in
theorem lu_gcd_height {F E : Type} [Field F] [Fintype F] [Field E] [Fintype E] [Algebra F E]
    {j : ℕ} (he : Module.finrank F E=j) (P Q : F[X]) :
    ht j P Q = ∑ x : E, if aeval x P ≠ 0 ∨ aeval x Q ≠ 0 then (1:ℕ) else 0 := by
  classical
  let T := (X^(Nat.card F^j)-X : F[X])
  let G := gcd T (gcd P Q)
  have hq : Nat.card F^j=Fintype.card E := by
    rw [←he,←Module.natCard_eq_pow_finrank,Nat.card_eq_fintype_card]
  have tq : 1<Nat.card F^j := hq.symm ▸ Fintype.one_lt_card
  have deg : T.natDegree=Nat.card F^j := FiniteField.X_pow_card_sub_X_natDegree_eq F tq
  have nt : T≠0 := FiniteField.X_pow_card_sub_X_ne_zero F tq
  have te (x : E) : aeval x T=0 := by
    simp only [T,map_sub,map_pow,aeval_X,hq,FiniteField.pow_card,sub_self]
  have ge (x : E) : aeval x G=0 ↔ aeval x P=0 ∧ aeval x Q=0 := by
    simp only [G,←minpoly.dvd_iff,_root_.dvd_gcd_iff,minpoly.dvd F x (te x),true_and]
  obtain ⟨W,hw⟩ : G ∣ T := gcd_dvd_left .. 
  have ng : G≠0 := left_ne_zero_of_mul (hw ▸ nt : G*W≠0)
  have nw : W≠0 := right_ne_zero_of_mul (hw ▸ nt : G*W≠0)
  let s := (univ : Finset E).filter fun x => aeval x P ≠ 0 ∨ aeval x Q ≠ 0
  have small : (univ \ s).card ≤ G.natDegree := by
    apply LUExact.bound ng
    intro x hx
    have z := (mem_sdiff.mp hx).2
    simpa [s,ge] using z
  have other : s.card ≤ W.natDegree := by
    apply LUExact.bound nw
    intro x hx
    have v := te x
    rw [hw,map_mul] at v
    apply (mul_eq_zero.mp v).resolve_left
    intro a
    exact (mem_filter.mp hx).2.elim (fun t => t (ge x |>.mp a).1) (fun t => t (ge x |>.mp a).2)
  have cs := card_le_univ s
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at small
  have d : G.natDegree+W.natDegree=Nat.card F^j :=
    (natDegree_mul ng nw).symm.trans (hw ▸ deg)
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  change Nat.card F^j-G.natDegree = s.card
  omega
