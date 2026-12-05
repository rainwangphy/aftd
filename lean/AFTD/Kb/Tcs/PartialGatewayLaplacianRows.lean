import AFTD.Prelude
import AFTD.Kb.Tcs.CliqueWithPartialGateway

/-!
# partial_gateway_laplacian_rows

Topic: graphs   Node: f365a158b1ab

Provenance: helper lemma. Fixed-size path-complete structures, https://arxiv.org/html/2411.13439v1, section 4, studied here for the different hitting-time index in arXiv:2611.34295, section 3.

The grounded clique rows of the partial gateway have diagonal p or p+1 followed by subtraction of a common row sum, with an extra gateway correction on its neighbors.
-/

open Finset

private theorem gatewayCliqueRow {p : ℕ} (S : Finset (Fin p)) (x : Fin p)
    (f : Unit ⊕ Fin p → ℚ) [DecidableRel (clique_with_partial_gateway S).Adj] :
    (∑ z∈(clique_with_partial_gateway S).neighborFinset (.inr x), f z)+f (.inr x) =
      (∑ z : Fin p, f (.inr z))+(if x∈S then f (.inl ()) else 0) := by
  classical
  let G := clique_with_partial_gateway S
  change (∑ z∈G.neighborFinset (.inr x), f z)+f (.inr x) = _
  have h (z : Fin p) : (if G.Adj (.inr x) (.inr z) then f (.inr z) else 0) =
      f (.inr z)-(if z=x then f (.inr z) else 0) := by
    by_cases he : z=x
    · subst z
      rw [if_neg (G.irrefl),if_pos rfl,sub_self]
    · rw [if_pos (show G.Adj (.inr x) (.inr z) from Ne.symm he),if_neg he,sub_zero]
  have hg : (if G.Adj (.inr x) (.inl default) then f (.inl default) else 0)=
      (if x∈S then f (.inl ()) else 0) := by
    by_cases hx : x∈S
    · rw [if_pos (show G.Adj (.inr x) (.inl default) from hx),if_pos hx]
    · rw [if_neg (show ¬G.Adj (.inr x) (.inl default) from hx),if_neg hx]
  rw [G.neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique,h,sum_sub_distrib,Finset.sum_ite_eq',mem_univ,if_true]
  rw [hg]
  ring

private theorem gatewayOnlyRow {p : ℕ} (S : Finset (Fin p))
    (f : Unit ⊕ Fin p → ℚ) [DecidableRel (clique_with_partial_gateway S).Adj] :
    (∑ z∈(clique_with_partial_gateway S).neighborFinset (.inl ()), f z)=∑ z∈S,f (.inr z) := by
  classical
  let G := clique_with_partial_gateway S
  change (∑ z∈G.neighborFinset (.inl ()), f z)=_
  rw [G.neighborFinset_eq_filter,sum_filter,Fintype.sum_sum_type]
  simp only [Fintype.sum_unique]
  have hg : ¬G.Adj (.inl ()) (.inl default) := fun h => h
  have hv (i : Fin p) : (if G.Adj (.inl ()) (.inr i) then f (.inr i) else 0)=
      (if i∈S then f (.inr i) else 0) := by
    by_cases hi : i∈S
    · rw [if_pos (show G.Adj (.inl ()) (.inr i) from hi),if_pos hi]
    · rw [if_neg (show ¬G.Adj (.inl ()) (.inr i) from hi),if_neg hi]
  simp only [if_neg hg,zero_add,hv,← sum_filter,filter_mem_eq_inter,univ_inter]

theorem partial_gateway_laplacian_rows (p : ℕ) (S : Finset (Fin p))
    [DecidableRel (clique_with_partial_gateway S).Adj] (f : Unit ⊕ Fin p → ℚ) :
    let G := clique_with_partial_gateway S
    let g : Unit ⊕ Fin p := .inl ()
    let L (x : Unit ⊕ Fin p) := (G.degree x:ℚ)*f x-∑ z∈G.neighborFinset x,f z
    G.degree g=S.card ∧ L g=(S.card:ℚ)*f g-(∑ z∈S,f (.inr z)) ∧
    ∀ x : Fin p, let w := if x∈S then (1:ℚ) else 0
      (G.degree (.inr x):ℚ)+1=p+w ∧
      L (.inr x)=((p:ℚ)+w)*f (.inr x)-(∑ z : Fin p,f (.inr z))-w*f g := by
  let G := clique_with_partial_gateway S
  let g : Unit ⊕ Fin p := .inl ()
  have hdeg := gatewayOnlyRow S (fun _ => 1)
  simp only [sum_const,nsmul_eq_mul,mul_one,SimpleGraph.card_neighborFinset_eq_degree] at hdeg
  have hdegN : G.degree g=S.card := by exact_mod_cast hdeg
  refine ⟨hdegN,?_,?_⟩
  · change (G.degree g:ℚ)*f g-_=_
    rw [hdegN,gatewayOnlyRow S f]
  · intro x
    have hd := gatewayCliqueRow S x (fun _ => 1)
    simp only [sum_const,nsmul_eq_mul,mul_one,SimpleGraph.card_neighborFinset_eq_degree,card_univ,Fintype.card_fin] at hd
    refine ⟨hd,?_⟩
    have hrow := gatewayCliqueRow S x f
    by_cases hm : x∈S
    · simp only [if_pos hm] at hd hrow ⊢
      have hd' := congrArg (fun z : ℚ => z*f (.inr x)) hd
      try dsimp only at hd'
      linarith only [hd',hrow]
    · simp only [if_neg hm] at hd hrow ⊢
      have hd' := congrArg (fun z : ℚ => z*f (.inr x)) hd
      try dsimp only at hd'
      linarith only [hd',hrow]
