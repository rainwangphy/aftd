import AFTD.Prelude

/-!
# rank_pair_cycle_colors

Topic: social_choice   Node: 3196de946815

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Orientation for transferring a point between two sums in a common cycle.

Let A and B be two permutations of ranks zero through n−1. Suppose distinct rows x,y are on one cycle of the permutation taking i to the row with second rank A(i). There is a labelling R,L of the two ranks within each row such that A(x) and B(x) are distinct, the R entries outside x and y are distinct and avoid those two ranks, and every rank occurs as an L entry outside x and y or as one of the two entries of y.
-/

open Finset

theorem rank_pair_cycle_colors (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n)
    (xy : x ≠ y) (path : ∃ k : ℕ, (fun i => B.symm (A i))^[k] y = x) :
    ∃ R L : Fin n → ℕ,
      (∀ i, (R i = (A i).val ∧ L i = (B i).val) ∨ (R i = (B i).val ∧ L i = (A i).val)) ∧
      (A x) ≠ (B x) ∧
      Set.InjOn R {i | i ≠ x ∧ i ≠ y} ∧
      (∀ i, i ≠ x → i ≠ y → R i ≠ (A x).val ∧ R i ≠ (B x).val) ∧
      ∀ t : Fin n, t = A y ∨ t = B y ∨ ∃ i, i ≠ x ∧ i ≠ y ∧ L i = t.val := by
  classical
  let u := fun i => B.symm (A i)
  let K := Nat.find path
  have hx : u^[K] y = x := Nat.find_spec path
  have small (m) (hm : m < K) : u^[m] y ≠ x := Nat.find_min path hm
  have pos : 0 < K := Nat.pos_of_ne_zero (by
    intro e
    rw [e,Function.iterate_zero_apply] at hx
    exact xy hx.symm)
  let F (i) := ∃ k, k < K ∧ u^[k] y = i
  have fy : F y := ⟨0,pos,rfl⟩
  have fx : ¬ F x := fun ⟨m,hm,e⟩ => small m hm e
  have prev (i j) (e : A i = B j) : F i ↔ j = x ∨ F j ∧ j ≠ y := by
    have step : u i = j := by simp [u,e]
    constructor
    · rintro ⟨k,hk,rfl⟩
      have f : u^[k+1] y = j := by rw [Function.iterate_succ_apply',step]
      by_cases t : k+1 = K
      · rw [t,hx] at f; exact Or.inl f.symm
      refine Or.inr ⟨⟨k+1,by omega,f⟩,?_⟩
      intro jy
      rw [jy] at f
      have h := hx
      rw [show K = K-(k+1)+(k+1) by omega,Function.iterate_add_apply,f] at h
      exact small (K-(k+1)) (by omega) h
    · intro q
      have w : ∃ m, 0 < m ∧ m ≤ K ∧ u^[m] y = j := by
        rcases q with rfl|⟨⟨m,hm,em⟩,jy⟩
        · exact ⟨K,pos,le_rfl,hx⟩
        · refine ⟨m,?_,hm.le,em⟩
          by_contra! h
          rw [show m = 0 by omega,Function.iterate_zero_apply] at em
          exact jy em.symm
      obtain ⟨_|k,hk,le,h⟩ := w
      · omega
      rw [Function.iterate_succ_apply',← step] at h
      exact ⟨k,by omega,(B.symm.injective.comp A.injective) h⟩
  let R (i) := if F i then (B i).val else (A i).val
  let L (i) := if F i then (A i).val else (B i).val
  refine ⟨R,L,?_,?_,?_,?_,?_⟩
  · intro i
    by_cases h : F i <;> simp [R,L,h]
  · intro e; exact fx ((prev x x e).mpr (Or.inl rfl))
  · intro i hi j hj h
    change i ≠ x ∧ i ≠ y at hi
    change j ≠ x ∧ j ≠ y at hj
    unfold R at h
    split_ifs at h with fi fj fj
    · exact B.injective (Fin.ext h)
    · exact (fj ((prev j i (Fin.ext h.symm)).mpr (Or.inr ⟨fi,hi.2⟩))).elim
    · exact (fi ((prev i j (Fin.ext h)).mpr (Or.inr ⟨fj,hj.2⟩))).elim
    · exact A.injective (Fin.ext h)
  · intro i ix iy
    unfold R
    split_ifs with h
    · exact ⟨fun e => fx ((prev x i (Fin.ext e.symm)).mpr (Or.inr ⟨h,iy⟩)),
        fun e => ix (B.injective (Fin.ext e))⟩
    · exact ⟨fun e => ix (A.injective (Fin.ext e)),
        fun e => h ((prev i x (Fin.ext e)).mpr (Or.inl rfl))⟩
  · intro t
    obtain ⟨i,ri⟩ := A.surjective t
    obtain ⟨j,rj⟩ := B.surjective t
    have e := prev i j (ri.trans rj.symm)
    by_cases a : i = y
    · exact Or.inl (a ▸ ri.symm)
    by_cases b : j = y
    · exact Or.inr (Or.inl (b ▸ rj.symm))
    by_cases h : F i
    · exact Or.inr (Or.inr ⟨i,fun z => fx (z ▸ h),a,by simp [L,h,ri]⟩)
    have nj : j ≠ x := fun z => h (e.mpr (Or.inl z))
    have no : ¬ F j := fun p => h (e.mpr (Or.inr ⟨p,b⟩))
    exact Or.inr (Or.inr ⟨j,nj,b,by simp [L,no,rj]⟩)
