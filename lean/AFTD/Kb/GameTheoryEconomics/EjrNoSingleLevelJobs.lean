import AFTD.Prelude

/-!
# ejr_no_single_level_jobs

Topic: social_choice   Node: eee6651c7463

Provenance: helper lemma. OP-22, arXiv:2007.01795, open question 2. Auxiliary obstruction to assigning a single level to each service step. Experiments 83189–83190. The two long pairs have total weight 7 each out of 11 and the pair of heavy types has capacity two.

There are no functions J from the seven indices 0 through 6 to subsets of {0,1,2} and L from these indices to natural numbers with all the following properties. No set J(j) contains all three elements. If L(j) exceeds 2 then J(j) does not contain both 0 and 1. At least one of the first two indices has level 2. For each x in {0,1} some one of the first two indices has level 1 and includes x in J. For each x in {0,1} there is a single i in {x,2} such that for every integer r from 1 through 5 some index j satisfies 7(j+1) ≤ 11r, L(j) = r and i belongs to J(j).
-/

open Finset
set_option maxHeartbeats 1000000 in

theorem ejr_no_single_level_jobs :
    ¬ ∃ (J : Fin 7 → Finset (Fin 3)) (L : Fin 7 → ℕ),
      (∀ j, ¬ (0 ∈ J j ∧ 1 ∈ J j ∧ 2 ∈ J j)) ∧
      (∀ j, 2 < L j → ¬ (0 ∈ J j ∧ 1 ∈ J j)) ∧
      (∃ j : Fin 7, j.val < 2 ∧ L j = 2) ∧
      (∀ x : Fin 3, x.val < 2 → ∃ j : Fin 7, j.val < 2 ∧ L j = 1 ∧ x ∈ J j) ∧
      (∀ x : Fin 3, x.val < 2 → ∃ i ∈ ({x,2} : Finset (Fin 3)),
        ∀ r : ℕ, 1 ≤ r → r ≤ 5 → ∃ j : Fin 7, 7*(j.val+1) ≤ 11*r ∧ L j = r ∧ i ∈ J j) := by
  rintro ⟨J,L,all,pair,⟨d,dt,ld⟩,singles,arms⟩
  have a (x : Fin 3) (hx : x.val < 2) :
      ∃ i ∈ ({x,2} : Finset (Fin 3)), ∀ r : ℕ, 1 ≤ r → r ≤ 5 →
        ∃ j : Fin 7, 7*(j.val+1) ≤ 11*r ∧ L j = r ∧ i ∈ J j := arms x hx
  obtain ⟨i,_,w⟩ := a 0 (by decide)
  obtain ⟨j,hj,lj,_⟩ := w 1 le_rfl (by decide)
  have jz : j = 0 := Fin.ext (by omega)
  subst j
  have d1 : d = 1 := by
    have : d ≠ 0 := fun e => by subst d; omega
    apply Fin.ext
    omega
  subst d
  have first (x : Fin 3) (hx : x.val < 2) : x ∈ J 0 := by
    obtain ⟨z,zt,lz,mem⟩ := singles x hx
    have : z ≠ 1 := fun e => by subst z; omega
    have e : z = 0 := Fin.ext (by omega)
    exact e ▸ mem
  have nottwo : 2 ∉ J 0 := fun h => all 0 ⟨first 0 (by decide),first 1 (by decide),h⟩
  have jobs (x : Fin 3) (hx : x.val < 2) (r : Fin 3) :
      ∃ j : Fin 7, 2 ≤ j.val ∧ L j = r.val+3 ∧ x ∈ J j := by
    obtain ⟨v,vm,paid⟩ := arms x hx
    obtain ⟨z,zt,_,mem⟩ := paid 1 le_rfl (by decide)
    have e : z = 0 := Fin.ext (by omega)
    subst z
    have vx : v = x := by
      rcases mem_insert.mp vm with u|u
      · exact u
      have : v = 2 := mem_singleton.mp u
      exact (nottwo (this ▸ mem)).elim
    subst v
    obtain ⟨b,_,lb,bx⟩ := paid (r.val+3) (by omega) (by omega)
    have bn : b ≠ 0 := fun e => by subst b; omega
    have bo : b ≠ 1 := fun e => by subst b; omega
    exact ⟨b,by omega,lb,bx⟩
  choose f h using fun p : Fin 2 × Fin 3 =>
    jobs ⟨p.1.val,by omega⟩ p.1.isLt p.2
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨_,pval,pm⟩ := h p
    obtain ⟨_,qval,qm⟩ := h q
    rw [eq] at pval pm
    apply Prod.ext
    · by_contra ne
      apply pair (f q) (by omega)
      rcases p with ⟨u,v⟩
      rcases q with ⟨x,y⟩
      fin_cases u <;> fin_cases x <;> first | exact (ne rfl).elim | exact ⟨pm,qm⟩ | exact ⟨qm,pm⟩
    · exact Fin.ext (by omega)
  have sub : univ.image f ⊆ (univ.filter fun i : Fin 7 => 2 ≤ i.val) := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(h p).1⟩
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj] at cnt
  exact (by decide : ¬ (univ : Finset (Fin 2 × Fin 3)).card ≤
    (univ.filter fun i : Fin 7 => 2 ≤ i.val).card) cnt
