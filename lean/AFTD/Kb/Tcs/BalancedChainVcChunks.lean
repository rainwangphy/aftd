import AFTD.Prelude

/-!
# balanced_chain_vc_chunks

Topic: combinatorics   Node: 06ec9e7343f0

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Given a partition of n points into at most T cells, with T positive and n at least 4T, extract at least T disjoint indexed chunks of a common positive size t, each lying in a cell. Their union covers at least half the points and n is at most 4T times t.
-/

open Finset in
theorem balanced_chain_vc_chunks {n M T : ℕ} (P : Finset (Finset (Fin n))) (hp : P.card ≤ M)
    (hc : P.biUnion id = Finset.univ)
    (hd : ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B)
    (hm : M ≤ T) (ht : 0 < T) (hn : 4*T ≤ n) :
    ∃ m t : ℕ, T ≤ m ∧ 0 < t ∧ n ≤ 4*T*t ∧ n ≤ 2*(m*t) ∧
      ∃ B : Fin m → Fin t → Fin n,
        Function.Injective (fun z : Fin m × Fin t => B z.1 z.2) ∧
        ∀ i, ∃ A ∈ P, ∀ j, B i j ∈ A := by
  classical
  let t := n / (2*T)
  have hpos : 0 < 2*T := by omega
  have ht' : 0 < t := by
    change 1 ≤ n / (2*T)
    exact (Nat.le_div_iff_mul_le hpos).mpr (by omega)
  have hbudget : 2*(T*t) ≤ n := by
    rw [← mul_assoc, mul_comm (2*T) t]
    exact Nat.div_mul_le_self n (2*T)
  have hcover : n ≤ 4*T*t := by
    have hr := Nat.mod_lt n hpos
    have he : n % (2*T) + (2*T)*t = n := Nat.mod_add_div n (2*T)
    have hu : 2*T ≤ (2*T)*t := Nat.le_mul_of_pos_right _ ht'
    rw [show 4*T*t = 2*((2*T)*t) by ring]
    omega
  let J := Σ A : ↥P, Fin (A.1.card / t)
  let m := Fintype.card J
  have hcount : m = ∑ A ∈ P, A.card / t := by
    unfold m J
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, univ_eq_attach]
    exact sum_attach P (fun A => A.card / t)
  have hdis : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro A hA D hD ne
    exact hd A hA D hD ne
  have hsum : (∑ A ∈ P, A.card) = n := by
    simpa only [id_eq, hc, card_univ, Fintype.card_fin] using (card_biUnion hdis).symm
  have hbound : n ≤ m*t + T*t := by
    calc
      n = ∑ A ∈ P, A.card := hsum.symm
      _ ≤ ∑ A ∈ P, (A.card / t * t + t) := by
        refine sum_le_sum fun A _ => ?_
        have hr := Nat.mod_lt A.card ht'
        have he := Nat.mod_add_div A.card t
        rw [mul_comm t (A.card / t)] at he
        omega
      _ = m*t + P.card*t := by
        rw [sum_add_distrib, ← sum_mul, hcount, sum_const, smul_eq_mul]
      _ ≤ m*t + T*t := Nat.add_le_add_left (Nat.mul_le_mul_right t (hp.trans hm)) _
  have htm : T ≤ m := by
    apply Nat.le_of_mul_le_mul_right _ ht'
    omega
  let f : (A : ↥P) → (Fin (A.1.card / t) × Fin t ↪ ↥(A.1)) := fun A =>
    Classical.choice (by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
      exact Nat.div_mul_le_self _ _)
  let w : J × Fin t → Fin n := fun z => (f z.1.1 (z.1.2, z.2)).1
  have hw : Function.Injective w := by
    rintro ⟨⟨A,i⟩,j⟩ ⟨⟨D,k⟩,l⟩ he
    change (f A (i,j)).1 = (f D (k,l)).1 at he
    have eq : A = D := by
      by_contra h
      have hne : A.1 ≠ D.1 := fun h' => h (Subtype.ext h')
      have hmem : (f A (i,j)).1 ∈ D.1 := he.symm ▸ (f D (k,l)).2
      exact disjoint_left.mp (hd A.1 A.2 D.1 D.2 hne) (f A (i,j)).2 hmem
    subst D
    have hpair : (i,j) = (k,l) := (f A).injective (Subtype.ext he)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
    rfl
  let e : Fin m ≃ J := (Fintype.equivFin J).symm
  refine ⟨m, t, htm, ht', hcover, by omega, fun i j => w (e i,j), ?_, ?_⟩
  · rintro ⟨i,j⟩ ⟨k,l⟩ h
    have hpair : (e i,j) = (e k,l) := hw h
    exact Prod.ext (e.injective (congrArg Prod.fst hpair)) (Prod.mk.inj hpair).2
  · intro i
    exact ⟨(e i).1.1, (e i).1.2, fun j => (f (e i).1 ((e i).2,j)).2⟩
