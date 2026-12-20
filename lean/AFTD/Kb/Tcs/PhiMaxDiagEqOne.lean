import AFTD.Prelude
import AFTD.Kb.Tcs.PhiMax
import AFTD.Kb.Tcs.PhiFamily
import AFTD.Kb.Tcs.IsMinimalPiCover

/-!
# phi_max_diag_eq_one

Topic: combinatorics   Node: 6372c701cb75

Provenance: helper lemma. scout/2612-27071-maximum-number-of-minimal-covers-of-a-family.md:204

For every positive integer p ≥ 1, the supremum in ℕ phi_max p p p of minimal (p, p)-covers of p-uniform hypergraphs equals 1.
-/

lemma phi_max_diag_eq_one_phi_family_le_one
    (F : Finset (Finset ℕ)) (p : ℕ) (hF : ∀ e ∈ F, e.card = p) :
    phi_family F p p ≤ 1 := by
  classical
  unfold phi_family
  rw [Finset.card_le_one]
  intro C1 h1 C2 h2
  have h_eq : ∀ C : Finset ℕ,
      C ∈ ({C ∈ (F.biUnion id).powerset | is_minimal_pi_cover F p p C} :
            Finset (Finset ℕ)) → C = F.biUnion id := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hcpow, hCmin⟩ := hC
    have hCsub : C ⊆ F.biUnion id := Finset.mem_powerset.mp hcpow
    apply Finset.Subset.antisymm hCsub
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨e, heF, hxe⟩ := hx
    have hcover : p ≤ (C ∩ e).card := hCmin.2.1 e heF
    have hle : (C ∩ e).card ≤ e.card := Finset.card_le_card Finset.inter_subset_right
    have heqcard : (C ∩ e).card = e.card :=
      le_antisymm hle (by simpa [hF e heF] using hcover)
    have hinter : C ∩ e = e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right heqcard.ge
    have hxe' : x ∈ C ∩ e := by simpa [hinter] using hxe
    exact (Finset.mem_inter.mp hxe').1
  exact (h_eq C1 h1).trans (h_eq C2 h2).symm

lemma phi_max_diag_eq_one_minimal_of_union_card
    (F : Finset (Finset ℕ)) (p : ℕ)
    (hF : ∀ e ∈ F, e.card = p)
    (hUcard : (F.biUnion id).card = p + p) :
    is_minimal_pi_cover F p p (F.biUnion id) := by
  refine ⟨hUcard, ?_, ?_⟩
  · intro e heF
    have hesub : e ⊆ F.biUnion id := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨e, heF, hx⟩
    have hUinter : (F.biUnion id) ∩ e = e := by
      ext x
      simp only [Finset.mem_inter]
      constructor
      · intro h; exact h.2
      · intro hx; exact ⟨hesub hx, hx⟩
    rw [hUinter, hF e heF]
  · intro C' hC'
    obtain ⟨x, hxU, hxC'⟩ := Finset.exists_of_ssubset hC'
    rw [Finset.mem_biUnion] at hxU
    obtain ⟨e, heF, hxe⟩ := hxU
    refine ⟨e, heF, ?_⟩
    have hssub : C' ∩ e ⊂ e := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.inter_subset_right, ?_⟩
      intro heq
      have : x ∈ C' ∩ e := by rw [heq]; exact hxe
      exact hxC' (Finset.mem_inter.mp this).1
    have hlt : (C' ∩ e).card < e.card := Finset.card_lt_card hssub
    simpa [hF e heF] using hlt

lemma phi_max_diag_eq_one_phi_family_eq_one
    (F : Finset (Finset ℕ)) (p : ℕ)
    (hF : ∀ e ∈ F, e.card = p)
    (hUcard : (F.biUnion id).card = p + p) :
    phi_family F p p = 1 := by
  classical
  let U := F.biUnion id
  have hUmem : U ∈ ({C ∈ U.powerset | is_minimal_pi_cover F p p C} :
      Finset (Finset ℕ)) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_powerset.mpr (Finset.Subset.refl U),
      phi_max_diag_eq_one_minimal_of_union_card F p hF (by simpa [U] using hUcard)⟩
  have hunique : ∀ C ∈ ({C ∈ U.powerset | is_minimal_pi_cover F p p C} :
      Finset (Finset ℕ)), C = U := by
    intro C hC
    rw [Finset.mem_filter] at hC
    obtain ⟨hcpow, hCmin⟩ := hC
    have hCsub : C ⊆ U := Finset.mem_powerset.mp hcpow
    apply Finset.Subset.antisymm hCsub
    intro x hx
    rw [show U = F.biUnion id from rfl, Finset.mem_biUnion] at hx
    obtain ⟨e, heF, hxe⟩ := hx
    have hcover : p ≤ (C ∩ e).card := hCmin.2.1 e heF
    have hle : (C ∩ e).card ≤ e.card := Finset.card_le_card Finset.inter_subset_right
    have heqcard : (C ∩ e).card = e.card :=
      le_antisymm hle (by simpa [hF e heF] using hcover)
    have hinter : C ∩ e = e :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right heqcard.ge
    have hxe' : x ∈ C ∩ e := by simpa [hinter] using hxe
    exact (Finset.mem_inter.mp hxe').1
  have hset : ({C ∈ U.powerset | is_minimal_pi_cover F p p C} :
      Finset (Finset ℕ)) = {U} := by
    rw [Finset.eq_singleton_iff_unique_mem]
    exact ⟨hUmem, hunique⟩
  unfold phi_family
  dsimp [U] at hset
  rw [hset]
  simp

lemma phi_max_diag_eq_one_exists_family
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ F : Finset (Finset ℕ),
      (∀ e ∈ F, e.card = p) ∧ phi_family F p p = 1 := by
  classical
  let A : Finset ℕ := Finset.range p
  let B : Finset ℕ := Finset.Ico p (2 * p)
  let F : Finset (Finset ℕ) := {A, B}
  have hA : A.card = p := by simp [A]
  have hB : B.card = p := by
    simp [B, Nat.card_Ico]
    omega
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    simp [A] at hxA
    simp [B] at hxB
    omega
  have hABcard : (A ∪ B).card = p + p := by
    rw [Finset.card_union_of_disjoint hdisj, hA, hB]
  have hF : ∀ e ∈ F, e.card = p := by
    intro e he
    simp [F] at he
    rcases he with rfl | rfl
    · exact hA
    · exact hB
  have hUnion : (F.biUnion id).card = p + p := by
    rw [show F.biUnion id = A ∪ B by simp [F]]
    exact hABcard
  exact ⟨F, hF, phi_max_diag_eq_one_phi_family_eq_one F p hF hUnion⟩

/-- Every p-uniform hypergraph has at most one minimal (p, p)-cover, so phi(p, p, p) = 1. -/
theorem phi_max_diag_eq_one (p : ℕ) (hp : 1 ≤ p) : phi_max p p p = 1 := by
  classical
  let S : Set ℕ := {n | ∃ F : Finset (Finset ℕ),
    (∀ e ∈ F, e.card = p) ∧ phi_family F p p = n}
  have hS_le : ∀ n ∈ S, n ≤ 1 := by
    intro n hn
    obtain ⟨F, hF, rfl⟩ := hn
    exact phi_max_diag_eq_one_phi_family_le_one F p hF
  have hbdd : ∃ N : ℕ, ∀ n ∈ S, n ≤ N := ⟨1, hS_le⟩
  have h1mem : (1 : ℕ) ∈ S := by
    obtain ⟨F, hF, hphi⟩ := phi_max_diag_eq_one_exists_family p hp
    exact ⟨F, hF, hphi⟩
  unfold phi_max
  change sSup S = 1
  rw [Nat.sSup_def hbdd]
  have hfind_le : Nat.find hbdd ≤ 1 := Nat.find_min' hbdd hS_le
  have hfind_spec := Nat.find_spec hbdd
  have h1_le_find : 1 ≤ Nat.find hbdd := hfind_spec 1 h1mem
  omega
