import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.HypercubeRipsSectionCard
import AFTD.Kb.Tcs.HypercubeCoordinateSectionAntipodalDistance
import AFTD.Kb.Tcs.HypercubeParitySectionAntipodalDistance

/-!
# hypercube_rips_full_section_cycle

Topic: combinatorics   Node: 5a5f5f643dfb

Provenance: helper lemma. OP-4251, proposed here. Compare arXiv:2309.06222 Section 4 and Non-Example 7.4, arXiv:2611.20820 Theorem 1.3 and Section 5.7.

For n>r≥3, every section S, field K and linear order on the cube admit a cycle in dimension 2^r−1 whose coefficients are nonzero exactly on the 2^r-vertex Rips faces contained in S.
-/

/- Coning a cycle with a new vertex, using the ambient order on vertices. -/

private def op4251_cone {V K : Type*} [LinearOrder V] [Field K]
    (a : V) (z : Finset V → K) (F : Finset V) : K :=
  if a ∈ F then (-1 : K) ^ (F.filter (· < a)).card * z (F.erase a) else 0

private lemma op4251_cone_sign {V : Type*} [LinearOrder V] (K : Type*) [Field K]
    {a v : V} (hva : v ≠ a) (F : Finset V) (ha : a ∉ F) (hv : v ∉ F) :
    (-1 : K) ^ ((insert a F : Finset V).filter (· < v)).card *
      (-1 : K) ^ ((insert v F : Finset V).filter (· < a)).card =
    -((-1 : K) ^ (F.filter (· < a)).card) * (-1 : K) ^ (F.filter (· < v)).card := by
  have ha' : a ∉ F.filter (· < v) := fun h => ha (Finset.mem_filter.mp h).1
  have hv' : v ∉ F.filter (· < a) := fun h => hv (Finset.mem_filter.mp h).1
  rw [Finset.filter_insert, Finset.filter_insert]
  rcases lt_or_gt_of_ne hva with h | h
  · rw [if_pos h, if_neg (not_lt_of_ge h.le), Finset.card_insert_of_notMem hv', pow_succ]
    ring
  · rw [if_neg (not_lt_of_ge h.le), if_pos h, Finset.card_insert_of_notMem ha', pow_succ]
    ring

private lemma op4251_boundary_cone_insert {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
    (a : V) (z : Finset V → K) (havoid : ∀ F, a ∈ F → z F = 0)
    (F : Finset V) (ha : a ∉ F) :
    simplicial_boundary (op4251_cone a z) (insert a F) =
      -((-1 : K) ^ (F.filter (· < a)).card) * simplicial_boundary z F := by
  unfold simplicial_boundary
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : v = a
  · subst v
    simp [havoid _ (Finset.mem_insert_self a F)]
  by_cases hv : v ∈ F
  · simp [hv]
  have hv' : v ∉ insert a F := by simp [h, hv]
  have ha' : a ∈ insert v (insert a F : Finset V) := by simp
  have hfilter : (insert v (insert a F : Finset V) : Finset V).filter (· < a) =
      (insert v F : Finset V).filter (· < a) := by
    rw [Finset.insert_comm, Finset.filter_insert]
    simp
  rw [if_pos hv', if_pos hv, op4251_cone, if_pos ha', hfilter,
    Finset.erase_insert_of_ne h, Finset.erase_insert ha, ← mul_assoc,
    op4251_cone_sign K h F ha hv, mul_assoc]

private lemma op4251_boundary_cone {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
    (a : V) (z : Finset V → K) (havoid : ∀ F, a ∈ F → z F = 0)
    (hcycle : ∀ F, simplicial_boundary z F = 0) (F : Finset V) :
    simplicial_boundary (op4251_cone a z) F = z F := by
  by_cases ha : a ∈ F
  · have h := op4251_boundary_cone_insert a z havoid (F.erase a) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase ha, hcycle, mul_zero] at h
    exact h.trans (havoid _ ha).symm
  unfold simplicial_boundary
  rw [Finset.sum_eq_single a]
  · rw [if_pos ha, op4251_cone, if_pos (Finset.mem_insert_self _ _), Finset.erase_insert ha,
      Finset.filter_insert, if_neg (lt_irrefl _), ← mul_assoc, ← mul_pow]
    simp
  · intro x _ hx
    simp [op4251_cone, ha, Ne.symm hx]
  · simp

private lemma op4251_boundary_pair {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
    (a b : V) (z : Finset V → K) (ha : ∀ F, a ∈ F → z F = 0)
    (hb : ∀ F, b ∈ F → z F = 0)
    (hc : ∀ F, simplicial_boundary z F = 0) (F : Finset V) :
    simplicial_boundary (fun G => op4251_cone a z G - op4251_cone b z G) F = 0 := by
  have h : simplicial_boundary (fun G => op4251_cone a z G - op4251_cone b z G) F =
      simplicial_boundary (op4251_cone a z) F - simplicial_boundary (op4251_cone b z) F := by
    unfold simplicial_boundary
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ F <;> simp [hx, mul_sub]
  rw [h, op4251_boundary_cone a z ha hc, op4251_boundary_cone b z hb hc, sub_self]

/- A top face of a cross-polytope chooses exactly one endpoint from each pair. -/

private def op4251_transversal {V : Type*} (t : V → V)
    (S : Finset V) (d : ℕ) (F : Finset V) : Prop :=
  F ⊆ S ∧ F.card = d ∧ ∀ x ∈ F, t x ∉ F

private lemma op4251_cone_support {V K : Type*} [LinearOrder V] [Field K]
    {t : V → V} (ht : Function.Involutive t)
    {a : V} {S T : Finset V} {d : ℕ} {z : Finset V → K}
    (ha : a ∈ S) (hne : t a ≠ a)
    (hT : ∀ x, x ∈ T ↔ x ∈ S ∧ x ≠ a ∧ x ≠ t a)
    (hz : ∀ F, z F ≠ 0 ↔ op4251_transversal t T d F) (F : Finset V) :
    op4251_cone a z F ≠ 0 ↔ a ∈ F ∧ op4251_transversal t S (d+1) F := by
  by_cases haf : a ∈ F
  · rw [op4251_cone, if_pos haf, mul_ne_zero_iff, hz]
    have hsign : (-1 : K) ^ (F.filter (· < a)).card ≠ 0 := by simp
    rw [and_iff_right hsign, and_iff_right haf]
    have hcard := Finset.card_erase_add_one haf
    constructor
    · rintro ⟨hsub, hsize, hcross⟩
      refine ⟨?_, by omega, ?_⟩
      · intro x hx
        by_cases hxa : x = a
        · exact hxa.symm ▸ ha
        exact ((hT x).mp (hsub (Finset.mem_erase.mpr ⟨hxa, hx⟩))).1
      · intro x hx htx
        by_cases hxa : x = a
        · subst x
          exact ((hT (t a)).mp (hsub (Finset.mem_erase.mpr ⟨hne, htx⟩))).2.2 rfl
        have hx' := Finset.mem_erase.mpr ⟨hxa, hx⟩
        have htxa : t x ≠ a := by
          intro he
          exact ((hT x).mp (hsub hx')).2.2 (by rw [← he, ht x])
        exact hcross x hx' (Finset.mem_erase.mpr ⟨htxa, htx⟩)
    · rintro ⟨hsub, hsize, hcross⟩
      refine ⟨?_, by omega, ?_⟩
      · intro x hx
        obtain ⟨hne', hx'⟩ := Finset.mem_erase.mp hx
        exact (hT x).mpr ⟨hsub hx', hne', fun h => hcross a haf (h ▸ hx')⟩
      · intro x hx htx
        exact hcross x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp htx).2
  · simp [op4251_cone, haf]

private lemma op4251_pair_hit {V : Type*} [DecidableEq V] {t : V → V}
    (ht : Function.Involutive t) {S F : Finset V} {d : ℕ}
    (hs : S.card = d + d) (hm : ∀ x ∈ S, t x ∈ S)
    (hF : op4251_transversal t S d F) (a : V) (ha : a ∈ S) :
    a ∈ F ∨ t a ∈ F := by
  obtain ⟨hsub, hcard, hcross⟩ := hF
  have hdis : Disjoint F (F.image t) := by
    rw [Finset.disjoint_left]
    intro x hx him
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp him
    exact hcross y hy hx
  have hall : F ∪ F.image t = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with h | h
      · exact hsub h
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      exact hm y (hsub hy)
    · rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ ht.injective,
        hcard, hs]
  rw [← hall, Finset.mem_union] at ha
  rcases ha with h | h
  · exact Or.inl h
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
  exact Or.inr (by rw [ht x]; exact hx)

private lemma op4251_cross_cycle {V : Type*} [Fintype V] [LinearOrder V] (K : Type*) [Field K]
    {t : V → V} (ht : Function.Involutive t)
    (d : ℕ) (S : Finset V) (hs : S.card = d + d)
    (hm : ∀ x ∈ S, t x ∈ S) (hn : ∀ x ∈ S, t x ≠ x) :
    ∃ z : Finset V → K, (∀ F, z F ≠ 0 ↔ op4251_transversal t S d F) ∧
      ∀ F, simplicial_boundary z F = 0 := by
  induction d generalizing S with
  | zero =>
    have h : S = ∅ := Finset.card_eq_zero.mp hs
    subst S
    refine ⟨fun F => if F = ∅ then 1 else 0, ?_, ?_⟩
    · intro F
      by_cases hf : F = ∅ <;> simp [op4251_transversal, hf]
    · intro F
      simp [simplicial_boundary]
  | succ d ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show S.card > 0 by omega)
    have hb := hm a ha
    have hne := hn a ha
    let T := (S.erase a).erase (t a)
    have hT : ∀ x, x ∈ T ↔ x ∈ S ∧ x ≠ a ∧ x ≠ t a := by
      intro x
      simp only [T, Finset.mem_erase]
      tauto
    have hT' : ∀ x, x ∈ T ↔ x ∈ S ∧ x ≠ t a ∧ x ≠ t (t a) := by
      intro x
      rw [hT x, ht a]
      tauto
    have hcard : T.card = d + d := by
      unfold T
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne, hb⟩),
        Finset.card_erase_of_mem ha, hs]
      omega
    have hclosed : ∀ x ∈ T, t x ∈ T := by
      intro x hx
      obtain ⟨hxs, hxa, hxb⟩ := (hT x).mp hx
      exact (hT (t x)).mpr ⟨hm x hxs, fun h => hxb (by rw [← h, ht x]),
        fun h => hxa (ht.injective h)⟩
    obtain ⟨z, hz, hcycle⟩ := ih T hcard hclosed (fun x hx => hn _ ((hT x).mp hx).1)
    have havoid : ∀ x ∉ T, ∀ F, x ∈ F → z F = 0 := by
      intro x hx F hmem
      by_contra h
      exact hx (((hz F).mp h).1 hmem)
    refine ⟨fun F => op4251_cone a z F - op4251_cone (t a) z F, ?_, ?_⟩
    · intro F
      dsimp only
      have hca := op4251_cone_support ht ha hne hT hz F
      have hcb := op4251_cone_support ht hb (hn _ hb) hT' hz F
      constructor
      · intro h
        by_contra hf
        have h1 := not_ne_iff.mp (fun h => hf (hca.mp h).2)
        have h2 := not_ne_iff.mp (fun h => hf (hcb.mp h).2)
        exact h (by rw [h1, h2, sub_zero])
      · intro hf
        rcases op4251_pair_hit ht hs hm hf a ha with h | h
        · have hzero : op4251_cone (t a) z F = 0 :=
            not_ne_iff.mp (fun h' => hf.2.2 a h (hcb.mp h').1)
          rw [hzero, sub_zero]
          exact hca.mpr ⟨h, hf⟩
        · have hzero : op4251_cone a z F = 0 :=
            not_ne_iff.mp (fun h' => hf.2.2 a (hca.mp h').1 h)
          rw [hzero, zero_sub]
          exact neg_ne_zero.mpr (hcb.mpr ⟨h, hf⟩)
    · exact op4251_boundary_pair a (t a) z (havoid a (by simp [T]))
        (havoid (t a) (by simp [T])) hcycle

/- The unique forbidden partner in a section flips all free coordinates. -/

private def op4251_flip {n : ℕ} (I : Finset (Fin n)) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j ∈ I then !(x j) else x j

private lemma op4251_flip_involutive {n : ℕ} (I : Finset (Fin n)) :
    Function.Involutive (op4251_flip I) := by
  intro x
  funext j
  by_cases h : j ∈ I <;> simp [op4251_flip, h]

private lemma op4251_flip_parity {n : ℕ} (I : Finset (Fin n)) (hI : Even I.card)
    (x : Fin n → Bool) :
    decide (Even (I.filter (fun j => op4251_flip I x j)).card) =
      decide (Even (I.filter (fun j => x j)).card) := by
  apply decide_eq_decide.mpr
  apply Nat.even_add.mp
  have hf : I.filter (fun j => op4251_flip I x j) = I.filter (fun j => ¬ x j) := by
    apply Finset.filter_congr
    intro j hj
    simp [op4251_flip, hj]
  rw [hf, add_comm, Finset.card_filter_add_card_filter_not]
  exact hI

private lemma op4251_agree {n : ℕ} {I : Finset (Fin n)} {v x y : Fin n → Bool}
    (hx : ∀ j ∉ I, x j = v j) (hy : ∀ j ∉ I, y j = v j) :
    (∃ j ∈ I, x j = y j) ↔ y ≠ op4251_flip I x := by
  constructor
  · rintro ⟨j, hj, hxy⟩ he
    rw [he] at hxy
    simp [op4251_flip, hj] at hxy
  · intro hne
    by_contra h
    apply hne
    funext j
    by_cases hj : j ∈ I
    · have hxy : x j ≠ y j := fun hxy => h ⟨j, hj, hxy⟩
      simp only [op4251_flip, if_pos hj]
      cases hxj : x j <;> cases hyj : y j <;> simp_all
    · simp [op4251_flip, hj, hx j hj, hy j hj]

private lemma op4251_section_matching {n r : ℕ} {S : Finset (Fin n → Bool)}
    (hS : is_hypercube_rips_section n r S) :
    ∃ t : (Fin n → Bool) → (Fin n → Bool), Function.Involutive t ∧
      (∀ x ∈ S, t x ∈ S) ∧
      (∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ r ↔ y ≠ t x) := by
  rcases hS with ⟨I, v, hI, rfl⟩ | ⟨hr, I, v, p, hI, rfl⟩
  · refine ⟨op4251_flip I, op4251_flip_involutive I, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx j hj
      simp [op4251_flip, hj, hx j hj]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx y hy
      exact (hypercube_coordinate_section_antipodal_distance n r I v hI x y hx hy).2.2.trans
        (op4251_agree hx hy)
  · refine ⟨op4251_flip I, op4251_flip_involutive I, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      refine ⟨?_, ?_⟩
      · intro j hj
        simp [op4251_flip, hj, hx.1 j hj]
      · have he : Even I.card := by rw [hI]; exact hr.add even_two
        exact (op4251_flip_parity I he x).trans hx.2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx y hy
      exact (hypercube_parity_section_antipodal_distance n r hr I v p hI x y hx hy).2.2.2.trans
        (op4251_agree hx.1 hy.1)

/- The ambient function type has its own decidable equality, which need not
reduce to the decidable equality supplied by the chosen linear order. -/
private lemma op4251_boundary_decEq {V K : Type*} [Fintype V] [LinearOrder V] [Field K]
    (z : Finset V → K) (F : Finset V) (d d' : DecidableEq V)
    (h : @simplicial_boundary V _ d _ K _ z F = 0) :
    @simplicial_boundary V _ d' _ K _ z F = 0 := by
  rw [Subsingleton.elim d' d]
  exact h

theorem hypercube_rips_full_section_cycle (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (S : Finset (Fin n → Bool)) (hS : is_hypercube_rips_section n r S)
    (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] :
    ∃ z : Finset (Fin n → Bool) → K,
      (∀ F, z F ≠ 0 ↔ F ⊆ S ∧ F.card = 2 ^ r ∧ F ∈ cube_rips_faces n r) ∧
      ∀ τ : Finset (Fin n → Bool), τ.card = 2 ^ r - 1 → simplicial_boundary z τ = 0 := by
  obtain ⟨t, ht, hm, he⟩ := op4251_section_matching hS
  have hs : S.card = 2 ^ r + 2 ^ r := by
    rw [hypercube_rips_section_card n r S hS, pow_succ, mul_two]
  have hne : ∀ x ∈ S, t x ≠ x := by
    intro x hx
    exact ((he x hx x hx).mp (by simp)).symm
  obtain ⟨z, hz, hc⟩ := op4251_cross_cycle K ht (2 ^ r) S hs hm hne
  refine ⟨z, ?_, fun τ _ => op4251_boundary_decEq z τ _ _ (hc τ)⟩
  intro F
  rw [hz, op4251_transversal]
  have hface : F ∈ cube_rips_faces n r ↔ ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r := by
    simp [cube_rips_faces]
  rw [hface]
  constructor
  · rintro ⟨hsub, hcard, hcross⟩
    refine ⟨hsub, hcard, ?_⟩
    intro x hx y hy
    exact (he x (hsub hx) y (hsub hy)).mpr (fun h => hcross x hx (h ▸ hy))
  · rintro ⟨hsub, hcard, hpair⟩
    refine ⟨hsub, hcard, ?_⟩
    intro x hx htx
    exact (he x (hsub hx) (t x) (hsub htx)).mp (hpair x hx (t x) htx) rfl
