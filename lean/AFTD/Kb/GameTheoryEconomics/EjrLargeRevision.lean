import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_large_revision

Topic: social_choice   Node: ab41531e1d49

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:2504.15157 Theorem 3.1, which proves the isolation distance at a fixed size using k cubed voters and a large family of subsets. AFTD experiment 83449 uses disjoint groups, adds the next-size obstruction and reduces both counts to quadratic.

For each natural k at least three, some approval profile with k(k+1) voters and k(2k−1) candidates has a k-element committee B with the following properties. Every subset of B satisfies EJR at its own size. Every k-element committee U different from B for which every 1-cohesive group at size k has a member approving at least one member of U has at most one candidate in common with B. Every (k+1)-element committee V for which every 1-cohesive group at size k+1 has a member approving at least one member of V has at most two candidates in common with B.
-/

open Finset
namespace EJRIsolated

private abbrev Person (k : ℕ) := Fin k × Fin 2
private abbrev Index (k : ℕ) := Fin (k-1)
private abbrev Voter (k : ℕ) := Fin (k*(k+1))
private abbrev Seat (k : ℕ) := Fin (k*(2*k-1))

private noncomputable def voters (k : ℕ) :
    (Person k ⊕ (Index k × Fin k)) ≃ Voter k :=
  Fintype.equivFinOfCardEq (by
    simp only [Person, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    cases k <;> simp <;> ring)

private noncomputable def seats (k : ℕ) :
    (Fin k ⊕ (Index k × Person k)) ≃ Seat k :=
  Fintype.equivFinOfCardEq (by
    simp only [Person, Index, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    cases k with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_eq_add_one, show 2*(k+1)-1 = 2*k+1 by omega, Nat.add_sub_cancel]
      ring)

variable {k : ℕ}

private noncomputable def ind (p : Person k) : Voter k := voters k (.inl p)
private noncomputable def bloc (j : Index k) : Finset (Voter k) :=
  univ.image fun x : Fin k => voters k (.inr (j,x))
private noncomputable def base (i : Fin k) : Seat k := seats k (.inl i)
private noncomputable def bridge (j : Index k) (p : Person k) : Seat k :=
  seats k (.inr (j,p))
private noncomputable def bases (k : ℕ) : Finset (Seat k) := univ.image (@base k)

private noncomputable def support (c : Seat k) : Finset (Voter k) :=
  Sum.elim (fun i => univ.image (fun b : Fin 2 => ind (k := k) (i,b)))
    (fun z : Index k × Person k => insert (ind z.2) (bloc z.1)) ((seats k).symm c)

private noncomputable def approval (k : ℕ) (v : Voter k) : Finset (Seat k) :=
  univ.filter fun c => v ∈ support (k := k) c

private lemma mem (v : Voter k) (c : Seat k) : c ∈ approval k v ↔ v ∈ support c := by
  simp [approval]

private lemma base_support (i : Fin k) :
    support (base i) = univ.image (fun b : Fin 2 => ind (k := k) (i,b)) := by
  simp [support, base]

private lemma bridge_support (j : Index k) (p : Person k) :
    support (bridge j p) = insert (ind p) (bloc j) := by
  simp [support, bridge]

private lemma ind_inj : Function.Injective (@ind k) := by
  intro p q h
  exact Sum.inl.inj ((voters k).injective h)

private lemma base_inj : Function.Injective (@base k) := by
  intro p q h
  exact Sum.inl.inj ((seats k).injective h)

private lemma size (k : ℕ) : (bases k).card = k := by
  rw [bases, card_image_of_injective _ base_inj, card_univ, Fintype.card_fin]

private lemma outside (j : Index k) (p : Person k) : bridge j p ∉ bases k := by
  intro h
  obtain ⟨i,_,e⟩ := mem_image.mp h
  have : (Sum.inl i : Fin k ⊕ (Index k × Person k)) = Sum.inr (j,p) :=
    (seats k).injective e
  cases this

private lemma bloc_size (j : Index k) : (bloc j).card = k := by
  have inj : Function.Injective (fun x : Fin k => voters k (.inr (j,x))) := by
    intro a b h
    exact congrArg Prod.snd (Sum.inr.inj ((voters k).injective h))
  rw [bloc, card_image_of_injective _ inj, card_univ, Fintype.card_fin]

private lemma separate (j : Index k) (p : Person k) : ind p ∉ bloc j := by
  intro h
  obtain ⟨x,_,e⟩ := mem_image.mp h
  have : (Sum.inr (j,x) : Person k ⊕ (Index k × Fin k)) = Sum.inl p :=
    (voters k).injective e
  cases this

private lemma same_bloc {j l : Index k} {v : Voter k} (h : v ∈ bloc j) (g : v ∈ bloc l) :
    j = l := by
  obtain ⟨x,_,a⟩ := mem_image.mp h
  obtain ⟨y,_,b⟩ := mem_image.mp g
  exact congrArg Prod.fst (Sum.inr.inj ((voters k).injective (a.trans b.symm)))

private lemma own (p : Person k) : base p.1 ∈ approval k (ind p) := by
  rw [mem, base_support]
  exact mem_image.mpr ⟨p.2,mem_univ _,rfl⟩

private lemma individual {c : Seat k} {p : Person k} (h : c ∈ approval k (ind p)) :
    c = base p.1 ∨ ∃ j : Index k, c = bridge j p := by
  rw [mem] at h
  obtain ⟨z,rfl⟩ := (seats k).surjective c
  rcases z with i | ⟨j,q⟩
  · change ind p ∈ support (base i) at h
    rw [base_support] at h
    obtain ⟨b,_,e⟩ := mem_image.mp h
    have eq : (i,b) = p := ind_inj e
    subst p
    exact Or.inl rfl
  · change ind p ∈ support (bridge j q) at h
    rw [bridge_support, mem_insert] at h
    have eq : p = q := ind_inj (h.resolve_right (separate j p))
    subst q
    exact Or.inr ⟨j,rfl⟩

private lemma group_member {j : Index k} {v : Voter k} {c : Seat k} (h : v ∈ bloc j)
    (a : c ∈ approval k v) : ∃ p : Person k, c = bridge j p := by
  rw [mem] at a
  obtain ⟨z,rfl⟩ := (seats k).surjective c
  rcases z with i | ⟨l,p⟩
  · change v ∈ support (base i) at a
    rw [base_support] at a
    obtain ⟨b,_,rfl⟩ := mem_image.mp a
    exact (separate j (i,b) h).elim
  · change v ∈ support (bridge l p) at a
    rw [bridge_support, mem_insert] at a
    have w : v ∈ bloc l := a.resolve_left (fun e => separate j p (e ▸ h))
    have eq := same_bloc h w
    subst l
    exact ⟨p,rfl⟩

private lemma support_bound (hk : 3 ≤ k) (c : Seat k) :
    (support c).card ≤ k+1 ∧ ∃ p : Person k, ind p ∈ support c := by
  obtain ⟨z,rfl⟩ := (seats k).surjective c
  rcases z with i | ⟨j,p⟩
  · change (support (base i)).card ≤ k+1 ∧ ∃ p : Person k, ind p ∈ support (base i)
    refine ⟨?_,(i,0),(mem _ _).mp (own (k := k) (i,0))⟩
    rw [base_support]
    exact card_image_le.trans (by rw [card_univ, Fintype.card_fin]; omega)
  · change (support (bridge j p)).card ≤ k+1 ∧ ∃ q : Person k, ind q ∈ support (bridge j p)
    rw [bridge_support]
    exact ⟨(card_insert_le _ _).trans (by rw [bloc_size] <;> exact le_rfl),p,mem_insert_self ..⟩

private lemma prefixes (hk : 3 ≤ k) (U : Finset (Seat k)) (sub : U ⊆ bases k) :
    is_ejr_committee (approval k) U.card U := by
  refine ⟨rfl,?_⟩
  intro r hr G gc
  obtain ⟨c,hc⟩ := card_pos.mp (hr.trans gc.2)
  obtain ⟨cap,p,hp⟩ := support_bound hk c
  have gu : G ⊆ support c :=
    fun v h => (mem v c).mp ((mem_filter.mp hc).2 v h)
  have gs := (card_le_card gu).trans cap
  have us := (card_le_card sub).trans (size k).le
  have big : r * (k*(k+1)) ≤ G.card * U.card := gc.1
  have pos : 0 < k * (k+1) := Nat.mul_pos (by omega) (by omega)
  have lb : k*(k+1) ≤ G.card * U.card := by
    exact (by simpa only [one_mul] using Nat.mul_le_mul_right (k*(k+1)) hr :
      k*(k+1) ≤ r*(k*(k+1))).trans big
  have eqr : r = 1 := by
    by_contra ne
    have h := Nat.mul_lt_mul_of_pos_right (show 1 < r by omega) pos
    have ub := Nat.mul_le_mul gs us
    rw [Nat.mul_comm (k+1) k] at ub
    rw [one_mul] at h
    exact (not_le_of_gt h) (big.trans ub)
  have equ : U.card = k := by
    by_contra ne
    have h := Nat.mul_lt_mul_of_pos_left (show U.card < k by omega) (show 0 < k+1 by omega)
    have hh := Nat.mul_le_mul_right U.card gs
    rw [Nat.mul_comm (k+1) k] at h
    exact (not_le_of_gt h) (lb.trans hh)
  have eqg : G.card = k+1 := by
    by_contra ne
    have h := Nat.mul_lt_mul_of_pos_right (show G.card < k+1 by omega) (show 0 < k by omega)
    rw [equ] at lb
    rw [Nat.mul_comm (k+1) k] at h
    exact (not_le_of_gt h) lb
  have ug := eq_of_subset_of_card_le gu (cap.trans eqg.ge)
  have uu := eq_of_subset_of_card_le sub ((size k).le.trans equ.ge)
  rw [eqr,ug,uu]
  exact ⟨ind p,hp,card_pos.mpr ⟨base p.1,mem_inter.mpr
    ⟨own p,mem_image.mpr ⟨p.1,mem_univ _,rfl⟩⟩⟩⟩

private noncomputable def links (U : Finset (Seat k)) : Finset (Index k × Person k) :=
  univ.filter fun z => bridge z.1 z.2 ∈ U

private lemma link_count (U : Finset (Seat k)) :
    (links U).card ≤ (U \ bases k).card := by
  apply card_le_card_of_injOn (fun z : Index k × Person k => bridge z.1 z.2)
  · intro z hz
    exact mem_sdiff.mpr ⟨(mem_filter.mp hz).2,outside _ _⟩
  · intro z _ y _ e
    exact Sum.inr.inj ((seats k).injective e)

private lemma link_mem {U : Finset (Seat k)} {j : Index k} {p : Person k}
    (h : bridge j p ∈ U) : (j,p) ∈ links U :=
  mem_filter.mpr ⟨mem_univ _,h⟩

private lemma represented {U : Finset (Seat k)} {j : Index k} {v : Voter k}
    (h : v ∈ bloc j) (good : 1 ≤ (approval k v ∩ U).card) :
    j ∈ (links U).image Prod.fst := by
  obtain ⟨c,hc⟩ := card_pos.mp good
  obtain ⟨a,b⟩ := mem_inter.mp hc
  obtain ⟨p,rfl⟩ := group_member h a
  exact mem_image.mpr ⟨(j,p),link_mem b,rfl⟩

private lemma next_size (hk : 3 ≤ k) (U : Finset (Seat k)) (sz : U.card = k+1)
    (jr : ∀ G, is_ejr_cohesive_group (approval k) (k+1) 1 G →
      ∃ i ∈ G, 1 ≤ (approval k i ∩ U).card) : (U ∩ bases k).card ≤ 2 := by
  let p : Person k := (⟨0,by omega⟩,0)
  have all : (univ : Finset (Index k)) ⊆ (links U).image Prod.fst := by
    intro j _
    have coh : is_ejr_cohesive_group (approval k) (k+1) 1 (bloc j) := by
      constructor
      · rw [bloc_size, one_mul] <;> exact le_rfl
      · apply card_pos.mpr
        refine ⟨bridge j p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        intro v hv
        rw [mem, bridge_support]
        exact mem_insert_of_mem hv
    obtain ⟨v,hv,h⟩ := jr _ coh
    exact represented hv h
  have low := (card_le_card all).trans (card_image_le.trans (link_count U))
  rw [card_univ, Fintype.card_fin] at low
  have eq := card_sdiff_add_card_inter U (bases k)
  omega

private noncomputable def missing (U : Finset (Seat k)) : Finset (Fin k) :=
  univ.filter fun i => base i ∉ U

private lemma missing_count (U : Finset (Seat k)) (sz : U.card = k) :
    (missing U).card = (U \ bases k).card := by
  have eq : (missing U).image base = bases k \ U := by
    ext c
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_univ _,rfl⟩,(mem_filter.mp hi).2⟩
    · intro h
      obtain ⟨a,b⟩ := mem_sdiff.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  rw [← card_image_of_injective _ base_inj, eq]
  have a := card_sdiff_add_card_inter (bases k) U
  have b := card_sdiff_add_card_inter U (bases k)
  rw [inter_comm, size] at a
  omega

private lemma isolated (hk : 3 ≤ k) (U : Finset (Seat k)) (sz : U.card = k)
    (ne : U ≠ bases k)
    (jr : ∀ G, is_ejr_cohesive_group (approval k) k 1 G →
      ∃ i ∈ G, 1 ≤ (approval k i ∩ U).card) : (U ∩ bases k).card ≤ 1 := by
  have eq := card_sdiff_add_card_inter U (bases k)
  by_contra! big
  have few : ((links U).image Prod.fst).card < (univ : Finset (Index k)).card := by
    have h : ((links U).image Prod.fst).card ≤ (U \ bases k).card :=
      card_image_le.trans (link_count U)
    rw [card_univ,Fintype.card_fin]
    omega
  obtain ⟨j,_,miss⟩ := exists_mem_notMem_of_card_lt_card few
  have all : (missing U ×ˢ (univ : Finset (Fin 2))) ⊆ (links U).image Prod.snd := by
    intro p hp
    have absent : base p.1 ∉ U := (mem_filter.mp (mem_product.mp hp).1).2
    let G := insert (ind p) (bloc j)
    have coh : is_ejr_cohesive_group (approval k) k 1 G := by
      constructor
      · have gs : G.card = k+1 := by
          rw [show G = insert (ind p) (bloc j) by rfl,
            card_insert_of_notMem (separate j p),bloc_size]
        rw [gs,one_mul,Nat.mul_comm k (k+1)] <;> exact le_rfl
      · apply card_pos.mpr
        refine ⟨bridge j p,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
        intro v hv
        rw [mem,bridge_support]
        exact hv
    obtain ⟨v,hv,h⟩ := jr G coh
    rcases mem_insert.mp hv with e | g
    · subst v
      obtain ⟨c,hc⟩ := card_pos.mp h
      obtain ⟨a,b⟩ := mem_inter.mp hc
      rcases individual a with e | ⟨l,e⟩
      · subst c
        exact (absent b).elim
      · subst c
        exact mem_image.mpr ⟨(l,p),link_mem b,rfl⟩
    · exact (miss (represented g h)).elim
  have low := (card_le_card all).trans (card_image_le.trans (link_count U))
  rw [card_product,card_univ,Fintype.card_fin,missing_count U sz] at low
  have full : (U ∩ bases k).card = k := by omega
  have a := eq_of_subset_of_card_le inter_subset_left (sz.le.trans full.ge :
    U.card ≤ (U ∩ bases k).card)
  have b := eq_of_subset_of_card_le inter_subset_right ((size k).le.trans full.ge :
    (bases k).card ≤ (U ∩ bases k).card)
  exact ne (a.symm.trans b)

end EJRIsolated

theorem ejr_large_revision (k : ℕ) (hk : 3 ≤ k) :
    ∃ (A : Fin (k*(k+1)) → Finset (Fin (k*(2*k-1)))) (B : Finset (Fin (k*(2*k-1)))),
      B.card = k ∧ (∀ U ⊆ B, is_ejr_committee A U.card U) ∧
      (∀ U : Finset (Fin (k*(2*k-1))), U.card = k → U ≠ B →
        (∀ G, is_ejr_cohesive_group A k 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ U).card) →
        (U ∩ B).card ≤ 1) ∧
      ∀ V : Finset (Fin (k*(2*k-1))), V.card = k+1 →
        (∀ G, is_ejr_cohesive_group A (k+1) 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ V).card) →
        (V ∩ B).card ≤ 2 := by
  exact ⟨EJRIsolated.approval k,EJRIsolated.bases k,EJRIsolated.size k,
    EJRIsolated.prefixes hk,EJRIsolated.isolated hk,EJRIsolated.next_size hk⟩
