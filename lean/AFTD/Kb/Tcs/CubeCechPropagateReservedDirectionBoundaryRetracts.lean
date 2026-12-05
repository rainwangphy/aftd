import AFTD.Prelude
import AFTD.Kb.Tcs.CubeLocalizedResetSeparatesDistinctSubcubes
import AFTD.Kb.Tcs.FiniteFaceIndependentBoundaryRetracts
import AFTD.Kb.Tcs.CubeLocalizedProjectionHammingNonexpansive
import AFTD.Kb.Tcs.CubeCechFaces
import AFTD.Kb.Tcs.HammingBall
import AFTD.Kb.Tcs.G

/-!
# cube_cech_propagate_reserved_direction_boundary_retracts

Topic: combinatorics   Node: 640ace60f305

Provenance: helper lemma. Ambient propagation step for OP-2862, motivated by arXiv:2309.06222, Question 8.8.

At any fixed scale, a family of t independent boundary retracts on r vertices of the binary m-cube propagates to every binary n-cube with n at least m and m positive, provided r exceeds half the critical cube and every detecting map changes only one common reserved coordinate. The propagated multiplicity is t times 2 to the power n minus m times the binomial coefficient n minus one choose m minus one.
-/

open Finset
namespace CubeBoundaryLabels
theorem subcubes {n m : ℕ} (hm : 0 < m) (hn : m ≤ n) (d : Fin m) :
    ∃ (e : Fin ((n-1).choose (m-1)) → (Fin m ↪ Fin n))
      (base : Fin ((n-1).choose (m-1)) → Fin (2^(n-m)) → Fin n → Fin 2),
      (∀ i j, e i d = e j d) ∧
      (∀ i j, i ≠ j → Set.range (e i) ≠ Set.range (e j)) ∧
      (∀ i p q, p ≠ q → ∃ k, k ∉ Set.range (e i) ∧ base i p k ≠ base i q k) := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let Ss := ((univ : Finset (Fin n)).erase z).powersetCard (m-1)
  have hcount : Fintype.card ↥Ss = (n-1).choose (m-1) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  let pick := (Fintype.equivFinOfCardEq hcount).symm
  let S (i) : Finset (Fin n) := (pick i).1
  have hS i : S i ⊆ univ.erase z ∧ (S i).card = m-1 := mem_powersetCard.mp (pick i).2
  have hz i : z ∉ S i := fun h => (mem_erase.mp ((hS i).1 h)).1 rfl
  let T i := insert z (S i)
  have hT i : Fintype.card ↥(T i) = m := by
    rw [Fintype.card_coe, card_insert_of_notMem (hz i), (hS i).2]
    omega
  let g i := (Fintype.equivFinOfCardEq (hT i)).symm
  let zz i : T i := ⟨z, mem_insert_self _ _⟩
  let q i := (Equiv.swap d ((g i).symm (zz i))).trans (g i)
  let e i : Fin m ↪ Fin n := (q i).toEmbedding.trans (Function.Embedding.subtype _)
  have he i : Set.range (e i) = (T i : Set (Fin n)) := by
    ext k
    constructor
    · rintro ⟨x,rfl⟩
      exact (q i x).2
    · intro hk
      use (q i).symm ⟨k,hk⟩
      change ((q i ((q i).symm ⟨k,hk⟩) : T i) : Fin n) = k
      simp
  have hd i : e i d = z := by
    change ((g i ((Equiv.swap d ((g i).symm (zz i))) d) : T i) : Fin n) = z
    simp [zz]
  let B i := {k : Fin n // k ∉ T i} → Fin 2
  have hB i : Fintype.card (B i) = 2^(n-m) := by
    simp only [B, Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl, hT]
  let b i := (Fintype.equivFinOfCardEq (hB i)).symm
  let base i (p : Fin (2^(n-m))) (k : Fin n) : Fin 2 :=
    if hk : k ∉ T i then b i p ⟨k,hk⟩ else 0
  refine ⟨e, base, fun i j => (hd i).trans (hd j).symm, ?_, ?_⟩
  · intro i j hij hr
    rw [he, he] at hr
    have hT' : T i = T j := Finset.coe_injective hr
    have hS' := congrArg (fun u : Finset (Fin n) => u.erase z) hT'
    have hh : S i = S j := by simpa [T, hz] using hS'
    exact hij (pick.injective (Subtype.ext hh))
  · intro i p r hne
    have hneq : b i p ≠ b i r := fun hh => hne ((b i).injective hh)
    obtain ⟨k, hk⟩ : ∃ k, b i p k ≠ b i r k := by
      by_contra! h; exact hneq (funext h)
    refine ⟨k.1, ?_, ?_⟩
    · rw [he]; exact k.2
    · simpa [base,k.2] using hk

end CubeBoundaryLabels

open Finset
namespace CubeBoundaryLift
open CubeLocalizedIn1582
variable {m n : ℕ}
theorem embed_at (e : Fin m ↪ Fin n) (b : Fin n → Fin 2) (u : Fin m → Fin 2) (i : Fin m) :
    embed e b u (e i) = u i := by
  classical
  have h : ∃ j, e j = e i := ⟨i,rfl⟩
  simp only [embed, dif_pos h, e.injective (Classical.choose_spec h)]
theorem embed_out (e : Fin m ↪ Fin n) (b : Fin n → Fin 2) (u : Fin m → Fin 2)
    (j : Fin n) (hj : j ∉ Set.range e) : embed e b u j = b j := by
  classical
  exact dif_neg hj
theorem leftInv (e : Fin m ↪ Fin n) (d : Fin m) (b : Fin n → Fin 2) :
    Function.LeftInverse (proj e d b) (embed e b) := by
  intro x
  have h : ¬ outside e b (embed e b x) := by
    rintro ⟨j,hj,hne⟩; exact hne (embed_out e b x j hj)
  funext i
  simp [CubeLocalizedIn1582.proj,h,embed_at]
theorem embed_lip (e : Fin m ↪ Fin n) (b : Fin n → Fin 2) (x y : Fin m → Fin 2) :
    hammingDist (embed e b x) (embed e b y) ≤ hammingDist x y := by
  classical
  unfold hammingDist
  rw [← card_image_of_injective _ e.injective]
  apply card_le_card
  intro j hj
  have hne := (mem_filter.mp hj).2
  by_cases h : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := h
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _, by simpa only [embed_at] using hne⟩,rfl⟩
  · rw [embed_out e b x j h, embed_out e b y j h] at hne
    exact (hne rfl).elim

theorem face_image {s : ℕ} (f : (Fin n → Fin 2) → (Fin m → Fin 2))
    (hf : ∀ x y, hammingDist (f x) (f y) ≤ hammingDist x y)
    (F : Finset (Fin n → Fin 2)) (hF : F ∈ cube_cech_faces n s) :
    F.image f ∈ cube_cech_faces m s := by
  simp only [cube_cech_faces, mem_filter, mem_powerset, subset_univ, true_and] at hF ⊢
  obtain ⟨u,v,hd,hsub⟩ := hF
  refine ⟨f u,f v,(hf _ _).trans hd, ?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
  have h := hsub hw
  simp only [mem_union,hamming_ball,mem_filter,mem_univ,true_and] at h ⊢
  exact h.imp (le_trans (hf _ _)) (le_trans (hf _ _))

theorem lift_proper {s : ℕ} (e : Fin m ↪ Fin n) (b : Fin n → Fin 2) (d : Fin m)
    (D : Finset (Fin m → Fin 2)) (hD : ∀ F ⊂ D, F ∈ cube_cech_faces m s)
    (F : Finset (Fin n → Fin 2)) (hF : F ⊂ D.image (embed e b)) :
    F ∈ cube_cech_faces n s := by
  let p := proj e d b
  let E := embed e b
  have hp : Function.LeftInverse p E := leftInv e d b
  have hf (x) (hx : x ∈ F) : p x ∈ D ∧ E (p x) = x := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (Finset.ssubset_iff_subset_ne.mp hF |>.1 hx)
    change p (E y) ∈ D ∧ E (p (E y)) = E y
    rw [hp y]
    exact ⟨hy,rfl⟩
  have hsub : F.image p ⊆ D := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (hf y hy).1
  have hcard := card_lt_card hF
  rw [card_image_of_injective _ hp.injective] at hcard
  have hpr : F.image p ⊂ D := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    have hh := (card_image_le : (F.image p).card ≤ F.card).trans_lt hcard
    exact fun he => (ne_of_lt hh) (congrArg Finset.card he)
  have hh := face_image E (embed_lip e b) _ (hD _ hpr)
  have heq : (F.image p).image E = F := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩; rwa [(hf z hz).2]
    · intro hx; exact ⟨p x,⟨x,hx,rfl⟩,(hf x hx).2⟩
  rwa [heq] at hh

end CubeBoundaryLift
open CubeBoundaryLift Finset CubeLocalizedIn1582

theorem cube_cech_propagate_reserved_direction_boundary_retracts {m n s t r : ℕ} (hm : 0 < m) (hn : m ≤ n) (d : Fin m)
    (D : Fin t → Finset (Fin m → Fin 2)) (f : Fin t → (Fin m → Fin 2) → (Fin m → Fin 2))
    (hsize : 2^(m-1) < r)
    (hD : ∀ i, (D i).card = r ∧
      (∀ F ⊂ D i, F ∈ cube_cech_faces m s) ∧
      (∀ x, f i x ∈ D i) ∧ (∀ x ∈ D i, f i x = x) ∧
      (∀ F ∈ cube_cech_faces m s, F.image (f i) ⊂ D i) ∧
      (∀ j, j ≠ i → (D j).image (f i) ⊂ D i) ∧
      (∀ x k, k ≠ d → f i x k = x k)) :
    finite_face_independent_boundary_retracts (cube_cech_faces n s)
      (t * 2^(n-m) * (n-1).choose (m-1)) r := by
  classical
  obtain ⟨e,b,hrange,horient,hbase⟩ := CubeBoundaryLabels.subcubes hm hn d
  let I := Fin ((n-1).choose (m-1)) × Fin (2^(n-m)) × Fin t
  have hc : Fintype.card I = t * 2^(n-m) * (n-1).choose (m-1) := by
    simp [I, mul_comm, mul_left_comm, mul_assoc]
  let q := (Fintype.equivFinOfCardEq hc).symm
  let E (i : I) := embed (e i.1) (b i.1 i.2.1)
  let P (i : I) := proj (e i.1) d (b i.1 i.2.1)
  let M (i : I) := (D i.2.2).image (E i)
  let p (i : I) (x : Fin n → Fin 2) := E i (f i.2.2 (P i x))
  have hleft i : Function.LeftInverse (P i) (E i) := leftInv _ _ _
  have him (i : I) (F : Finset (Fin n → Fin 2)) :
      F.image (p i) = ((F.image (P i)).image (f i.2.2)).image (E i) := by
    simp only [image_image, p, Function.comp_def]
  refine ⟨fun i => M (q i), fun i => p (q i), ?_⟩
  intro a
  let i := q a
  change (M i).card = r ∧ _
  obtain ⟨hcard,hproper,hinto,hfix,hface,hsep,hother⟩ := hD i.2.2
  refine ⟨?_, lift_proper (e i.1) (b i.1 i.2.1) d _ hproper, ?_, ?_, ?_, ?_⟩
  · change ((D i.2.2).image (E i)).card = r
    rw [card_image_of_injective _ (hleft i).injective, hcard]
  · intro x
    exact mem_image.mpr ⟨_,hinto _,rfl⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    change E i (f i.2.2 (P i (E i y))) = E i y
    rw [hleft i y, hfix y hy]
  · intro F hF
    change F.image (p i) ⊂ (D i.2.2).image (E i)
    rw [him, image_ssubset_image (hleft i).injective]
    exact hface _ (face_image _ (cube_localized_projection_hamming_nonexpansive _ _ _) F hF)
  · intro a' hneq
    let j := q a'
    have hij : j ≠ i := fun he => hneq (q.injective he)
    change (M j).image (p i) ⊂ (D i.2.2).image (E i)
    rw [him, image_ssubset_image (hleft i).injective]
    by_cases he : i.1 = j.1 ∧ i.2.1 = j.2.1
    · have hE : E j = E i := by simp only [E,he.1,he.2]
      have hji : j.2.2 ≠ i.2.2 := fun he' => hij (Prod.ext he.1.symm (Prod.ext he.2.symm he'))
      have hid : (M j).image (P i) = D j.2.2 := by
        simp only [M, hE, image_image]
        have hid' : P i ∘ E i = id := funext (hleft i)
        simp [hid']
      rw [hid]
      exact hsep _ hji
    · have hdiff : Set.range (e i.1) ≠ Set.range (e j.1) ∨
          (e i.1 = e j.1 ∧ ∃ k, k ∉ Set.range (e i.1) ∧ b i.1 i.2.1 k ≠ b j.1 j.2.1 k) := by
        by_cases ho : i.1 = j.1
        · right
          have hb := hbase i.1 i.2.1 j.2.1 (fun he' => he ⟨ho,he'⟩)
          simpa only [← ho] using And.intro (rfl : e i.1 = e i.1) hb
        · exact Or.inl (horient _ _ ho)
      have hs := cube_localized_reset_separates_distinct_subcubes
        (e i.1) (e j.1) d (b i.1 i.2.1) (b j.1 j.2.1) (hrange _ _) hdiff
        (D i.2.2) (f i.2.2) (by rw [hcard]; exact hsize) hinto hother
      simp only [M, image_image, Function.comp_def]
      exact Finset.ssubset_of_subset_of_ssubset (image_subset_image (subset_univ _)) hs
