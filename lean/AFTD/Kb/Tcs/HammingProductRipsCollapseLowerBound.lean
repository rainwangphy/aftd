import AFTD.Prelude
import AFTD.Kb.Tcs.HammingProductRipsFaces
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeRipsAntipodalMatchingExists
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.C

/-!
# hamming_product_rips_collapse_lower_bound

Topic: combinatorics   Node: 5e7ff11f74e7

Provenance: helper lemma. Helper for OP-2853, transporting the binary matching obstruction.

For r<n and a finite alphabet of at least two symbols at each coordinate, any d-collapse of the product Hamming Rips face family at scale r has 2^r≤d.
-/

namespace GenericMatchingLower

theorem obstruction {V A : Type} [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
    (R : V → V → Prop) [DecidableRel R] (href : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x)
    (d : ℕ) (p : A → Bool → V)
    (far : ∀ a, ¬ R (p a false) (p a true))
    (near : ∀ a b, a ≠ b → ∀ x y, R (p a x) (p b y))
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d)
      ((Finset.univ : Finset V).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, R x y)) ∅) :
    Fintype.card A ≤ d := by
  classical
  let K := (Finset.univ : Finset V).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, R x y)
  have hK (F : Finset V) : F ∈ K ↔ ∀ x ∈ F, ∀ y ∈ F, R x y := by simp [K]
  have hdown : ∀ F ∈ K, ∀ G, G ⊆ F → G ∈ K := by
    intro F hF G hGF
    apply (hK G).mpr
    exact fun x hx y hy => (hK F).mp hF x (hGF hx) y (hGF hy)
  let W := Finset.univ.image (fun z : A × Bool => p z.1 z.2)
  let L := K.filter (fun F => F ⊆ W)
  have hL (F : Finset V) : F ∈ L ↔ F ⊆ W ∧ ∀ x ∈ F, ∀ y ∈ F, R x y := by
    simp [L,hK,and_comm]
  have hne : L ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨∅,(hL ∅).mpr (by simp)⟩
  have hrestrict := finite_face_collapse_restrict_to_vertices d K W hdown hc
  obtain ⟨_, ⟨σ,hσ,hcard,⟨τ,hτ,hστ,hmax⟩,_⟩, _⟩ :=
    (Relation.ReflTransGen.cases_head hrestrict).resolve_left hne
  have hp (a : A) (x : Bool) : p a x ∈ W := Finset.mem_image.mpr ⟨(a,x),Finset.mem_univ _,rfl⟩
  have hits (a : A) : ∃ b, p a b ∈ σ := by
    by_contra! hm
    have hext (b : Bool) : insert (p a b) σ ∈ L := by
      apply (hL _).mpr
      have hc := (hL σ).mp hσ
      have hg (x) (hx : x ∈ σ) : R (p a b) x := by
        obtain ⟨⟨a',b'⟩,_,rfl⟩ := Finset.mem_image.mp (hc.1 hx)
        apply near a a' _ b b'
        rintro rfl
        exact hm b' hx
      refine ⟨Finset.insert_subset (hp a b) hc.1, ?_⟩
      intro x hx y hy
      by_cases ex : x = p a b
      · subst x
        by_cases ey : y = p a b
        · subst y
          exact href _
        · exact hg y ((Finset.mem_insert.mp hy).resolve_left ey)
      · have hxσ := (Finset.mem_insert.mp hx).resolve_left ex
        by_cases ey : y = p a b
        · subst y
          exact hsym _ _ (hg x hxσ)
        · exact hc.2 _ hxσ _ ((Finset.mem_insert.mp hy).resolve_left ey)
    have ht (b : Bool) : p a b ∈ τ := hmax _ (hext b) (Finset.subset_insert _ _) (Finset.mem_insert_self ..)
    exact far a (((hL τ).mp hτ).2 _ (ht false) _ (ht true))
  choose b hb using hits
  let f (a : A) : σ := ⟨p a (b a),hb a⟩
  have inj : Function.Injective f := by
    intro a c eq
    by_contra hn
    have he : p a (b a) = p c (b c) := congrArg Subtype.val eq
    have hh := near a c hn (!(b a)) (b c)
    rw [← he] at hh
    cases ha : b a
    · simp only [ha, Bool.not_false] at hh
      exact far a (hsym _ _ hh)
    · simp only [ha, Bool.not_true] at hh
      exact far a hh
  exact (by simpa using Fintype.card_le_of_injective f inj : Fintype.card A ≤ σ.card).trans hcard

end GenericMatchingLower


namespace ProductBinaryEmbedding

def embed {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i)
    (x : Fin n → Bool) : (i : Fin n) → Fin (q i) := fun i =>
  if x i then ⟨1, by have := hq i; omega⟩ else ⟨0, by have := hq i; omega⟩

lemma coordinate_inj {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (i : Fin n) :
    Function.Injective (fun b : Bool => if b then (⟨1, by have := hq i; omega⟩ : Fin (q i)) else ⟨0, by have := hq i; omega⟩) := by
  intro a b h
  cases a <;> cases b <;> simp_all [Fin.ext_iff]

lemma dist_embed {n : ℕ} (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (x y : Fin n → Bool) :
    hammingDist (embed q hq x) (embed q hq y) = hammingDist x y := by
  unfold hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (coordinate_inj q hq i).ne_iff

theorem product_rips_collapse_lower_bound (n r d : ℕ) (q : Fin n → ℕ)
    (hq : ∀ i, 2 ≤ q i) (hr : r < n)
    (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q r) ∅) :
    2^r ≤ d := by
  classical
  obtain ⟨p,hfar,hnear⟩ := cube_rips_antipodal_matching_exists hr
  let R (x y : (i : Fin n) → Fin (q i)) := hammingDist x y ≤ r
  have href : ∀ x, R x x := by intro x; simp [R]
  have hsym : ∀ x y, R x y → R y x := by intro x y h; simpa [R,hammingDist_comm] using h
  have far : ∀ a, ¬ R (embed q hq (p a false)) (embed q hq (p a true)) := by
    intro a
    dsimp [R]
    rw [dist_embed]
    exact Nat.not_le_of_gt (hfar a)
  have near : ∀ a b, a ≠ b → ∀ x y, R (embed q hq (p a x)) (embed q hq (p b y)) := by
    intro a b hab x y
    dsimp [R]
    rw [dist_embed]
    exact hnear a b hab x y
  have hh := GenericMatchingLower.obstruction R href hsym d (fun a b => embed q hq (p a b)) far near
    (by simpa [R,hamming_product_rips_faces] using hc)
  simpa using hh

end ProductBinaryEmbedding

theorem hamming_product_rips_collapse_lower_bound (n r d : ℕ) (q : Fin n → ℕ) (hq : ∀ i, 2 ≤ q i) (hr : r < n) (hc : Relation.ReflTransGen (finite_face_elementary_collapse d) (hamming_product_rips_faces q r) ∅) : 2^r ≤ d := by
  exact ProductBinaryEmbedding.product_rips_collapse_lower_bound n r d q hq hr hc
