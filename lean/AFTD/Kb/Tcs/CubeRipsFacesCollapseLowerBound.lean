import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.FiniteFaceCollapseRestrictToVertices
import AFTD.Kb.Tcs.CubeRipsAntipodalMatchingExists
import AFTD.Kb.Tcs.C

/-!
# cube_rips_faces_collapse_lower_bound

Topic: combinatorics   Node: dcfea768c09e

Provenance: helper lemma. step towards shukla_hypercube_rips_collapsibility

If the Vietoris-Rips complex cube_rips_faces n r reduces to the empty family via elementary d-collapses, then 2^r ≤ d.
-/

namespace CubeMatchingObstruction

private theorem obstruction {n r d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (p : A → Bool → Fin n → Bool)
    (far : ∀ a, r < hammingDist (p a false) (p a true))
    (near : ∀ a b, a ≠ b → ∀ x y, hammingDist (p a x) (p b y) ≤ r)
    (restrict : ∀ W : Finset (Fin n → Bool), Relation.ReflTransGen (finite_face_elementary_collapse d)
      ((cube_rips_faces n r).filter (fun F => F ⊆ W)) ∅) : Fintype.card A ≤ d := by
  classical
  let W := Finset.univ.image (fun z : A × Bool => p z.1 z.2)
  let L := (cube_rips_faces n r).filter (fun F => F ⊆ W)
  have hL (F : Finset (Fin n → Bool)) : F ∈ L ↔
      F ⊆ W ∧ ∀ x ∈ F, ∀ y ∈ F, hammingDist x y ≤ r := by
    simp [L,cube_rips_faces,and_comm]
  have hne : L ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨∅,(hL ∅).mpr (by simp)⟩
  obtain ⟨_, ⟨σ,hσ,hcard,⟨τ,hτ,hστ,hmax⟩,_⟩, _⟩ :=
    (Relation.ReflTransGen.cases_head (restrict W)).resolve_left hne
  have hp (a : A) (x : Bool) : p a x ∈ W := Finset.mem_image.mpr ⟨(a,x),Finset.mem_univ _,rfl⟩
  have hits (a : A) : ∃ b, p a b ∈ σ := by
    by_contra! hm
    have hext (b : Bool) : insert (p a b) σ ∈ L := by
      apply (hL _).mpr
      have hc := (hL σ).mp hσ
      have hg (x) (hx : x ∈ σ) : hammingDist (p a b) x ≤ r := by
        obtain ⟨⟨a',b'⟩,_,rfl⟩ := Finset.mem_image.mp (hc.1 hx)
        apply near a a' _ b b'
        rintro rfl
        exact hm b' hx
      refine ⟨Finset.insert_subset (hp a b) hc.1, ?_⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hx <;> rcases Finset.mem_insert.mp hy with rfl | hy
      · simp
      · exact hg _ hy
      · rw [hammingDist_comm]
        exact hg _ hx
      · exact hc.2 _ hx _ hy
    have ht (b : Bool) : p a b ∈ τ := hmax _ (hext b) (Finset.subset_insert _ _) (Finset.mem_insert_self ..)
    exact (Nat.not_le_of_lt (far a)) (((hL τ).mp hτ).2 _ (ht false) _ (ht true))
  choose b hb using hits
  let f (a : A) : σ := ⟨p a (b a),hb a⟩
  have inj : Function.Injective f := by
    intro a c eq
    by_contra hn
    have he : p a (b a) = p c (b c) := congrArg Subtype.val eq
    have hh := near a c hn (!(b a)) (b c)
    rw [← he] at hh
    cases ha : b a <;> simp [ha,hammingDist_comm] at hh <;> exact (Nat.not_le_of_lt (far a)) (by simpa [hammingDist_comm] using hh)
  exact (by simpa using Fintype.card_le_of_injective f inj : Fintype.card A ≤ σ.card).trans hcard

end CubeMatchingObstruction

/-- Lower bound on the collapsibility dimension of the hypercube Vietoris-Rips complex. -/
theorem cube_rips_faces_collapse_lower_bound (n r : ℕ) (hr : 1 ≤ r) (hn : r < n) (d : ℕ) :
    Relation.ReflTransGen (finite_face_elementary_collapse d) (cube_rips_faces n r) ∅ → 2 ^ r ≤ d := by
  classical
  intro hc
  obtain ⟨p,far,near⟩ := cube_rips_antipodal_matching_exists hn
  have h := CubeMatchingObstruction.obstruction (r := r) (d := d) p far near
  have hdown : ∀ F ∈ cube_rips_faces n r, ∀ G, G ⊆ F → G ∈ cube_rips_faces n r := by
    intro F hF G hGF
    simp only [cube_rips_faces, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hF ⊢
    exact fun x hx y hy => hF x (hGF hx) y (hGF hy)
  simpa using h (fun W => finite_face_collapse_restrict_to_vertices d _ W hdown hc)
