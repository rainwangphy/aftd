import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteGeneratorIncidenceChainCollapse
import AFTD.Kb.Tcs.FiniteFaceElementaryCollapse
import AFTD.Kb.Tcs.G

/-!
# finite_flag_collapse_of_close_skew_bound

Topic: combinatorics   Node: 925238a3f67e

Provenance: helper lemma. Helper for OP-2853, using finite_generator_incidence_chain_collapse.

For a finite vertex set with a reflexive symmetric relation R, the flag face family collapses using faces of size at most d if every close-skew system of vertex pairs has at most d pairs: its first vertices are pairwise related, each pair is unrelated, and each earlier first vertex is related to every later second vertex.
-/

namespace GenericFlagTransfer

variable {V : Type} [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]

def faces : Finset (Finset V) :=
  (Finset.univ : Finset V).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, R x y)

def facets : Finset (Finset V) :=
  (faces R).filter (fun F => ∀ x : V, x ∉ F → insert x F ∉ faces R)

lemma mem_faces (F : Finset V) : F ∈ faces R ↔ ∀ x ∈ F, ∀ y ∈ F, R x y := by
  simp [faces]

lemma insert_face (href : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x)
    (F : Finset V) (hF : F ∈ faces R) (x : V) (hx : ∀ y ∈ F, R x y) :
    insert x F ∈ faces R := by
  rw [mem_faces] at hF ⊢
  intro a ha b hb
  by_cases ea : a = x
  · subst a
    by_cases eb : b = x
    · subst b
      exact href x
    · have hbF := (Finset.mem_insert.mp hb).resolve_left eb
      exact hx b hbF
  · have haF := (Finset.mem_insert.mp ha).resolve_left ea
    by_cases eb : b = x
    · subst b
      exact hsym _ _ (hx a haF)
    · have hbF := (Finset.mem_insert.mp hb).resolve_left eb
      exact hF a haF b hbF

lemma exists_facet (F : Finset V) (hF : F ∈ faces R) :
    ∃ G ∈ facets R, F ⊆ G := by
  classical
  let S := (faces R).filter (F ⊆ ·)
  have hs : S.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨hF,Finset.Subset.rfl⟩⟩
  obtain ⟨G,hG,hmax⟩ := Finset.exists_max_image S Finset.card hs
  have hGF : F ⊆ G := (Finset.mem_filter.mp hG).2
  have hface : G ∈ faces R := (Finset.mem_filter.mp hG).1
  refine ⟨G, Finset.mem_filter.mpr ⟨hface, ?_⟩, hGF⟩
  intro x hx hxG
  have hi : insert x G ∈ S := Finset.mem_filter.mpr ⟨hxG, hGF.trans (Finset.subset_insert _ _)⟩
  have hm := hmax (insert x G) hi
  have hc := Finset.card_insert_of_notMem hx
  omega

lemma faces_generated : faces R =
    ((Finset.univ : Finset V).powerset.filter (fun F => ∃ G ∈ facets R, F ⊆ G)) := by
  classical
  ext F
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
  constructor
  · exact exists_facet R F
  · rintro ⟨G,hG,hFG⟩
    have hGface := (Finset.mem_filter.mp hG).1
    rw [mem_faces] at hGface ⊢
    exact fun x hx y hy => hGface x (hFG hx) y (hFG hy)

theorem collapse_of_close_skew_bound
    (href : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x) (d : ℕ)
    (hb : ∀ (t : ℕ) (x y : Fin t → V),
      (∀ i j, R (x i) (x j)) → (∀ i, ¬ R (x i) (y i)) →
      (∀ i j, i < j → R (x i) (y j)) → t ≤ d) :
    Relation.ReflTransGen (finite_face_elementary_collapse d) (faces R) ∅ := by
  classical
  rw [faces_generated]
  apply finite_generator_incidence_chain_collapse (facets R) d
  intro t x g hg hdiag hcross
  have hw : ∀ i : Fin t, ∃ y ∈ g i.castSucc, ¬ R (x i) y := by
    intro i
    have hfac := hg i.castSucc
    have hGface := (Finset.mem_filter.mp hfac).1
    have hmax := (Finset.mem_filter.mp hfac).2 (x i) (hdiag i)
    by_contra hno
    push_neg at hno
    exact hmax (insert_face R href hsym _ hGface _ hno)
  choose y hy hfar using hw
  apply hb t x y
  · intro i j
    have hi := hcross i (Fin.last t) i.isLt
    have hj := hcross j (Fin.last t) j.isLt
    have hfac := hg (Fin.last t)
    have hF := (Finset.mem_filter.mp hfac).1
    exact (mem_faces R _).mp hF _ hi _ hj
  · exact hfar
  · intro i j hij
    have hi := hcross i j.castSucc (by simpa using hij)
    have hfac := hg j.castSucc
    have hF := (Finset.mem_filter.mp hfac).1
    exact (mem_faces R _).mp hF _ hi _ (hy j)

end GenericFlagTransfer

open scoped Classical in
theorem finite_flag_collapse_of_close_skew_bound {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R] (href : ∀ x, R x x) (hsym : ∀ x y, R x y → R y x) (d : ℕ) (hb : ∀ (t : ℕ) (x y : Fin t → V), (∀ i j, R (x i) (x j)) → (∀ i, ¬ R (x i) (y i)) → (∀ i j, i < j → R (x i) (y j)) → t ≤ d) : Relation.ReflTransGen (finite_face_elementary_collapse d) ((Finset.univ : Finset V).powerset.filter (fun F => ∀ x ∈ F, ∀ y ∈ F, R x y)) ∅ := by
  exact GenericFlagTransfer.collapse_of_close_skew_bound R href hsym d hb
