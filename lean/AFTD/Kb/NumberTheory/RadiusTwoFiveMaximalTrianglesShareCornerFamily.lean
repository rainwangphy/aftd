import AFTD.Prelude
import AFTD.Kb.NumberTheory.SharpPrimeDeficitTriangleHasCornerOffsetFamily
import AFTD.Kb.NumberTheory.CornerOppositeOffsetFamily
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# radius_two_five_maximal_triangles_share_corner_family

Topic: elementary_number_theory   Node: 6c243d2f6a5a

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

In the radius-two square, a five-point set without an antipodal pair, each of whose points belongs to a triangle of doubled area thirteen, lies in a single reflected corner family.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

private def two_corner_signs (i : Fin 8) : ℤ×ℤ :=
  (if i.val < 4 then 1 else -1,if i.val%4 < 2 then 1 else -1)

private def two_corner_sites (e f : ℤ) : Finset (ℤ×ℤ) :=
  {(2*e,2*f),(-2*e,f),(-2*e,-f),(e,-2*f),(-e,-2*f)}

private def two_corner_triangle (i : Fin 8) : Finset (ℤ×ℤ) :=
  let (e,f) := two_corner_signs i
  let u : ℤ := if i.val%2 = 0 then 1 else -1
  {(2*e,2*f),(-2*e,u*f),(-u*e,-2*f)}

private theorem two_corner_sites_iff (e f : ℤ) (p : ℤ×ℤ) :
    p ∈ two_corner_sites e f ↔ corner_opposite_offset_family 2 3 e f p := by
  rcases p with ⟨x,y⟩
  simp only [two_corner_sites,Finset.mem_insert,Finset.mem_singleton,corner_opposite_offset_family,Prod.mk.injEq]
  norm_num
  omega

private theorem two_corner_maximizing_triangles :
    ∀ e ∈ ({1,-1}:Finset ℤ),∀ f ∈ ({1,-1}:Finset ℤ),
    ∀ p ∈ two_corner_sites e f, ∀ a ∈ two_corner_sites e f, ∀ b ∈ two_corner_sites e f,
    |(a.1-p.1)*(b.2-p.2)-(a.2-p.2)*(b.1-p.1)| = 13 → ∃ t : Fin 8, {p,a,b} = two_corner_triangle t := by
  decide

private theorem two_corner_triangle_labels :
    (∀ i : Fin 8,(two_corner_triangle i).card = 3 ∧
        (two_corner_signs i).1 ∈ ({1,-1}:Finset ℤ) ∧ (two_corner_signs i).2 ∈ ({1,-1}:Finset ℤ) ∧
        two_corner_triangle i ⊆ two_corner_sites (two_corner_signs i).1 (two_corner_signs i).2) ∧
    (∀ i j : Fin 8,((two_corner_triangle i)∩(two_corner_triangle j)).Nonempty →
        (∀ p ∈ two_corner_triangle i ∪ two_corner_triangle j,-p ∉ two_corner_triangle i ∪ two_corner_triangle j) →
        two_corner_signs i = two_corner_signs j) := by
  decide

theorem radius_two_five_maximal_triangles_share_corner_family (S : Finset (ℤ×ℤ)) (size : S.card = 5)
    (no : ∀ p ∈ S,-p ∉ S) (box : ∀ p ∈ S,p ∈ int_box_two 2)
    (sharp : ∀ p ∈ S,∃ a ∈ S,∃ b ∈ S,|(a.1-p.1)*(b.2-p.2)-(a.2-p.2)*(b.1-p.1)| = 13) :
    ∃ e f : ℤ,(e = 1 ∨ e = -1) ∧ (f = 1 ∨ f = -1) ∧ ∀ p ∈ S,corner_opposite_offset_family 2 3 e f p := by
  have classify (p) (hp : p ∈ S) : ∃ i : Fin 8,p ∈ two_corner_triangle i ∧ two_corner_triangle i⊆S := by
    obtain ⟨a,ha,b,hb,ar⟩ := sharp p hp
    obtain ⟨e,f,he,hf,P,A,B⟩ := sharp_prime_deficit_triangle_has_corner_offset_family 2 3 (by decide) (by decide)
      (by decide) p a b (box _ hp) (box _ ha) (box _ hb) (by norm_num;exact ar)
    obtain ⟨i,ei⟩ := two_corner_maximizing_triangles e (by simpa using he) f (by simpa using hf)
      p ((two_corner_sites_iff ..).mpr P) a ((two_corner_sites_iff ..).mpr A) b ((two_corner_sites_iff ..).mpr B) ar
    refine ⟨i,ei ▸ Finset.mem_insert_self p _,?_⟩
    rw [←ei]
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact hp
    · exact ha
    · exact hb
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨i,_,sub⟩ := classify p hp
  obtain ⟨ci,he,hf,_⟩ := two_corner_triangle_labels.1 i
  refine ⟨_,_,by simpa using he,by simpa using hf,?_⟩
  intro v hv
  obtain ⟨j,mem,sj⟩ := classify v hv
  obtain ⟨cj,_,_,belongs⟩ := two_corner_triangle_labels.1 j
  have su := Finset.union_subset sub sj
  have num := Finset.card_union_add_card_inter (two_corner_triangle i) (two_corner_triangle j)
  have max := Finset.card_le_card su
  have eq := two_corner_triangle_labels.2 i j (Finset.card_pos.mp (by omega)) (fun z hz hneg => no z (su hz) (su hneg))
  rw [eq]
  exact (two_corner_sites_iff ..).mp (belongs mem)
