import AFTD.Prelude
import AFTD.Kb.Tcs.OseOneStrongChordDistanceIdentity
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_unit_step_one_strong_line_or_clique

Topic: algorithms   Node: 05705617a496

Provenance: helper lemma. Related work: arXiv:2611.08546, sections 2, 3 and 6; OP-1304. Unweighted graph metric restriction.

In an integer-valued metric in which each ordered pair of distinct points has a first unit geodesic step, each one-strongly Euclidean subset embeds isometrically in the real line or all its distinct points are at distance one.
-/

namespace OSEGraph

variable {X : Type*} [MetricSpace X] {U : Set X}
private theorem unit_step_constraint (hU : IsOneStronglyEuclidean U)
    (hint : ∀ a b : X, ∃ n : ℕ, dist a b = n)
    (hstep : ∀ a b : X, a ≠ b → ∃ x, dist a x = 1 ∧ dist a b = 1 + dist b x)
    (a b c : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (ht₁ : dist c b < dist c a + dist a b)
    (ht₂ : dist c a < dist c b + dist a b)
    (ht₃ : dist a b < dist c a + dist c b) :
    (dist c b)^2 = (dist c a)^2 + (dist a b)^2 - dist a b := by
  have hab : a ≠ b := by rintro rfl; simp at ht₁
  obtain ⟨x,hax,hseg⟩ := hstep a b hab
  have hidentity :
      (dist c b)^2 = (dist c a)^2+(dist a b)^2+
        dist a b*((dist c x)^2-(dist c a)^2-1) := by
    by_cases hxb : b = x
    · subst x
      rw [hax]; ring
    · have he := ose_one_strong_chord_distance_identity hU x c a b x (Or.inl hc) (Or.inl ha)
        (Or.inl hb) (Or.inr rfl) (hax.symm ▸ zero_lt_one) (dist_pos.mpr hxb) (hax.symm ▸ hseg)
      rw [hax,show dist b x = dist a b - 1 by linarith] at he
      linear_combination he
  have hlow := dist_triangle c x a
  have hhigh := dist_triangle c a x
  rw [dist_comm x a,hax] at hlow
  rw [hax] at hhigh
  obtain ⟨m,hm⟩ := hint c a
  obtain ⟨n,hn⟩ := hint c x
  have hdiff : dist c x = dist c a ∨ dist c x = dist c a + 1 ∨ dist c x + 1 = dist c a := by
    rw [hm,hn] at hlow hhigh ⊢
    have hm' : m ≤ n+1 := by exact_mod_cast hlow
    have hn' : n ≤ m+1 := by exact_mod_cast hhigh
    rcases (show n=m ∨ n=m+1 ∨ n+1=m by omega) with e|e|e
    · left; exact_mod_cast e
    · right; left; exact_mod_cast e
    · right; right; exact_mod_cast e
  rcases hdiff with e|e|e
  · rw [e] at hidentity
    linarith only [hidentity]
  · rw [e] at hidentity
    have hs := (sq_lt_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr ht₁
    nlinarith only [hidentity,hs]
  · have ex : dist c x = dist c a - 1 := by linarith only [e]
    rw [ex] at hidentity
    have hm' : |dist c a-dist a b| < dist c b :=
      abs_lt.mpr ⟨by linarith only [ht₃],by linarith only [ht₂]⟩
    have hs := (sq_lt_sq₀ (abs_nonneg _) dist_nonneg).mpr hm'
    rw [sq_abs] at hs
    nlinarith only [hidentity,hs]

private theorem unit_triangle (hU : IsOneStronglyEuclidean U)
    (hint : ∀ a b : X, ∃ n : ℕ, dist a b = n)
    (hstep : ∀ a b : X, a ≠ b → ∃ x, dist a x = 1 ∧ dist a b = 1 + dist b x)
    (a b c : X) (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U)
    (ht₁ : dist c b < dist c a + dist a b)
    (ht₂ : dist c a < dist c b + dist a b)
    (ht₃ : dist a b < dist c a + dist c b) : dist a b = 1 := by
  have h1 := unit_step_constraint hU hint hstep a b c ha hb hc ht₁ ht₂ ht₃
  have h2 := unit_step_constraint hU hint hstep a c b ha hc hb
  have h3 := unit_step_constraint hU hint hstep b a c hb ha hc
  have h4 := unit_step_constraint hU hint hstep b c a hb hc ha
  rw [dist_comm b c, dist_comm b a,dist_comm a c] at h2
  rw [dist_comm b a] at h3
  rw [dist_comm a c,dist_comm b c] at h4
  specialize h2 (by linarith) (by linarith) (by linarith)
  specialize h3 (by linarith) (by linarith) (by linarith)
  specialize h4 (by linarith) (by linarith) (by linarith)
  have e1 : dist c a = dist a b := by linarith only [h1,h2]
  have e2 : dist c b = dist a b := by linarith only [h3,h4]
  rw [e1,e2] at h1 ht₁
  nlinarith only [h1, ht₁, sq_nonneg (dist a b - 1)]

end OSEGraph

theorem ose_unit_step_one_strong_line_or_clique {X : Type*} [MetricSpace X]
    (hint : ∀ a b : X, ∃ n : ℕ, dist a b = n)
    (hstep : ∀ a b : X, a ≠ b → ∃ x, dist a x = 1 ∧ dist a b = 1 + dist b x)
    (U : Set X) (hU : IsOneStronglyEuclidean U) :
    (∃ f : U → ℝ, Isometry f) ∨ (∀ a ∈ U, ∀ b ∈ U, a ≠ b → dist a b = 1) := by
  classical
  by_cases hcl : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → dist a b = 1
  · exact Or.inr hcl
  push Not at hcl
  obtain ⟨a,ha,b,hb,hab,hn⟩ := hcl
  obtain ⟨H,_,_,_,g,hg⟩ := hU a
  let f (x : U) := g ⟨x.val,Or.inl x.property⟩
  let A : U := ⟨a,ha⟩
  let B : U := ⟨b,hb⟩
  have hd (x y : U) : dist (f x) (f y) = dist x.val y.val := hg.dist_eq _ _
  have hne : f A ≠ f B := dist_pos.mp (by rw [hd]; exact dist_pos.mpr hab)
  have hrep (u : U) : ∃ t : ℝ, AffineMap.lineMap (f A) (f B) t = f u := by
    apply mem_affineSpan_pair_iff_exists_lineMap_eq.mp
    have hcol : Collinear ℝ ({f A,f B,f u} : Set H) := by
      by_contra h
      have n1 : ¬ Wbtw ℝ (f u) (f A) (f B) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f u,f A,f B} by ext; simp; tauto]
        exact w.collinear)
      have n2 : ¬ Wbtw ℝ (f u) (f B) (f A) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f u,f B,f A} by ext; simp; tauto]
        exact w.collinear)
      have n3 : ¬ Wbtw ℝ (f A) (f u) (f B) := fun w => h (by
        rw [show ({f A,f B,f u} : Set H) = {f A,f u,f B} by ext; simp; tauto]
        exact w.collinear)
      have t1 := dist_lt_dist_add_dist_iff.mpr n1
      have t2 := dist_lt_dist_add_dist_iff.mpr n2
      have t3 := dist_lt_dist_add_dist_iff.mpr n3
      simp only [hd] at t1 t2 t3
      apply hn
      exact OSEGraph.unit_triangle hU hint hstep a b u ha hb u.property t1
        (by simpa only [dist_comm B.val A.val] using t2)
        (by simpa only [dist_comm A.val u.val] using t3)
    exact hcol.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hne
  choose t ht using hrep
  left
  refine ⟨fun u => t u * dist (f A) (f B), isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  have h := dist_lineMap_lineMap (f A) (f B) (t x) (t y)
  rw [ht,ht,hd] at h
  rw [Real.dist_eq, ←sub_mul,abs_mul,abs_of_nonneg (dist_nonneg : 0 ≤ dist (f A) (f B))]
  simpa only [Subtype.dist_eq,Real.dist_eq] using h.symm
