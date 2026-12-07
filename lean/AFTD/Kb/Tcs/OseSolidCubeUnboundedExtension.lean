import AFTD.Prelude
import AFTD.Kb.Tcs.OseTerminalProfileMetric
import AFTD.Kb.Tcs.OseBooleanCubeEdgeExtensionLowerBound
import AFTD.Kb.Tcs.IsOneStronglyEuclidean

/-!
# ose_solid_cube_unbounded_extension

Topic: algorithms   Node: a0185b55b999

Provenance: original. Related work: OP-1304. Related work: arXiv:2611.08546, sections 1 and 6, and previously checked AFTD cube results.

For every positive natural m, put n=m^4. There exist a metric space X in Type, a map f from the closed Euclidean box OSESolid.box n to X, and a map g from the words Fin n → Bool to X. Their two ranges have union Set.univ. The map f is an isometry, and its range is one-strongly Euclidean in X. For every real D and every F from X to EuclideanSpace ℝ (Fin n), if F(f(u)) equals the vector u.val for every point u of the box and dist(F(x),F(y)) ≤ D*dist(x,y) for every x,y in X, then (m:ℝ)/2 ≤ D.
-/

namespace OSESolid
abbrev box (n : ℕ) := {x : EuclideanSpace ℝ (Fin n) // ∀ i, 0≤x i ∧ x i≤1}
noncomputable def corner {n : ℕ} (x : Fin n → Bool) : box n :=
  ⟨WithLp.toLp 2 (fun i => if x i then (1:ℝ) else 0),fun i => by dsimp; split <;> norm_num⟩

private theorem sqdiff {n : ℕ} (u : box n) (x : Fin n → Bool) (i : Fin n) :
    |dist (corner x).val u.val ^ 2 -
      dist (corner (Function.update x i (!(x i)))).val u.val ^ 2| ≤ 1 := by
  classical
  simp only [EuclideanSpace.dist_sq_eq,←Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single i]
  · change |dist (if x i then (1:ℝ) else 0) (u.val i)^2 -
        dist (if Function.update x i (!(x i)) i then (1:ℝ) else 0) (u.val i)^2| ≤ 1
    have hu := u.property i
    cases e : x i <;> simp [e,Real.dist_eq,sq_abs,abs_le] <;> constructor <;> nlinarith
  · intro j _ hj
    change dist (if x j then (1:ℝ) else 0) (u.val j)^2 -
        dist (if Function.update x i (!(x i)) j then (1:ℝ) else 0) (u.val j)^2 = 0
    simp [Function.update_of_ne hj]
  · simp

private theorem radial {E : Type} [NormedAddCommGroup E] (x y : E) (r : ℝ) :
    dist (WithLp.toLp 2 (x,r) : WithLp 2 (E × ℝ)) (WithLp.toLp 2 (y,0))^2 =
      dist x y^2+r^2 := by
  rw [WithLp.prod_dist_eq_of_L2,Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq,sq_abs]

end OSESolid

theorem ose_solid_cube_unbounded_extension (m : ℕ) (hm : 0 < m) :
    let n := m^4
    ∃ (X : Type) (_ : MetricSpace X) (f : OSESolid.box n → X) (g : (Fin n → Bool) → X),
      Set.range f ∪ Set.range g = Set.univ ∧ Isometry f ∧ IsOneStronglyEuclidean (Set.range f) ∧
      ∀ (D : ℝ) (F : X → EuclideanSpace ℝ (Fin n)), (∀ u, F (f u)=u.val) →
        (∀ x y, dist (F x) (F y) ≤ D*dist x y) → (m:ℝ)/2 ≤ D := by
  classical
  intro n
  let E := EuclideanSpace ℝ (Fin n)
  let a (u : OSESolid.box n) : WithLp 2 (E × ℝ) := WithLp.toLp 2 (u.val,0)
  let r := (m:ℝ)/2
  let b (x : Fin n → Bool) : WithLp 2 (E × ℝ) := WithLp.toLp 2 ((OSESolid.corner x).val,r)
  obtain ⟨X,M,f,g,hcover,hstrong,hterms,hcross,hprofile⟩ := ose_terminal_profile_metric _ _ _ a b
  have hmr : (0:ℝ) < m := by exact_mod_cast hm
  have hr : 0<r := by dsimp [r]; positivity
  have hs (x : Fin n → Bool) (u : OSESolid.box n) :
      dist (b x) (a u)^2 = dist (OSESolid.corner x).val u.val^2+r^2 :=
    OSESolid.radial _ _ _
  have hmin (x : Fin n → Bool) (u : OSESolid.box n) : r ≤ dist (b x) (a u) := by
    nlinarith [hs x u,sq_nonneg (dist (OSESolid.corner x).val u.val),
      (dist_nonneg : 0≤dist (b x) (a u))]
  have hnear (x : Fin n → Bool) : dist (g x) (f (OSESolid.corner x)) = r := by
    rw [dist_comm,hcross,dist_comm]
    have h := hs x (OSESolid.corner x)
    exact (sq_eq_sq₀ dist_nonneg hr.le).mp (by simpa using h)
  have hedge (x : Fin n → Bool) (i : Fin n) :
      dist (g x) (g (Function.update x i (!(x i)))) ≤ (m:ℝ)⁻¹ := by
    apply hprofile _ _ _ (by positivity)
    intro u
    let y := Function.update x i (!(x i))
    let A := dist (b x) (a u)
    let B := dist (b y) (a u)
    have hprod : |A-B| *(A+B) ≤ 1 := by
      have h := OSESolid.sqdiff u x i
      have h' : A^2-B^2 = dist (OSESolid.corner x).val u.val^2 -
          dist (OSESolid.corner y).val u.val^2 := by dsimp [A,B]; linarith [hs x u,hs y u]
      calc _ = |A^2-B^2| := by rw [←abs_of_nonneg (by dsimp [A,B]; positivity : 0≤A+B),←abs_mul]; congr 1; ring
           _ ≤ _ := by rw [h']; exact h
    have hsum : (m:ℝ)≤ A+B := by
      have hx := hmin x u
      have hy := hmin y u
      dsimp only [A,B,r] at *
      linarith
    change |A-B| ≤ (m:ℝ)⁻¹
    rw [←one_div,le_div_iff₀ hmr]
    exact (mul_le_mul_of_nonneg_left hsum (abs_nonneg _)).trans hprod
  refine ⟨X,M,f,g,hcover,isometry_iff_dist_eq.mpr ?_,hstrong,?_⟩
  · intro u v
    rw [hterms,WithLp.prod_dist_eq_of_L2]
    change Real.sqrt (dist u.val v.val^2+dist (0:ℝ) 0^2)=dist u.val v.val
    simp [Real.sqrt_sq dist_nonneg]
  · intro D F hfix hLip
    let x₀ : Fin n → Bool := fun _ => false
    have hD : 0≤D := by
      have h := hLip (g x₀) (f (OSESolid.corner x₀))
      rw [hnear] at h
      exact nonneg_of_mul_nonneg_left (dist_nonneg.trans h) hr
    have h := ose_boolean_cube_edge_extension_lower_bound n r (m:ℝ)⁻¹ D hD hr.le (by positivity)
      (fun x => F (g x))
      (fun x => by have h := hLip (g x) (f (OSESolid.corner x)); rw [hnear,hfix] at h; exact h)
      (fun x i => (hLip _ _).trans (mul_le_mul_of_nonneg_left (hedge x i) hD))
    have hsq : Real.sqrt (n:ℝ)=(m:ℝ)^2 := by
      dsimp [n]; push_cast; rw [show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
    rw [hsq] at h
    have hid : 2*r+(m:ℝ)⁻¹*(m:ℝ)^2 = 2*(m:ℝ) := by dsimp [r]; field_simp; ring
    rw [hid] at h
    nlinarith [le_of_mul_le_mul_right (show (m:ℝ)*m ≤ (2*D)*m by nlinarith) hmr]
