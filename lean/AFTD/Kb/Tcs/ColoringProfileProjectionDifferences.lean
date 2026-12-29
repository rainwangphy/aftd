import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_differences

Topic: information   Node: eab5b8c319e1

Provenance: helper lemma. OP-4256, IN-3233, toward coloring_profile_projection_adjacent and coloring_profile_nested_shared_optimum. Starting from arXiv:2612.27023 Theorem IV.13, arXiv:2612.29650 Theorem 11, and the OP-3937 vertex deletion method. Use finite differences of every order. Products and positive reciprocals of 1−zf preserve nonnegativity of all differences. Descend on the set of forbidden ordinary letters, factoring a ratio increment into a covariance times a reciprocal.

Let F be a finite family of rows on Fin n, let z be positive and let W be strictly positive on every set and satisfy ColoringProjection.Rec F z W. For any x,y and any finite list of letters, the iterated differences of the ratio at x and of the covariance at x,y are nonnegative on every set G. Here the difference at i maps a set function f to the function taking S to f(S) minus f(S with i erased), and the list acts by a right fold.
-/

namespace ColoringDiff
open ColoringProjection ColoringScan Finset
noncomputable section
variable {n : ℕ}
abbrev SetFn (n : ℕ) := Finset (Fin n) → ℝ
def diff (x : Fin n) (f : SetFn n) : SetFn n := fun U => f U - f (U.erase x)

def good : ℕ → SetFn n → Prop
  | 0, f => ∀ U, 0 ≤ f U
  | k+1, f => (∀ U, 0 ≤ f U) ∧ ∀ x, good k (diff x f)
def total (f : SetFn n) : Prop := ∀ k, good k f
variable {f g : SetFn n} {k : ℕ}

lemma good.const (k : ℕ) {a : ℝ} (ha : 0 ≤ a) : good k (fun _ : Finset (Fin n) => a) := by
  induction k generalizing a with
  | zero => exact fun _ => ha
  | succ k ih =>
    refine ⟨fun _ => ha,fun x => ?_⟩
    change good k (fun _ : Finset (Fin n) => a - a)
    rw [sub_self]
    exact ih le_rfl

lemma good.down (hf : good (k+1) f) : good k f := by
  induction k generalizing f with
  | zero => exact hf.1
  | succ k ih => exact ⟨hf.1,fun x => ih (hf.2 x)⟩

lemma good.clear (hf : good k f) (x : Fin n) : good k (fun U => f (U.erase x)) := by
  induction k generalizing f with
  | zero => exact fun _ => hf _
  | succ k ih =>
    refine ⟨fun _ => hf.1 _,fun y => ?_⟩
    have eq : diff y (fun U => f (U.erase x)) = fun U => diff y f (U.erase x) := by
      funext S
      simp only [diff,Finset.erase_right_comm]
    rw [eq]
    exact ih (hf.2 y)

lemma good.add (hf : good k f) (hg : good k g) : good k (fun U => f U + g U) := by
  induction k generalizing f g with
  | zero => exact fun U => add_nonneg (hf U) (hg U)
  | succ k ih =>
    refine ⟨fun U => add_nonneg (hf.1 U) (hg.1 U),fun x => ?_⟩
    have eq : diff x (fun U => f U + g U) = fun U => diff x f U + diff x g U := by
      funext U
      unfold diff
      ring
    rw [eq]
    exact ih (hf.2 x) (hg.2 x)

lemma good.mul (hf : good k f) (hg : good k g) : good k (fun U => f U * g U) := by
  induction k generalizing f g with
  | zero => exact fun U => mul_nonneg (hf U) (hg U)
  | succ k ih =>
    refine ⟨fun U => mul_nonneg (hf.1 U) (hg.1 U),fun x => ?_⟩
    have eq : diff x (fun U => f U * g U) = fun U =>
        diff x f U * g U + f (U.erase x) * diff x g U := by
      funext U
      unfold diff
      ring
    rw [eq]
    exact (ih (hf.2 x) hg.down).add (ih (hf.down.clear x) (hg.2 x))

lemma total.drop (hf : total f) (x) : total (diff x f) :=
  fun k => (hf (k+1)).2 x

lemma total.mul (hf : total f) (hg : total g) : total (fun U => f U * g U) :=
  fun k => (hf k).mul (hg k)

lemma total.add (hf : total f) (hg : total g) : total (fun U => f U + g U) :=
  fun k => (hf k).add (hg k)

lemma total.scale (hf : total f) {a : ℝ} (ha : 0 ≤ a) : total (fun U => a * f U) :=
  fun k => (good.const k ha).mul (hf k)

lemma total.inv (hf : total f) {z : ℝ} (zp : 0 ≤ z) (h : ∀ U, 0 < 1-z*f U) :
    total (fun U => (1-z*f U)⁻¹) := by
  let g := fun U => (1-z*f U)⁻¹
  intro k
  have nn : ∀ U, 0 ≤ g U := fun U => (inv_pos.mpr (h U)).le
  induction k with
  | zero => exact nn
  | succ k ih =>
    refine ⟨nn,fun x => ?_⟩
    have eq : diff x g = fun U => z * diff x f U * g U * g (U.erase x) := by
      funext U
      unfold diff g
      have h₁ := (h U).ne'
      have h₂ := (h (U.erase x)).ne'
      field_simp
      ring
    change good k (diff x g)
    rw [eq]
    exact (((hf.drop x).scale zp k).mul ih).mul (ih.clear x)

lemma total.restrict (hf : total f) (T : Finset (Fin n)) :
    total (fun U => f (U \ T)) ∧ total (fun U => f U - f (U \ T)) := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [sdiff_empty,sub_self]
    exact ⟨hf,fun k => good.const k le_rfl⟩
  | @insert x T _ ih =>
    have eq (U : Finset (Fin n)) : U \ insert x T = U.erase x \ T := by
      ext y
      simp only [mem_sdiff,mem_insert,mem_erase]
      tauto
    simp only [eq]
    refine ⟨fun k => (ih.1 k).clear x,?_⟩
    have a := ih.2.add (ih.1.drop x)
    simpa only [diff,sub_add_sub_cancel] using a

end
end ColoringDiff

namespace ColoringDiff
open ColoringProjection ColoringScan Finset
noncomputable section
variable {n : ℕ} {F : Finset (Finset (Fin n))} {W : SetFn n} {z : ℝ}

lemma total.flag (x : Fin n) : total (fun U : Finset (Fin n) => if x ∈ U then 1 else 0) := by
  let f : SetFn n := fun U => if x ∈ U then 1 else 0
  have nn : ∀ U, 0 ≤ f U := by intro U; unfold f; split <;> norm_num
  intro k
  induction k with
  | zero => exact nn
  | succ k ih =>
    refine ⟨nn,fun y => ?_⟩
    change good k (diff y f)
    by_cases h : x = y
    · subst y
      have eq : diff x f = f := by funext U; simp [f,diff]
      rw [eq]
      exact ih
    have eq : diff y f = fun _ => 0 := by funext U; simp [f,diff,h]
    rw [eq]
    exact good.const k le_rfl

lemma cov_of_ratio (pos : ∀ S, 0 < W S) (T : Finset (Fin n))
    (hr : ∀ y, total (fun S => ratio F W (S \ T) y)) (x y : Fin n) :
    total (fun S => covar F W (S \ T) x y) := by
  by_cases h : y ∈ N F x
  · simp only [covar,if_pos h,sub_zero]
    exact (hr x).mul (hr y)
  have eq (S : Finset (Fin n)) : (S \ T) \ N F x = (S \ N F x) \ T := by
    ext i
    simp only [mem_sdiff]
    tauto
  simp only [covFactor pos _ h,eq]
  exact (hr x).mul ((hr y).restrict (N F x)).2

lemma total_ratio (zp : 0 < z) (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (T : Finset (Fin n)) (y : Fin n) : total (fun S => ratio F W (S \ T) y) := by
  have bound (U : Finset (Fin n)) : U.card ≤ n := by simpa using U.card_le_univ
  revert y
  refine Finset.strongDownwardInductionOn T ?_ (bound T)
  intro T ih _ y
  · intro k
    have nn : ∀ S : Finset (Fin n), 0 ≤ ratio F W (S \ T) y :=
      fun _ => (covRatioPos _ pos _ _).le
    cases k with
    | zero => exact nn
    | succ k =>
      refine ⟨nn,fun x => ?_⟩
      have ee (S : Finset (Fin n)) : S.erase x \ T = S \ insert x T := by
        ext i
        simp only [mem_sdiff,mem_erase,mem_insert]
        tauto
      by_cases hx : x ∈ T
      · have eq : diff x (fun S => ratio F W (S \ T) y) = fun _ => 0 := by
          funext S
          simp only [diff,ee,insert_eq_of_mem hx,sub_self]
        rw [eq]
        exact good.const k le_rfl
      have hr := ih (bound (insert x T)) (ssubset_insert hx)
      have no (S : Finset (Fin n)) : x ∉ S \ insert x T := by simp
      have hd := (hr x).inv zp.le (fun S => covDenPos r pos (no S))
      have eq : diff x (fun S => ratio F W (S \ T) y) = fun S =>
          (if x ∈ S then (1:ℝ) else 0) * (z * covar F W (S \ insert x T) x y *
            (1-z*ratio F W (S \ insert x T) x)⁻¹) := by
        funext S
        by_cases h : x ∈ S
        · have ident : insert x (S \ insert x T) = S \ T := by
            ext i
            by_cases e : i = x
            · subst i; simp [h,hx]
            simp [e]
          simp only [diff,ee,if_pos h,one_mul,← div_eq_mul_inv]
          rw [eq_div_iff (covDenPos r pos (no S)).ne',mul_comm]
          have a := covIncrease r pos (no S) y
          rwa [ident] at a
        simp [diff,h]
      rw [eq]
      exact ((total.flag x).mul (((cov_of_ratio pos _ hr x y).scale zp.le).mul hd)) k

end
end ColoringDiff

open ColoringProjection Finset in
theorem coloring_profile_projection_differences {n : ℕ} {F : Finset (Finset (Fin n))}
    {W : Finset (Fin n) → ℝ} {z : ℝ} (zp : 0 < z)
    (r : Rec F z W) (pos : ∀ S, 0 < W S)
    (L : List (Fin n)) (G : Finset (Fin n)) (x y : Fin n) :
    let Δ := fun (i : Fin n) (f : Finset (Fin n) → ℝ) S => f S - f (S.erase i)
    0 ≤ (L.foldr Δ (fun U => ratio F W U x)) G ∧
    0 ≤ (L.foldr Δ (fun U => covar F W U x y)) G := by
  intro Δ
  have h (l : List (Fin n)) (f : Finset (Fin n) → ℝ) (hf : ColoringDiff.total f) :
      ColoringDiff.total (l.foldr Δ f) := by
    induction l with
    | nil => exact hf
    | cons a l ih => exact ih.drop a
  have hr := ColoringDiff.total_ratio zp r pos ∅
  have hc := ColoringDiff.cov_of_ratio pos ∅ hr x y
  simp only [sdiff_empty] at hr hc
  exact ⟨h L _ (hr x) 0 G,h L _ hc 0 G⟩
