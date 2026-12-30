import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionQuadraticPrices
import AFTD.Kb.Tcs.ColoringProfileProjectionTest
import AFTD.Kb.Tcs.ColoringProfileProjectionMatching
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionDeficit

/-!
# coloring_profile_projection_prices_gap

Topic: information   Node: 76178dc22608

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and ordered blocks. See the recurrence in arXiv:2612.27023 and the bounded-size Theorem 11 in arXiv:2612.29650. New argument recorded in state/campaigns/color3473/Projection.md.

With ColoringPriceGap.z = 1/80, ColoringPriceGap.L = 55467/1404560 and ColoringPriceGap.E = 380448153/11236480000 put s=4z. All three parameters are positive and s+L<1. For every nondecreasing triple a,b,c of nonnegative integer multiples of z, E+a≤(1−s+a)((1−s+b)((1−s+c)(L+c)−c+b)−b+a). Equality holds at the triple z,z,z. Both (1−s+z)((1−s)²L+z)−z and (1−s+z)²((1−s)L+z)−z are strictly less than E. Yet ColoringKernel.certificate for the constant size bound s on Fin 4 at query index 0 and parameters z,E,L fails.
-/

namespace ColoringPriceGap
noncomputable section
open ColoringKernel Finset ColoringDiff
variable {m : ℕ}

def asks (f : Family m → ℝ) (C : Family m) :=
  ∑ B, if (C ∩ B).card = 1 then f B else 0

lemma half (f : Family m → ℝ) (pos : ∀ B, 0 ≤ f B) (A B : Finset (Fin m)) (ne : A ≠ B) :
    asks f {A} + asks f {B} + asks f {A,B} ≤ 2 * ∑ C, f C := by
  rw [asks,asks,asks,← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun C _ => ?_
  have one (x : Finset (Fin m)) : ({x} ∩ C).card = if x ∈ C then 1 else 0 := by
    by_cases e : x ∈ C
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr e),card_singleton,if_pos e]
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_singleton_left.mpr e),card_empty,if_neg e]
  have two : ({A,B} ∩ C).card = (if A ∈ C then 1 else 0) + (if B ∈ C then 1 else 0) := by
    by_cases a : A ∈ C
    · have e : {A,B} ∩ C = insert A ({B} ∩ C) := by
        ext U
        simp only [mem_insert,mem_inter,mem_singleton]
        grind
      rw [e,card_insert_of_notMem (by simp [ne]),one,if_pos a,Nat.add_comm]
    have e : {A,B} ∩ C = {B} ∩ C := by
      ext U
      simp only [mem_insert,mem_inter,mem_singleton]
      grind
    rw [e,one,if_neg a,zero_add]
  rw [one,one,two]
  by_cases a : A ∈ C <;> by_cases b : B ∈ C <;> simp [a,b] <;> linarith [pos C]

def bump (P : SetFn m) (U : Finset (Fin m)) (x : ℝ) : SetFn m :=
  fun T => P T + (-x) * remVal U P T

def plus (q : SetFn m) (U : Finset (Fin m)) (x : ℝ) : SetFn m :=
  fun T => q T + if T = U then x else 0

lemma step {P q : SetFn m} (r : matching q P) (U : Finset (Fin m)) (x : ℝ)
    (ne : U.Nonempty) : matching (plus q U x) (bump P U x) := match_shift r U ne x

lemma through_plus (q : SetFn m) (U : Finset (Fin m)) (x : ℝ) (i : Fin m) :
    through (plus q U x) i = through q i + if i ∈ U then x else 0 := by
  have e : (if i ∈ U then x else 0) =
      ∑ T : Finset (Fin m), if T = U then (if i ∈ U then x else 0) else 0 := by simp
  rw [e,through,through,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases p : T = U <;> simp [plus,p] <;> split <;> simp

def z : ℝ := 1/80
def L : ℝ := 55467/1404560
def E : ℝ := 380448153/11236480000
def X : Finset (Fin 4) := {1}
def Y : Finset (Fin 4) := {0,2,3}
def K (T : Finset (Fin 4)) : ℕ :=
  (if T = X then 2 else 0) + (if T = {2} then 3 else 0) +
  (if T = {3} then 3 else 0) + (if T = {0,1} then 2 else 0) +
  (if T = Y then 1 else 0)

def m0 : SetFn 4 := fun _ => 0
def mk (a : SetFn 4 → Finset (Fin 4) → ℝ → SetFn 4) (b : SetFn 4) :=
  a (a (a (a (a b X (2*z)) {2} (3*z)) {3} (3*z)) {0,1} (2*z)) Y z

lemma q_eq : nominal K z = mk plus m0 := by
  funext U
  simp only [nominal,K,mk,plus,m0,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
    Nat.cast_one,Nat.cast_ofNat,add_mul,ite_mul,zero_mul,one_mul]
  ring

lemma q_size (i : Fin 4) : through (nominal K z) i = if i = 0 then 3*z else 4*z := by
  rw [q_eq]
  have base : through m0 i = 0 := by simp [through,m0]
  simp only [mk,through_plus,base]
  fin_cases i <;> norm_num [X,Y,z,Fin.ext_iff]

def V : SetFn 4 := bump (mk bump (fun _ => 1)) {0} (1-L-3*z)
lemma recV : matching (virtualMass K z L 0) V := by
  have b : matching m0 (fun _ => 1) := ⟨rfl,fun T i hi => by simp [m0]⟩
  have r : matching (mk plus m0) (mk bump (fun _ => 1)) := by
    unfold mk
    exact step (step (step (step (step b _ _ (by simp [X])) _ _ (by simp)) _ _
      (by simp)) _ _ (by simp)) _ _ (by simp [Y])
  have e : virtualMass K z L 0 = plus (mk plus m0) {0} (1-L-3*z) := by
    unfold virtualMass
    rw [q_size,if_pos rfl,q_eq]
    rfl
  rw [e]
  exact step r _ _ (by simp)

lemma vals :
    let a := 1-2*z
    let b := 1-3*z
    let d := L+3*z
    V univ = a*b^2*d-z*a-2*z*b^2 ∧
    reward V univ {X} = b^2*d-z ∧ reward V univ {Y} = a ∧
    reward V univ {X,Y} = 1 := by
  have c1 : ({X} : Family 4).biUnion id = X := by simp
  have c2 : ({Y} : Family 4).biUnion id = Y := by simp
  have c3 : ({X,Y} : Family 4).biUnion id = univ := by
    simp only [biUnion_insert,singleton_biUnion,id_eq]
    decide
  have nx : X.Nonempty := by simp [X]
  have ny : Y.Nonempty := by simp [Y]
  have z1 : (univ : Finset (Fin 4)) \ X = Y := by decide
  have z2 : (univ : Finset (Fin 4)) \ Y = X := by decide
  simp only [reward,c1,c2,c3,nx,ny,univ_nonempty,↓reduceIte,remVal,
    subset_univ,z1,z2,sdiff_self]
  norm_num (config := {decide := true}) [V,mk,bump,remVal,X,Y,z,L] <;> ring

lemma fail : ¬ priced K z E V univ := by
  rintro ⟨f,pos,cost,bill⟩
  have hx : available K {X} := by unfold available; decide
  have hy : available K {Y} := by unfold available; decide
  have hxy : available K {X,Y} := by unfold available; decide
  have a : reward V univ {X} ≤ asks f {X} := by simpa [asks] using bill _ hx
  have b : reward V univ {Y} ≤ asks f {Y} := by simpa [asks] using bill _ hy
  have ne : X ≠ Y := by decide
  have c : reward V univ {X,Y} * (1-z) ≤ asks f {X,Y} := by
    simpa [asks,ne] using bill _ hxy
  have g := le_trans (add_le_add (add_le_add a b) c) (half f pos X Y ne)
  obtain ⟨v,vx,vy,vxy⟩ := vals
  rw [v] at cost
  rw [vx,vy,vxy] at g
  norm_num [z,E,L] at cost g
  linarith only [cost,g]

lemma unit (x : ℝ) (g : ColoringHigh.grid z x) :
    0 ≤ x*(x-z) := by
  obtain ⟨n,rfl⟩ := g
  by_cases a : n = 0
  · simp [a]
  have b : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  exact mul_nonneg (by unfold z; positivity) (by unfold z; linarith)

lemma contact {a b c : ℝ} (ga : ColoringHigh.grid z a) (gb : ColoringHigh.grid z b)
    (gc : ColoringHigh.grid z c) (ab : a ≤ b) (bc : b ≤ c) :
    E+a ≤ (1-4*z+a)*((1-4*z+b)*((1-4*z+c)*(L+c)-c+b)-b+a) := by
  let y := 1-3*z
  let w := L+z
  let q := w+y-1-z
  let p := w*y+(y-z)*(1+q)-1
  let f := fun u : ℝ => y*y*w-z+p*(u-z)
  let g := fun u : ℝ => y*w-z+q*(u-z)
  have nn (u : ℝ) (gu : ColoringHigh.grid z u) : 0 ≤ 1-4*z+u := by
    obtain ⟨n,rfl⟩ := gu
    unfold z
    norm_num
    <;> positivity
  have aa : E+a ≤ (1-4*z+a)*(f a+a) := by
    dsimp [f,p,q,y,w,L,z,E]
    have e := unit a ga
    unfold z at e
    linarith only [e]
  have bb : f a+b ≤ (1-4*z+b)*(g b+b) := by
    dsimp [f,g,p,q,y,w,L,z,E]
    have e := unit b gb
    unfold z at e
    linarith only [e,ab]
  have cc : g b+c ≤ (1-4*z+c)*(L+c) := by
    dsimp [g,q,y,w,L,z]
    have e := unit c gc
    unfold z at e
    linarith only [e,bc]
  apply le_trans aa
  apply mul_le_mul_of_nonneg_left _ (nn a ga)
  apply add_le_add_left
  rw [le_sub_iff_add_le]
  apply le_trans bb
  apply mul_le_mul_of_nonneg_left _ (nn b gb)
  linarith only [cc]
end
end ColoringPriceGap

open Finset ColoringHigh ColoringPriceGap in
theorem coloring_profile_projection_prices_gap :
    let s := 4*z
    0 < z ∧ 0 < L ∧ 0 < E ∧ s+L < 1 ∧
    (∀ a b c, grid z a → grid z b → grid z c → a ≤ b → b ≤ c →
      E+a ≤ (1-s+a)*((1-s+b)*((1-s+c)*(L+c)-c+b)-b+a)) ∧
    E+z = (1-s+z)^3*(L+z) ∧
    (1-s+z)*((1-s)^2*L+z)-z < E ∧
    (1-s+z)^2*((1-s)*L+z)-z < E ∧
    ¬ ColoringKernel.certificate (fun _ : Fin 4 => s) 0 z E L := by
  dsimp only
  refine ⟨by norm_num [z],by norm_num [L],by norm_num [E],by norm_num [z,L],
    fun _ _ _ => ColoringPriceGap.contact,by norm_num [z,E,L],by norm_num [z,E,L],
    by norm_num [z,E,L],?_⟩
  intro p
  exact ColoringPriceGap.fail (p K (fun i hi => by rw [q_size,if_neg hi]) V recV univ)
