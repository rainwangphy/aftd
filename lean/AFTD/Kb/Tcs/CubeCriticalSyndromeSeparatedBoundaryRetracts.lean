import AFTD.Prelude
import AFTD.Kb.Tcs.ThetaGraphMatchingFoldRetract
import AFTD.Kb.Tcs.CubeOddCechCollapseLowerBound
import AFTD.Kb.Tcs.FiniteFaceIndependentBoundaryRetracts
import AFTD.Kb.Tcs.CubeCechFaces

/-!
# cube_critical_syndrome_separated_boundary_retracts

Topic: combinatorics   Node: 096bcf53c925

Provenance: helper lemma. Critical-cube syndrome fold toward OP-2862; computations 48711 and 48715.

Given nonzero exhaustive syndrome columns with one unique direction, a separated indexed family of syndrome representatives yields pairwise independent boundary retracts of the critical-cube Cech complex, assuming its faces are exactly the vertex sets missing an edge.
-/

namespace CubeSyndromeIn1460
open Finset OddCechLower

def cubeG (m : ℕ) : SimpleGraph (Fin m → Fin 2) where
  Adj x y := hammingDist x y = 1
  symm := ⟨by intro x y h; simpa [hammingDist_comm] using h⟩
  loopless := ⟨by intro x; simp⟩

def code {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2)) (a : Fin h → ZMod 2) : Finset (Fin m → Fin 2) :=
  univ.filter (fun x => syn cols x = a)

theorem syn_ne_of_adj {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2))
    (hnz : ∀ i, cols i ≠ 0) (x y : Fin m → Fin 2)
    (hadj : (cubeG m).Adj x y) : syn cols x ≠ syn cols y := by
  obtain ⟨i, hi⟩ := eq_flp_of_dist_one x y hadj
  rw [hi, syn_flp zmod_two_fun_add_self]
  intro he
  have : cols i = 0 := by
    have he' : syn cols x + cols i = syn cols x + 0 := by simpa using he.symm
    exact add_left_cancel he'
  exact hnz i this

theorem code_dom {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2))
    (hall : ∀ a : Fin h → ZMod 2, a ≠ 0 → ∃ i, cols i = a)
    (a : Fin h → ZMod 2) (x : Fin m → Fin 2) (hx : x ∉ code cols a) :
    ∃ y ∈ code cols a, (cubeG m).Adj x y := by
  have hneq : syn cols x ≠ a := by simpa [code] using hx
  have hnonzero : syn cols x + a ≠ 0 := by
    intro he
    have he' : syn cols x + a = a + a := by simpa [zmod_two_fun_add_self] using he
    exact hneq (add_right_cancel he')
  obtain ⟨i, hi⟩ := hall (syn cols x + a) hnonzero
  refine ⟨flp i x, ?_, flp_dist i x⟩
  simp only [code, mem_filter, mem_univ, true_and, syn_flp zmod_two_fun_add_self, hi]
  have hxx := zmod_two_fun_add_self (syn cols x)
  calc syn cols x + (syn cols x + a) = (syn cols x + syn cols x) + a := by abel
    _ = a := by rw [hxx, zero_add]

theorem syndrome_matching_fold {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2))
    (d : Fin m) (a : Fin h → ZMod 2)
    (hnz : ∀ i, cols i ≠ 0)
    (hall : ∀ b : Fin h → ZMod 2, b ≠ 0 → ∃ i, cols i = b)
    (huniq : ∀ i, cols i = cols d → i = d) :
    let C := code cols a
    (∀ F : Finset (Fin m → Fin 2), F ⊂ univ \ C →
      ∃ u v, hammingDist u v = 1 ∧ u ∉ F ∧ v ∉ F) ∧
    (∀ x, (if x ∈ C then flp d x else x) ∈ univ \ C) ∧
    (∀ x ∈ univ \ C, (if x ∈ C then flp d x else x) = x) ∧
    (∀ F : Finset (Fin m → Fin 2), (∃ u v, hammingDist u v = 1 ∧ u ∉ F ∧ v ∉ F) →
      F.image (fun x => if x ∈ C then flp d x else x) ⊂ univ \ C) := by
  dsimp only
  let C := code cols a
  have hcode : ∀ x, x ∈ C ↔ syn cols x = a := by simp [C, code]
  have hf : ∀ x ∈ C, flp d x ∉ C := by
    intro x hx
    rw [hcode, syn_flp zmod_two_fun_add_self, (hcode x).mp hx]
    intro he
    have : cols d = 0 := by
      have he' : a + cols d = a + 0 := by simpa using he
      exact add_left_cancel he'
    exact hnz d this
  have hinj : ∀ x ∈ C, ∀ y ∈ C, flp d x = flp d y → x = y := by
    intro x hx y hy he
    have := congrArg (flp d) he
    simpa only [flp_flp] using this
  have hC : ∀ x ∈ C, ∀ y ∈ C, ¬ (cubeG m).Adj x y := by
    intro x hx y hy hxy
    exact syn_ne_of_adj cols hnz x y hxy ((hcode x).mp hx |>.trans ((hcode y).mp hy).symm)
  have hD : ∀ x ∈ C.image (flp d), ∀ y ∈ C.image (flp d), ¬ (cubeG m).Adj x y := by
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := mem_image.mp hy
    apply syn_ne_of_adj cols hnz _ _ hxy
    rw [syn_flp zmod_two_fun_add_self, syn_flp zmod_two_fun_add_self,
      (hcode x').mp hx', (hcode y').mp hy']
  have hcross : ∀ x ∈ C, ∀ y ∈ C, (cubeG m).Adj x (flp d y) → x = y := by
    intro x hx y hy hxy
    obtain ⟨i, hi⟩ := eq_flp_of_dist_one x (flp d y) hxy
    have hsyn := congrArg (syn cols) hi
    rw [syn_flp zmod_two_fun_add_self, syn_flp zmod_two_fun_add_self,
      (hcode x).mp hx, (hcode y).mp hy] at hsyn
    have hid : i = d := huniq i (add_left_cancel hsyn.symm)
    subst i
    have he : flp d (flp d y) = flp d (flp d x) := congrArg (flp d) hi
    simpa only [flp_flp] using he.symm
  have hdom : ∀ x, x ∉ C → ∃ y ∈ C, (cubeG m).Adj x y := by
    intro x hx
    exact code_dom cols hall a x hx
  exact CubeFoldIn1460.fold_theta_retract (cubeG m) C (flp d) hf hinj hC hD hcross hdom

theorem syndrome_surjective {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2))
    (hall : ∀ b : Fin h → ZMod 2, b ≠ 0 → ∃ i, cols i = b)
    (b : Fin h → ZMod 2) : ∃ x : Fin m → Fin 2, syn cols x = b := by
  by_cases hb : b = 0
  · refine ⟨fun _ => 0, ?_⟩
    simp [syn, hb]
  · obtain ⟨i, hi⟩ := hall b hb
    refine ⟨flp i (fun _ => 0), ?_⟩
    rw [syn_flp zmod_two_fun_add_self]
    simp [syn, hi]

theorem card_not_syndrome {m h : ℕ} (hmh : h ≤ m)
    (cols : Fin m → (Fin h → ZMod 2))
    (hall : ∀ b : Fin h → ZMod 2, b ≠ 0 → ∃ i, cols i = b)
    (a : Fin h → ZMod 2) : (univ.filter fun x : Fin m → Fin 2 => syn cols x ≠ a).card
      = 2 ^ m - 2 ^ (m - h) := by
  by_cases ha : a = 0
  · simpa [ha] using card_nonzero_syn m h hmh cols hall
  · obtain ⟨i, hi⟩ := hall a ha
    have hbij : (univ.filter fun x : Fin m → Fin 2 => syn cols x ≠ a).card =
        (univ.filter fun x : Fin m → Fin 2 => syn cols x ≠ 0).card := by
      refine Finset.card_bij' (fun x _ => flp i x) (fun x _ => flp i x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [syn_flp zmod_two_fun_add_self, hi]
        intro he
        have he' : syn cols x + a = a + a := by
          simpa [zmod_two_fun_add_self] using he
        exact hx (add_right_cancel he')
      · intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        rw [syn_flp zmod_two_fun_add_self, hi]
        intro he
        have he' : syn cols x + a = 0 + a := by simpa using he
        exact hx (add_right_cancel he')
      · intro x hx
        exact flp_flp i x
      · intro x hx
        exact flp_flp i x
    rw [hbij]
    exact card_nonzero_syn m h hmh cols hall

theorem syndrome_fold_kills_other_coset {m h : ℕ} (cols : Fin m → (Fin h → ZMod 2))
    (d : Fin m) (a b : Fin h → ZMod 2)
    (hnz : ∀ i, cols i ≠ 0)
    (hall : ∀ z : Fin h → ZMod 2, z ≠ 0 → ∃ i, cols i = z)
    (huniq : ∀ i, cols i = cols d → i = d)
    (hba : b ≠ a) (hbd : b ≠ a + cols d) :
    (univ \ code cols b).image (CubeFoldIn1460.fold (code cols a) (flp d)) ⊂
      univ \ code cols a := by
  let C := code cols a
  let P := CubeFoldIn1460.fold C (flp d)
  have hret := syndrome_matching_fold cols d a hnz hall huniq
  have hrange : ∀ x, P x ∈ univ \ C := by
    intro x
    exact hret.2.1 x
  have hsub : (univ \ code cols b).image P ⊆ univ \ C := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    exact hrange x
  obtain ⟨y, hy⟩ := syndrome_surjective cols hall b
  have hyC : y ∉ C := by
    intro hc
    have hya : syn cols y = a := by simpa [C, code] using hc
    exact hba (hy.symm.trans hya)
  have hyD : y ∉ C.image (flp d) := by
    intro hd
    obtain ⟨x, hx, hxy⟩ := mem_image.mp hd
    have hxa : syn cols x = a := by simpa [C, code] using hx
    have hy' : syn cols y = a + cols d := by
      rw [← hxy, syn_flp zmod_two_fun_add_self, hxa]
    exact hbd (hy.symm.trans hy')
  apply (ssubset_iff_of_subset hsub).mpr
  refine ⟨y, by simpa using hyC, ?_⟩
  intro hyimage
  obtain ⟨x, hx, hxy⟩ := mem_image.mp hyimage
  have hxy' : x = y := CubeFoldIn1460.fiber_singleton C (flp d) y hyC hyD x hxy
  have hyb : y ∈ code cols b := by simpa [code] using hy
  have hynot : y ∉ code cols b := by simpa [hxy'] using hx
  exact hynot hyb


end CubeSyndromeIn1460
open CubeSyndromeIn1460 OddCechLower Finset

theorem cube_critical_syndrome_separated_boundary_retracts {m h t : ℕ} (hmh : h ≤ m)
    (cols : Fin m → (Fin h → ZMod 2)) (d : Fin m)
    (hnz : ∀ i, cols i ≠ 0)
    (hall : ∀ z : Fin h → ZMod 2, z ≠ 0 → ∃ i, cols i = z)
    (huniq : ∀ i, cols i = cols d → i = d)
    (A : Fin t → (Fin h → ZMod 2)) (hA : Function.Injective A)
    (hsep : ∀ i j, j ≠ i → A j ≠ A i + cols d)
    (hcrit : ∀ F : Finset (Fin m → Fin 2),
      F ∈ cube_cech_faces m (2*m-3) ↔
        ∃ u v, hammingDist u v = 1 ∧ u ∉ F ∧ v ∉ F) :
    finite_face_independent_boundary_retracts (cube_cech_faces m (2*m-3))
      t (2 ^ m - 2 ^ (m - h)) := by
  refine ⟨fun i => univ \ code cols (A i),
    fun i => CubeFoldIn1460.fold (code cols (A i)) (flp d), ?_⟩
  intro i
  have hret := syndrome_matching_fold cols d (A i) hnz hall huniq
  rcases hret with ⟨hboundary, hrange, hfix, hface⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (univ \ code cols (A i)).card = _
    have heq : univ \ code cols (A i) =
        univ.filter (fun x : Fin m → Fin 2 => syn cols x ≠ A i) := by
      ext x
      simp [code]
    rw [heq]
    exact card_not_syndrome hmh cols hall (A i)
  · intro F hF
    exact (hcrit F).mpr (hboundary F hF)
  · intro x
    exact hrange x
  · intro x hx
    exact hfix x hx
  · intro F hF
    exact hface F ((hcrit F).mp hF)
  · intro j hj
    apply syndrome_fold_kills_other_coset cols d (A i) (A j) hnz hall huniq
    · intro he
      exact hj (hA he)
    · exact hsep i j hj
