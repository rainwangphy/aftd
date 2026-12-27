import AFTD.Prelude
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.RipsDoubleLinkLaterSplit
import AFTD.Kb.Tcs.RipsDoubleLinkFirstSplit
import AFTD.Kb.Tcs.RipsSignedCutDetection
import AFTD.Kb.Tcs.RipsFacewiseSkewComparison
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.RipsTwoSidedComparison
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict

/-!
# hypercube_rips_bridge_detection

Topic: combinatorics   Node: 181cb3f61f2d

Provenance: helper lemma. Step toward OP-4251, hypercube_rips_top_parity_basis. Proposed here.

For n>r≥3 fix a field, a linear order on the binary n-cube and a distance-r pair v,w. Let c be supported on 2^r-vertex diameter-≤r faces containing both vertices. Assume its boundary vanishes at (2^r−1)-vertex sets containing both. If c vanishes on every 2^r-vertex set through the pair projecting bijectively to the coordinates on which they differ, there is a chain on (2^r+1)-vertex diameter-≤r faces containing the pair whose boundary agrees with c on all 2^r-vertex sets through the pair.
-/

section
open scoped Classical
namespace RipsCompare
noncomputable section
open Finset RipsGate
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {V : Type*} [Fintype V] [LinearOrder V] {K : Type*} [Field K]
variable {E : V → V → Prop} {U : Finset V} {N : ℕ}

lemma cut_twice_boundary (v w : V) (c : Finset V → K) :
    simplicial_boundary (cut w (cut v c)) = cut w (cut v (simplicial_boundary c)) := by
  have h : simplicial_boundary (cut v c) = -cut v (simplicial_boundary c) :=
    funext (bd_cut v c)
  have h' : simplicial_boundary (cut w (cut v c)) =
      -cut w (simplicial_boundary (cut v c)) := funext (bd_cut w (cut v c))
  have hneg (d : Finset V → K) : cut w (-d) = -cut w d := by
    funext s
    simp only [cut,Pi.neg_apply,mul_neg]
    split <;> simp
  rw [h',h,hneg,neg_neg]

private lemma incident_cut_sub (v : V) (a b : Finset V → K) :
    cut v (a-b) = cut v a - cut v b := by
  funext s
  simp only [cut,Pi.sub_apply,mul_sub]
  split <;> simp

lemma cut_twice_inj {v w : V} (hvw : v ≠ w) {c d : Finset V → K}
    (he : cut w (cut v c) = cut w (cut v d)) {s : Finset V}
    (hv : v ∈ s) (hw : w ∈ s) : c s = d s := by
  have he' : cut w (cut v (c-d)) = 0 := by
    rw [incident_cut_sub,incident_cut_sub,he,sub_self]
  apply sub_eq_zero.mp
  apply cut_inj v (c-d) s hv
  exact cut_inj w (cut v (c-d)) (s.erase v) (mem_erase.mpr ⟨hvw.symm,hw⟩)
    (congrFun he' _)

lemma cut_twice_ne {v w : V} {c : Finset V → K} {s : Finset V}
    (h : cut w (cut v c) s ≠ 0) : c (insert v (insert w s)) ≠ 0 := by
  intro he
  simp [cut,he] at h

lemma cone_into_flag (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    {v : V} (hv : v ∈ U) {g : Finset V → K} (hg : su (indFlag E (nb E U v)) N g) :
    su (indFlag E U) (N+1) (cone v g) ∧ cut v (cone v g) = g := by
  rw [← indFlag_lk hr hs hv] at hg
  refine ⟨cone_supp hg (fun _ h => h.1),cut_cone _ _ ?_⟩
  intro s hv'
  by_contra h
  exact (hg s h).1.2 hv'

/-- Lifting through the two cones recovers the incidence coefficients on all
faces containing the pair, regardless of the coefficients on other faces. -/
lemma lift_double_cut (hr : ∀ v, E v v) (hs : ∀ u v, E u v → E v u)
    {v w : V} (hv : v ∈ U) (hw : w ∈ nb E U v) {c g : Finset V → K}
    (hg : su (indFlag E (nb E (nb E U v) w)) N g)
    (he : simplicial_boundary g = cut w (cut v c)) :
    ∃ b, su (indFlag E U) (N+2) b ∧
      (∀ s, b s ≠ 0 → v ∈ s ∧ w ∈ s) ∧
      ∀ s, v ∈ s → w ∈ s → c s = simplicial_boundary b s := by
  obtain ⟨hgw,hew⟩ := cone_into_flag hr hs hw hg
  obtain ⟨hgv,hev⟩ := cone_into_flag hr hs hv hgw
  have hvw := (nb_mem.mp hw).1.1.symm
  refine ⟨cone v (cone w g),hgv,?_,?_⟩
  · intro s hn
    constructor
    · by_contra h
      simp [cone,h] at hn
    · by_contra h
      simp [cone,h] at hn
  · intro s hvs hws
    refine cut_twice_inj hvw ?_ hvs hws
    rw [← cut_twice_boundary,hev,hew,he]

variable {n r : ℕ}
def cubeNear (r : ℕ) (x y : Fin n → Bool) : Prop := hammingDist x y ≤ r
private lemma cube_mem {F : Finset (Fin n → Bool)} :
    F ∈ cube_rips_faces n r ↔ face (cubeNear r) F := by
  rw [cube_rips_faces,mem_filter]
  exact and_iff_right (mem_powerset.mpr (subset_univ _))
variable [LinearOrder (Fin n → Bool)]
def cubeDouble (r : ℕ) (v w : Fin n → Bool) : Finset (Fin n → Bool) :=
  nb (cubeNear r) (nb (cubeNear r) univ v) w

private lemma incident_proj {v w x : Fin n → Bool}
    (hd : hammingDist v w = r) (hx : hammingDist x w ≤ r)
    (h : ∀ i, v i ≠ w i → x i = v i) : x = v := by
  have hsub : univ.filter (fun i => v i ≠ w i) ⊆ univ.filter (fun i => x i ≠ w i) := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [h i hi']; exact hi'⟩
  have he := Finset.eq_of_subset_of_card_le hsub
    (show hammingDist x w ≤ hammingDist v w by omega)
  funext i
  by_cases hi : v i ≠ w i
  · exact h i hi
  have hi' : x i = w i := by
    by_contra hn
    have hm : i ∈ univ.filter (fun j => x j ≠ w j) := mem_filter.mpr ⟨mem_univ _,hn⟩
    rw [← he] at hm
    exact hi (mem_filter.mp hm).2
  exact hi'.trans (not_not.mp hi).symm

private lemma incident_inj {v w : Fin n → Bool} (hd : hammingDist v w = r)
    {s : Finset (Fin n → Bool)} (hf : face (cubeNear r) (insert v (insert w s)))
    (hi : ∀ x ∈ s, ∀ y ∈ s, (∀ i, v i ≠ w i → x i = y i) → x = y) :
    ∀ x ∈ insert v (insert w s), ∀ y ∈ insert v (insert w s),
      (∀ i, v i ≠ w i → x i = y i) → x = y := by
  have hv := mem_insert_self v (insert w s)
  have hw : w ∈ insert v (insert w s) := mem_insert_of_mem (mem_insert_self _ _)
  have hd' : hammingDist w v = r := (hammingDist_comm _ _).trans hd
  intro x hx y hy he
  by_cases hxv : x = v
  · subst x
    exact (incident_proj hd (hf y hy w hw) (fun i h => (he i h).symm)).symm
  by_cases hxw : x = w
  · subst x
    exact (incident_proj hd' (hf y hy v hv) (fun i h => (he i h.symm).symm)).symm
  by_cases hyv : y = v
  · subst y
    exact incident_proj hd (hf x hx w hw) he
  by_cases hyw : y = w
  · subst y
    exact incident_proj hd' (hf x hx v hv) (fun i h => he i h.symm)
  exact hi x ((mem_insert.mp ((mem_insert.mp hx).resolve_left hxv)).resolve_left hxw)
    y ((mem_insert.mp ((mem_insert.mp hy).resolve_left hyv)).resolve_left hyw) he

set_option maxHeartbeats 500000 in
/-- The incident chain problem reduces to filling a cycle in the common link
that vanishes on the faces with injective projection to the differing bits. -/
theorem incident_reduce (hr : 3 ≤ r) {v w : Fin n → Bool} (hd : hammingDist v w = r)
    (hfill : ∀ z : Finset (Fin n → Bool) → K,
      su (indFlag (cubeNear r) (cubeDouble r v w)) (2^r-2) z →
      simplicial_boundary z = 0 →
      (∀ F : Finset (Fin n → Bool), F.card = 2^r-2 →
        (∀ x ∈ F, ∀ y ∈ F, (∀ i, v i ≠ w i → x i = y i) → x = y) → z F = 0) →
      ∃ g, su (indFlag (cubeNear r) (cubeDouble r v w)) (2^r-2+1) g ∧
        simplicial_boundary g = z)
    {δ : DecidableEq (Fin n → Bool)} (c : Finset (Fin n → Bool) → K)
    (hc : ∀ F, c F ≠ 0 → F ∈ cube_rips_faces n r ∧ F.card = 2 ^ r ∧ v ∈ F ∧ w ∈ F)
    (hcy : ∀ τ : Finset (Fin n → Bool), v ∈ τ → w ∈ τ → τ.card = 2 ^ r - 1 →
      @simplicial_boundary _ _ δ _ _ _ c τ = 0)
    (hz : ∀ F : Finset (Fin n → Bool), v ∈ F → w ∈ F → F.card = 2 ^ r →
      (∀ x ∈ F, ∀ y ∈ F, (∀ i, v i ≠ w i → x i = y i) → x = y) → c F = 0) :
    ∃ b : Finset (Fin n → Bool) → K,
      (∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1 ∧ v ∈ s ∧ w ∈ s) ∧
      ∀ F : Finset (Fin n → Bool), v ∈ F → w ∈ F → F.card = 2 ^ r →
        c F = @simplicial_boundary _ _ δ _ _ _ b F := by
  have eqδ : δ = (fun a b => LinearOrder.toDecidableEq a b) := Subsingleton.elim _ _
  subst δ
  have hp : 2^3 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  have hrx : ∀ x : Fin n → Bool, cubeNear r x x := by simp [cubeNear]
  have hsx : ∀ x y : Fin n → Bool, cubeNear r x y → cubeNear r y x := by
    intro x y h
    unfold cubeNear at h ⊢
    rwa [hammingDist_comm]
  have hw : w ∈ nb (cubeNear r) univ v := by
    have hvw : v ≠ w := hammingDist_pos.mp (by omega)
    exact nb_mem.mpr ⟨⟨hvw.symm,mem_univ _⟩,hsx _ _ hd.le⟩
  have hsu : su (indFlag (cubeNear r) univ) (2^r) c := by
    intro s hn
    obtain ⟨hf,hm,_⟩ := hc s hn
    exact ⟨⟨subset_univ _,cube_mem.mp hf⟩,hm⟩
  have hsu' : su (indFlag (cubeNear r) univ) (2^r-1+1) c := by
    rw [show 2^r-1+1 = 2^r by omega]
    exact hsu
  have ha := bd_supp (indFlag_down _ _) hsu'
  have hcut : su (indFlag (cubeNear r) (cubeDouble r v w)) (2^r-2) (cut w (cut v c)) := by
    apply su_cut_flag w (E := cubeNear r) (U := nb (cubeNear r) univ v) (N := 2^r-2)
    rw [show 2^r-2+1 = 2^r-1 by omega]
    exact su_cut_flag v hsu'
  have hcycle : simplicial_boundary (cut w (cut v c)) = 0 := by
    rw [cut_twice_boundary]
    funext s
    change cut w (cut v (simplicial_boundary c)) s = 0
    by_contra hn
    have hne := cut_twice_ne hn
    exact hne (hcy _ (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) (ha _ hne).2)
  have hzero : ∀ s : Finset (Fin n → Bool), s.card = 2^r-2 →
      (∀ x ∈ s, ∀ y ∈ s, (∀ i, v i ≠ w i → x i = y i) → x = y) →
        cut w (cut v c) s = 0 := by
    intro s _ hi
    by_contra hn
    have hne := cut_twice_ne hn
    obtain ⟨hf,hm,hv,hw'⟩ := hc _ hne
    exact hne (hz _ hv hw' hm (incident_inj hd (cube_mem.mp hf) hi))
  obtain ⟨g,hg,he⟩ := hfill _ hcut hcycle hzero
  obtain ⟨b,hb,hbw,hbe⟩ := lift_double_cut hrx hsx (mem_univ v) hw hg he
  refine ⟨b,?_,fun F hv hw' _ => hbe F hv hw'⟩
  intro s hn
  obtain ⟨⟨_,hf⟩,hm⟩ := hb s hn
  refine ⟨cube_mem.mpr hf,by omega,hbw s hn⟩

end
end RipsCompare
end

section
open scoped Classical symmDiff
namespace RipsPattern
open Finset RipsThreshold RipsCompare RipsLayer
attribute [local instance 1150] LinearOrder.toDecidableEq
variable {J G : Type*} [DecidableEq J] [Fintype G] [LinearOrder G]
variable {m : G → Finset J} {f d : J} {A F x y : Finset J}
  {r k : ℕ} {U : Finset G} {K : Type*} [Field K]

theorem Lens.detect [Fintype J] (h : Lens m U r A) (hr : 3 ≤ r)
    (z : Finset G → K) (hz : su (indFlag (near r m) U) (2^r-2) z)
    (hcyc : simplicial_boundary z = 0)
    (hv : ∀ W : Finset G, W.card = 2^r-2 →
      (∀ x ∈ W, ∀ y ∈ W, (∀ i ∈ A, i ∈ m x ↔ i ∈ m y) → x = y) → z W = 0) :
    ∃ g, su (indFlag (near r m) U) (2^r-2+1) g ∧ simplicial_boundary g = z := by
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < A.card by rw [h.rank]; omega)
  have hall : ∀ B : Finset J, ∀ F ⊆ A, f ∈ F → A \ F = B →
      ∃ g, su (indFlag (weak r m f F) U) (2^r-2+1) g ∧ simplicial_boundary g = z := by
    intro B
    induction B using Finset.strongInductionOn with
    | _ B ih =>
      intro F hs hf' he
      by_cases hne : (A \ F).Nonempty
      · obtain ⟨d,hd⟩ := hne
        apply rips_double_link_later_split h hr hf' hs hd z hz hcyc
        apply ih (A \ insert d F) _ _ (insert_subset (mem_sdiff.mp hd).1 hs) (mem_insert_of_mem hf') rfl
        rw [← he]
        refine ⟨?_,fun h => (mem_sdiff.mp (h hd)).2 (mem_insert_self ..)⟩
        intro x hx
        obtain ⟨hx,ho⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨hx,fun h => ho (mem_insert_of_mem h)⟩
      · have hA : A ⊆ F := by
          intro x hx
          by_contra ho
          exact hne ⟨x,mem_sdiff.mpr ⟨hx,ho⟩⟩
        rw [Subset.antisymm hs hA]
        exact h.end_fill hf z hz hcyc hv
  obtain ⟨g,hg,he⟩ := hall _ {f} (singleton_subset_iff.mpr hf) (mem_singleton_self _) rfl
  have hm : su (indFlag (fun x y => near r m x y ∨ (f ∈ m x ↔ f ∈ m y)) U) (2^r-2+1) g := by
    refine su_mono_rel ?_ hg
    intro x _ y _ hxy
    have h0 := hxy.resolve_left (by simp)
    exact h0.elim (fun h => .inr (orient_eq.mp h)) Or.inl
  obtain ⟨b,hb,hb'⟩ := rips_double_link_first_split r hr A h.rank f hf m U h.close K g hm
    (by rw [he]; exact fun W hw => (hz W hw).1.2)
  exact ⟨b,hb,hb'.trans he⟩

variable {n : ℕ}

def diff (v x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => v i ≠ x i

lemma mem_diff {v x : Fin n → Bool} {i : Fin n} : i ∈ diff v x ↔ v i ≠ x i := by
  simp [diff]

lemma eq_bit {v x y : Fin n → Bool} {i : Fin n}
    (h : i ∈ diff v x ↔ i ∈ diff v y) : x i = y i := by
  rw [mem_diff,mem_diff] at h
  cases he : v i <;> cases hx : x i <;> cases hy : y i <;> simp_all

lemma diff_inj (v : Fin n → Bool) : Function.Injective (diff v) := by
  intro x y he
  exact funext fun i => eq_bit (v := v) (by rw [he])

lemma diff_self (v : Fin n → Bool) : diff v v = ∅ := by simp [diff]

lemma diff_dist (v x y : Fin n → Bool) :
    (diff v x ∆ diff v y).card = hammingDist x y := by
  have he : diff v x ∆ diff v y = diff x y := by
    ext i
    simp only [mem_symmDiff,mem_diff]
    cases v i <;> cases x i <;> cases y i <;> decide
  rw [he]
  rfl

variable [LinearOrder (Fin n → Bool)]
lemma cube_lens (v w : Fin n → Bool) (hd : hammingDist v w = r) :
    Lens (diff v) (cubeDouble r v w) r (diff v w) := by
  refine ⟨hd,fun _ _ _ _ he => diff_inj v he,?_,?_⟩
  · intro x hx
    obtain ⟨⟨hne,hx⟩,_⟩ := nb_mem.mp hx
    exact ⟨fun h => (nb_mem.mp hx).1.1 (diff_inj v (h.trans (diff_self v).symm)),
      fun h => hne (diff_inj v h)⟩
  · intro x hx
    obtain ⟨⟨_,hx⟩,hw⟩ := nb_mem.mp hx
    have hv := (nb_mem.mp hx).2
    unfold cubeNear at hv hw
    rw [hammingDist_comm] at hv hw
    rw [diff_dist]
    exact ⟨hv,hw⟩

theorem cube_detect (hr : 3 ≤ r) (v w : Fin n → Bool) (hd : hammingDist v w = r)
    (z : Finset (Fin n → Bool) → K)
    (hz : su (indFlag (cubeNear r) (cubeDouble r v w)) (2^r-2) z)
    (hcyc : simplicial_boundary z = 0)
    (hv : ∀ W : Finset (Fin n → Bool), W.card = 2^r-2 →
      (∀ x ∈ W, ∀ y ∈ W, (∀ i, v i ≠ w i → x i = y i) → x = y) → z W = 0) :
    ∃ g, su (indFlag (cubeNear r) (cubeDouble r v w)) (2^r-2+1) g ∧
      simplicial_boundary g = z := by
  have he : cubeNear r = near r (diff v) := by
    funext x y
    simp [cubeNear,near,diff_dist]
  rw [he] at hz ⊢
  apply (cube_lens v w hd).detect hr z hz hcyc
  intro W hw hp
  apply hv W hw
  intro x hx y hy he'
  apply hp x hx y hy
  intro i hi
  rw [mem_diff,mem_diff,he' i (mem_diff.mp hi)]

end RipsPattern
end

open scoped Classical in
theorem hypercube_rips_bridge_detection (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (K : Type*) [Field K] [LinearOrder (Fin n → Bool)]
    (v w : Fin n → Bool) (hd : hammingDist v w = r)
    (c : Finset (Fin n → Bool) → K)
    (hc : ∀ F, c F ≠ 0 → F ∈ cube_rips_faces n r ∧ F.card = 2 ^ r ∧ v ∈ F ∧ w ∈ F)
    (hcy : ∀ τ : Finset (Fin n → Bool), v ∈ τ → w ∈ τ → τ.card = 2 ^ r - 1 →
      simplicial_boundary c τ = 0)
    (hz : ∀ F : Finset (Fin n → Bool), v ∈ F → w ∈ F → F.card = 2 ^ r →
      (∀ x ∈ F, ∀ y ∈ F, (∀ i, v i ≠ w i → x i = y i) → x = y) → c F = 0) :
    ∃ b : Finset (Fin n → Bool) → K,
      (∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1 ∧ v ∈ s ∧ w ∈ s) ∧
      ∀ F : Finset (Fin n → Bool), v ∈ F → w ∈ F → F.card = 2 ^ r →
        c F = simplicial_boundary b F := by
  exact RipsCompare.incident_reduce hr hd (RipsPattern.cube_detect hr v w hd) c hc hcy hz
