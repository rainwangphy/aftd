import AFTD.Prelude
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.Tcs.HypercubeRipsSectionsIndependent
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict
import AFTD.Kb.Tcs.HypercubeRipsStarGeneration
import AFTD.Kb.Tcs.HypercubeRipsSectionCard
import AFTD.Kb.Tcs.HypercubeRipsPrivatePairFacet
import AFTD.Kb.Tcs.HypercubeCoordinateSectionAntipodalDistance
import AFTD.Kb.Tcs.HypercubeParitySectionAntipodalDistance
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# hypercube_rips_basis_of_star_generation

Topic: combinatorics   Node: cd4bd839e61e

Provenance: helper lemma. OP-4251, proposed here. Compare arXiv:2309.06222 Section 4 and Non-Example 7.4, arXiv:2611.20820 Theorem 6.3.

Fix n>r≥3, a subset Y of the n-cube, a field and a linear order. If hypercube_rips_star_generation holds, then each section S in Y can be assigned a nonzero cycle on its diameter-≤r faces in degree 2^r−1 such that these classes are linearly independent modulo boundaries and span all cycles modulo boundaries in the induced complex on Y.
-/

namespace RipsGate
open Finset
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]

lemma other_far (hn : r < n) (hr : 1 ≤ r) (v x : Fin n → Bool)
    (hx : x ∈ link r univ v) :
    ∃ y ∈ link r univ v, r < hammingDist y x := by
  obtain ⟨h,hx'⟩ := mem_filter.mp hx
  have hnex := (mem_erase.mp h).1
  let U := univ.filter (fun i => v i = x i)
  have hu : U.card + hammingDist v x = n := by
    simpa [U,hammingDist] using card_filter_add_card_filter_not (s := univ) (fun i => v i = x i)
  have hp : 0 < hammingDist v x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hnex)
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  obtain ⟨I,hi,hcard⟩ := Finset.exists_subset_card_eq (show r+1-hammingDist v x ≤ U.card by omega)
  let y := fun i => if i ∈ I then !(v i) else v i
  have eq : hammingDist v y = I.card := by
    unfold hammingDist
    congr 1
    ext i
    by_cases h : i ∈ I <;> simp [y,h]
  have sub : I ∪ univ.filter (fun i => v i ≠ x i) ⊆ univ.filter (fun i => y i ≠ x i) := by
    intro i h
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp h with h|h
    · simp [y,h,(mem_filter.mp (hi h)).2]
    · have hne := (mem_filter.mp h).2
      simp [y,show i ∉ I from fun h' => hne (mem_filter.mp (hi h')).2,hne]
  have dis : Disjoint I (univ.filter (fun i => v i ≠ x i)) :=
    disjoint_left.mpr fun i h h' => (mem_filter.mp h').2 (mem_filter.mp (hi h)).2
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  change I.card + hammingDist v x ≤ hammingDist y x at le
  have hy : y ≠ v := by
    intro h
    rw [h] at eq
    simp at eq
    omega
  exact ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨hy,mem_univ _⟩,by omega⟩,by omega⟩

lemma double_small (hn : r < n) (hr : 1 ≤ r) (v x : Fin n → Bool)
    (hx : x ∈ link r univ v) :
    small r (2^r-2) (link r (link r univ v) x) := by
  obtain ⟨y,hy,hf⟩ := other_far hn hr v x hx
  exact (pay (link_small hn hr v) hx hy hf).2

lemma bd_sub (a b : Cell n → K) :
    simplicial_boundary (a - b) = simplicial_boundary a - simplicial_boundary b := by
  funext s
  simp only [simplicial_boundary,Pi.sub_apply,mul_sub]
  rw [← Finset.sum_sub_distrib]
  exact sum_congr rfl (by intros; split <;> simp)

lemma cut_sub (v : Fin n → Bool) (a b : Cell n → K) :
    cut v (a - b) = cut v a - cut v b := by
  ext s
  simp only [cut,Pi.sub_apply,mul_sub]
  split <;> simp

lemma local_fill (hn : r < n) (hr : 1 ≤ r) (W : Cell n)
    (c : Cell n → K) (hc : supported r (2^r) W c)
    (hl : ∀ v, ∃ b, supported r (2^r) (link r univ v) b ∧ simplicial_boundary b = cut v c) :
    ∃ b, supported r (2^r+1) W b ∧ simplicial_boundary b = c := by
  have hp : 2^1 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  induction W using Finset.strongInductionOn generalizing c with
  | _ W ih =>
    by_cases emp : W = ∅
    · have he : c = 0 := by
        funext s
        change c s = 0
        by_contra h
        obtain ⟨hs,hm,_⟩ := hc s h
        have := card_le_card hs
        rw [emp,card_empty] at this
        omega
      exact ⟨0,by intro s h; simp at h,by rw [he]; ext s; simp [simplicial_boundary]⟩
    obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨u,hu,he⟩ := hl v
    have sz : 2^r = 2^r-2+2 := by omega
    have sub : ∀ s, simplicial_boundary u s ≠ 0 → s ⊆ link r W v := by
      rw [he]
      have hc' : supported r (2^r-1+1) W c := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ 2^r)]
      exact fun s hs => (su_cut v hc' s hs).1
    rw [sz] at hu
    obtain ⟨w,hw,hwe⟩ := restrict _ _ (2^r-2) (double_small hn hr v) _ hu sub
    rw [← sz] at hw
    have hs := shrink hv hc hw (hwe.trans he)
    let t := cone v w
    have ht : supported r (2^r+1) W t := su_cone hv hw
    have next : ∀ x, ∃ b, supported r (2^r) (link r univ x) b ∧
        simplicial_boundary b = cut x (c + simplicial_boundary t) := by
      intro x
      obtain ⟨u,hu,he⟩ := hl x
      refine ⟨u - cut x t,?_,?_⟩
      · intro s hh
        by_cases h : u s = 0
        · obtain ⟨h1,h2⟩ := su_cut x ht s (by intro hh'; simp [h,hh'] at hh)
          exact ⟨h1.trans (link_sub x (subset_univ _)),h2⟩
        · exact hu s h
      · rw [bd_sub,he]
        funext s
        rw [Pi.sub_apply, bd_cut]
        simp only [cut,Pi.add_apply,mul_add]
        split <;> ring
    obtain ⟨a,ha,hae⟩ := ih _ (erase_ssubset hv) _ hs next
    refine ⟨a - t,?_,?_⟩
    · intro s h
      by_cases h' : a s = 0
      · exact ht s (by intro hh; simp [hh,h'] at h)
      · obtain ⟨h1,h2⟩ := ha s h'
        exact ⟨h1.trans (erase_subset _ _),h2⟩
    · rw [bd_sub,hae]
      exact add_sub_cancel_right c (simplicial_boundary t)
end RipsGate

namespace CubeCoefficient
open Finset RipsGate
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]

private lemma far_unique {S : Face n} (hS : is_hypercube_rips_section n r S)
    {v w x : Fin n → Bool} (hv : v ∈ S) (hw : w ∈ S) (hx : x ∈ S)
    (h1 : ¬hammingDist v w ≤ r) (h2 : ¬hammingDist v x ≤ r) : w = x := by
  rcases hS with ⟨I,u,hi,rfl⟩|⟨he,I,u,p,hi,rfl⟩
  · simp only [mem_filter,mem_univ,true_and] at hv hw hx
    have e1 := mt (hypercube_coordinate_section_antipodal_distance n r I u hi v w hv hw).2.2.mpr h1
    have e2 := mt (hypercube_coordinate_section_antipodal_distance n r I u hi v x hv hx).2.2.mpr h2
    funext j
    by_cases h : j ∈ I
    · have a : v j ≠ w j := fun a => e1 ⟨j,h,a⟩
      have b : v j ≠ x j := fun b => e2 ⟨j,h,b⟩
      revert a b
      cases v j <;> cases w j <;> cases x j <;> decide
    · rw [hw j h,hx j h]
  · simp only [mem_filter,mem_univ,true_and] at hv hw hx
    have e1 := mt (hypercube_parity_section_antipodal_distance n r he I u p hi v w hv hw).2.2.2.mpr h1
    have e2 := mt (hypercube_parity_section_antipodal_distance n r he I u p hi v x hv hx).2.2.2.mpr h2
    funext j
    by_cases h : j ∈ I
    · have a : v j ≠ w j := fun a => e1 ⟨j,h,a⟩
      have b : v j ≠ x j := fun b => e2 ⟨j,h,b⟩
      revert a b
      cases v j <;> cases w j <;> cases x j <;> decide
    · rw [hw.1 j h,hx.1 j h]

private lemma along {S : Face n} (hS : is_hypercube_rips_section n r S)
    (hr : 3 ≤ r) (g : (Fin n → Bool) → K)
    (h : ∀ x ∈ S, ∀ y ∈ S, hammingDist x y ≤ r → g x = g y) :
    ∀ x ∈ S, ∀ y ∈ S, g x = g y := by
  intro x hx y hy
  by_cases hxy : hammingDist x y ≤ r
  · exact h _ hx _ hy hxy
  have ex : ∃ v ∈ S, v ∉ ({x,y} : Face n) := by
    by_contra! hsub
    have hc := card_le_card (show S ⊆ ({x,y} : Face n) from fun _ hv => hsub _ hv)
    rw [hypercube_rips_section_card n r S hS] at hc
    have low : 2^3 ≤ 2^(r+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have high := Finset.card_insert_le x ({y} : Face n)
    rw [card_singleton] at high
    omega
  obtain ⟨v,hv,hne⟩ := ex
  simp only [mem_insert,mem_singleton,not_or] at hne
  have h1 : hammingDist x v ≤ r := by
    by_contra hf
    exact hne.2 (far_unique hS hx hv hy hf hxy)
  have h2 : hammingDist y v ≤ r := by
    by_contra hf
    rw [hammingDist_comm] at hxy
    exact hne.1 (far_unique hS hy hv hx hf hxy)
  exact (h _ hx _ hv h1).trans (h _ hy _ hv h2).symm

private lemma combine (hn : r < n) (hr : 3 ≤ r) (z : Face n → Face n → K)
    (hz : rep n r K z) (c : Face n → K)
    (a b : (Fin n → Bool) → Face n → K)
    (ha : ∀ v S, a v S ≠ 0 → is_hypercube_rips_section n r S ∧ v ∈ S)
    (hb : ∀ v s, b v s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1)
    (he : ∀ v F, v ∈ F → F.card = 2 ^ r →
      c F - (∑ S, a v S * z S F) = simplicial_boundary (b v) F) :
    ∃ α : Face n → K, (∀ S, α S ≠ 0 → is_hypercube_rips_section n r S) ∧
      ∀ v F, v ∈ F → F.card = 2 ^ r →
        c F - (∑ S, α S * z S F) = simplicial_boundary (b v) F := by
  classical
  have eq (S) (hS : is_hypercube_rips_section n r S) (v) (hv : v ∈ S)
      (w) (hw : w ∈ S) (hd : hammingDist v w ≤ r) : a v S = a w S := by
    obtain ⟨F,hvF,hwF,hf,hcard,hface,hmax,hpriv⟩ :=
      hypercube_rips_private_pair_facet n r hr hn S hS v hv w hw hd
    have aux (x) (hx : x ∈ F) : c F = a x S * z S F := by
      have e := he x F hx hcard
      rw [read hz (fun T ht => (ha x T ht).1) S hpriv,
        vanish (fun s hs => (hb x s hs).1) hmax,sub_eq_zero] at e
      exact e
    exact mul_right_cancel₀ (((hz S hS).1 F).mpr ⟨hf,hcard,hface⟩)
      ((aux v hvF).symm.trans (aux w hwF))
  have pick (S) (hS : is_hypercube_rips_section n r S) : S.Nonempty := by
    rw [← Finset.card_pos,hypercube_rips_section_card n r S hS]
    positivity
  choose! t ht using pick
  let α := fun S => a (t S) S
  refine ⟨α,fun S h => (ha _ _ h).1,?_⟩
  intro v F hv hcard
  rw [← he v F hv hcard]
  congr 1
  apply sum_congr rfl
  intro S _
  by_cases hS : is_hypercube_rips_section n r S
  · by_cases h : z S F = 0
    · simp [h]
    · have hvS := (((hz S hS).1 F).mp h).1 hv
      have e : α S = a v S := along hS hr (fun x => a x S) (eq S hS) _ (ht S hS) v hvS
      rw [e]
  · have zero (x) : a x S = 0 := Classical.byContradiction fun h => hS (ha x S h).1
    simp [α,zero]

lemma signed_fill (hr : 3 ≤ r) (hn : r < n)
    (c : Face n → K) (hc : supported r (2^r) univ c)
    (b : (Fin n → Bool) → Face n → K)
    (hb : ∀ v s, b v s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1)
    (he : ∀ v F, v ∈ F → F.card = 2 ^ r → c F = simplicial_boundary (b v) F) :
    ∃ t, supported r (2^r+1) univ t ∧ simplicial_boundary t = c := by
  apply local_fill hn (by omega) univ c hc
  intro v
  have su : supported r (2^r+1) univ (b v) := mem_su.mpr (by simpa using hb v)
  refine ⟨0 - cut v (b v),fun s hs => su_cut v su s (by simpa using hs),?_⟩
  rw [bd_sub]
  funext s
  have eq (F) (hv : v ∈ F) : c F = simplicial_boundary (b v) F := by
    by_cases h : F.card = 2 ^ r
    · exact he v F hv h
    have z1 : c F = 0 := Classical.byContradiction (fun h' => h (hc _ h').2.1)
    have z2 : simplicial_boundary (b v) F = 0 :=
      Classical.byContradiction (fun h' => h (su_bd su _ h').2.1)
    exact z1.trans z2.symm
  rw [Pi.sub_apply,bd_cut]
  simp [show simplicial_boundary (0 : Face n → K) s = 0 by simp [simplicial_boundary],
    cut,eq _ (mem_insert_self v s)]
end CubeCoefficient

open scoped Classical in
open CubeCoefficient RipsGate in
theorem hypercube_rips_basis_of_star_generation (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (Y : Finset (Fin n → Bool)) (K : Type*) [Field K]
    [LinearOrder (Fin n → Bool)]
    (gen : hypercube_rips_star_generation n r K) :
    let X := (cube_rips_faces n r).filter (fun F => F ⊆ Y)
    let d := 2 ^ r - 1
    let sections := {S : Finset (Fin n → Bool) | is_hypercube_rips_section n r S ∧ S ⊆ Y}
    ∃ z : Finset (Fin n → Bool) → (Finset (Fin n → Bool) → K),
      (∀ S ∈ sections,
        (∀ s, z S s ≠ 0 → s ∈ (cube_rips_faces n r).filter (fun F => F ⊆ S) ∧ s.card = d + 1) ∧
        (∀ τ, τ.card = d → simplicial_boundary (z S) τ = 0) ∧
        z S ≠ 0) ∧
      (∀ (a : Finset (Fin n → Bool) → K) (ha_supp : ∀ S, a S ≠ 0 → S ∈ sections),
        ((∀ s, (Finset.univ.sum fun S => a S * z S s) ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
         ∃ b : Finset (Fin n → Bool) → K, (∀ s, b s ≠ 0 → s ∈ X ∧ s.card = d + 2) ∧
           ∀ τ, τ.card = d + 1 → Finset.univ.sum (fun S => a S * z S τ) = simplicial_boundary b τ) →
        ∀ S, a S = 0) ∧
      (∀ c : Finset (Fin n → Bool) → K,
        (∀ s, c s ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
        (∀ τ, τ.card = d → simplicial_boundary c τ = 0) →
        ∃ a : Finset (Fin n → Bool) → K,
          (∀ S, a S ≠ 0 → S ∈ sections) ∧
          (∀ s, (c s - Finset.univ.sum fun S => a S * z S s) ≠ 0 → s ∈ X ∧ s.card = d + 1) ∧
          ∃ b : Finset (Fin n → Bool) → K, (∀ s, b s ≠ 0 → s ∈ X ∧ s.card = d + 2) ∧
            ∀ τ, τ.card = d + 1 → c τ - Finset.univ.sum (fun S => a S * z S τ) = simplicial_boundary b τ) := by
  classical
  intro X d sections
  have hp : 0 < 2^r := by positivity
  have e : d+1 = 2^r := by unfold d; omega
  have e' : d+2 = 2^r+1 := by omega
  obtain ⟨z,hz,indep⟩ := hypercube_rips_sections_independent n r hr hn K
  have reps' : rep n r K z := fun S hS => ⟨(hz S hS).1,(hz S hS).2.1⟩
  refine ⟨z,?_,?_,?_⟩
  · intro S hS
    obtain ⟨hf,hcy,hnz⟩ := hz S hS.1
    refine ⟨?_,hcy,hnz⟩
    intro s hs
    obtain ⟨hsub,hcard,hface⟩ := (hf s).mp hs
    exact ⟨Finset.mem_filter.mpr ⟨hface,hsub⟩,hcard.trans e.symm⟩
  · intro a ha h
    obtain ⟨_,b,hb,he⟩ := h
    exact indep a (fun S hs => (ha S hs).1) b (fun s hs =>
      (Finset.mem_filter.mp (hb s hs).1).1) (fun F hF => he F (hF.trans e.symm))
  · intro c h
    obtain ⟨hc,hcy⟩ := h
    have hc' (s) (hs : c s ≠ 0) : s ∈ cube_rips_faces n r ∧ s.card = 2^r :=
      ⟨(Finset.mem_filter.mp (hc _ hs).1).1,(hc _ hs).2.trans e⟩
    choose a b ha hb he using fun v => gen z reps' v c hc' (fun τ _ hτ => hcy τ hτ)
    obtain ⟨α,hα,hEq⟩ := CubeCoefficient.combine hn hr z reps' c a b ha hb he
    let u := fun F => c F - ∑ S, α S * z S F
    have su : supported r (2^r) Finset.univ u := by
      apply mem_su.mpr
      intro s hs
      have hfact : s ∈ cube_rips_faces n r ∧ s.card = 2^r := by
        by_contra hf
        have zc : c s = 0 := Classical.byContradiction (fun h' => hf (hc' _ h'))
        have zh (S) : α S * z S s = 0 := by
          by_cases h : α S = 0
          · simp [h]
          have z0 : z S s = 0 := by
            by_contra h'
            obtain ⟨_,hc1,hf1⟩ := ((hz S (hα S h)).1 s).mp h'
            exact hf ⟨hf1,hc1⟩
          simp [z0]
        simp [u,zc,zh] at hs
      exact ⟨Finset.mem_filter.mpr ⟨hfact.1,Finset.subset_univ _⟩,hfact.2⟩
    obtain ⟨w,hw,hw'⟩ := signed_fill hr hn u su b hb hEq
    have hwf : ∀ s, w s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2^r+1 := by
      simpa using (mem_su.mp hw)
    have hα' : ∀ S, α S ≠ 0 → S ∈ sections := by
      intro S h
      exact ⟨hα S h,CubeCoefficient.in_subset reps' hr hn hα
        (c := c) (b := w) (fun s hs => (Finset.mem_filter.mp (hc _ hs).1).2)
        (fun s hs => (hwf _ hs).1) (fun F _ => (congrFun hw' F).symm) S h⟩
    have hy (s) (h : u s ≠ 0) : s ⊆ Y := by
      by_contra hf
      have zc : c s = 0 := Classical.byContradiction fun h' =>
        hf (Finset.mem_filter.mp (hc s h').1).2
      have zh (S) : α S * z S s = 0 := by
        by_cases hs : α S = 0
        · simp [hs]
        have z0 : z S s = 0 := Classical.byContradiction fun h' =>
          hf (((((hz S (hα S hs)).1 s).mp h').1).trans (hα' S hs).2)
        simp [z0]
      simp [u,zc,zh] at h
    obtain ⟨w',hw1,hw2⟩ := hypercube_rips_top_boundary_restrict n r hn (by omega) Y K w hwf
      (by rw [hw']; exact fun s _ => hy s)
    refine ⟨α,hα',?_,w',?_,?_⟩
    · intro s hs
      have hs' := mem_su.mp su s hs
      exact ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs'.1).1,hy s hs⟩,hs'.2.trans e.symm⟩
    · intro s hs
      exact ⟨(hw1 s hs).1,(hw1 s hs).2.trans e'.symm⟩
    · intro τ _
      exact (congrFun (hw2.trans hw') τ).symm
