import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeRipsBasisOfStarGeneration
import AFTD.Kb.Tcs.HypercubeRipsPrivatePairFacet
import AFTD.Kb.Tcs.HypercubeRipsStarGeneration
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.HypercubeRipsSectionsIndependent
import AFTD.Kb.Tcs.SimplicialBoundary
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.HypercubeRipsSectionCard

/-!
# hypercube_rips_star_of_pair_generation

Topic: combinatorics   Node: 6fe8d78f3de1

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/support.md.

For n>r≥3, generation by incident section cycles at each pair at distance r implies generation by incident section cycles at each single vertex.
-/

section
namespace RipsStar
open Finset RipsGate CubeCoefficient

def PairGeneration (n r : ℕ) (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] : Prop :=
  ∀ z : Face n → Face n → K, rep n r K z →
    ∀ (v w : Fin n → Bool), hammingDist v w = r → ∀ c : Face n → K,
      (∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r) →
      (∀ τ : Face n, v ∈ τ → w ∈ τ → τ.card = 2 ^ r - 1 → simplicial_boundary c τ = 0) →
      ∃ a b : Face n → K,
        (∀ S, a S ≠ 0 → is_hypercube_rips_section n r S ∧ v ∈ S ∧ w ∈ S) ∧
        (∀ s, b s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1) ∧
        ∀ F : Face n, v ∈ F → w ∈ F → F.card = 2 ^ r →
          c F - (∑ S, a S * z S F) = simplicial_boundary b F

def TripleFacet (n r : ℕ) : Prop :=
  ∀ (S : Face n), is_hypercube_rips_section n r S →
    ∀ (v : Fin n → Bool), v ∈ S → ∀ (w : Fin n → Bool), w ∈ S →
      ∀ (x : Fin n → Bool), x ∈ S → hammingDist v w = r → hammingDist v x = r →
        ∃ F : Face n, v ∈ F ∧ w ∈ F ∧ x ∈ F ∧ F ⊆ S ∧ F.card = 2 ^ r ∧
          F ∈ cube_rips_faces n r ∧ (∀ y, insert y F ∈ cube_rips_faces n r → y ∈ F) ∧
          (∀ T, is_hypercube_rips_section n r T → F ⊆ T → T = S)

variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]

/- A vertex in the common link differs from either anchor somewhere on
the differing coordinates. -/
private lemma differs {v w x : Fin n → Bool} (hd : hammingDist v w = r)
    (hx : x ≠ v) (hw : hammingDist w x ≤ r) :
    ∃ j, v j ≠ w j ∧ x j ≠ v j := by
  by_contra! he
  have sub : univ.filter (fun j => v j ≠ w j) ⊆ univ.filter (fun j => w j ≠ x j) := by
    intro j hj
    have hn := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,by rw [he j hn]; exact hn.symm⟩
  have eq := eq_of_subset_of_card_le sub
    (show hammingDist w x ≤ hammingDist v w by omega)
  apply hx
  funext j
  by_cases h : v j ≠ w j
  · exact he j h
  have hxw : w j = x j := by
    by_contra hh
    have hmem : j ∈ univ.filter (fun i => w i ≠ x i) := mem_filter.mpr ⟨mem_univ _,hh⟩
    rw [← eq] at hmem
    exact h (mem_filter.mp hmem).2
  exact hxw.symm.trans (not_not.mp h).symm

/- Complement on the differing coordinates and one spare coordinate.
This supplies the third witness even if the third pivot is an inner vertex. -/
private lemma triple_small (hn : r < n) (hr : 1 ≤ r) (v w : Fin n → Bool)
    (hd : hammingDist v w = r) (x : Fin n → Bool)
    (hx : x ∈ link r (link r univ v) w) :
    small r (2^r-3) (link r (link r (link r univ v) w) x) := by
  obtain ⟨hxw,hwx⟩ := mem_filter.mp hx
  obtain ⟨hxv,hvx⟩ := mem_filter.mp (mem_erase.mp hxw).2
  let D := univ.filter fun i => v i ≠ w i
  have hD : D.card = r := hd
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp (show ¬ (univ : Finset (Fin n)) ⊆ D by
    intro h
    have hle := card_le_card h
    simp only [card_univ,Fintype.card_fin] at hle
    omega)
  let T := insert i D
  have hT : T.card = r+1 := by rw [show T = insert i D from rfl,card_insert_of_notMem hi,hD]
  let z := fun j => if j ∈ T then !(x j) else v j
  have far : r < hammingDist z x := by
    have sub : T ⊆ univ.filter (fun j => z j ≠ x j) := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _,by simp [z,hj]⟩
    have le := card_le_card sub
    rw [hT] at le
    exact le
  have close (a : Fin n → Bool) (hoff : ∀ j ∉ T, a j = v j)
      (hm : ∃ j ∈ T, x j ≠ a j) : hammingDist a z ≤ r := by
    obtain ⟨j,hj,hne⟩ := hm
    have eq : a j = z j := by
      simp only [z,if_pos hj]
      revert hne
      cases x j <;> cases a j <;> decide
    have sub : univ.filter (fun l => a l ≠ z l) ⊂ T := by
      constructor
      · intro l hl
        by_contra h
        exact (mem_filter.mp hl).2 (by simp [z,h,hoff l h])
      · intro h
        exact (mem_filter.mp (h hj)).2 eq
    have hlt := card_lt_card sub
    rw [hT] at hlt
    exact Nat.le_of_lt_succ hlt
  have hvz : hammingDist v z ≤ r := by
    obtain ⟨j,hj,hne⟩ := differs hd (mem_erase.mp hxv).1 hwx
    exact close v (by simp) ⟨j,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hj⟩),hne⟩
  have hwz : hammingDist w z ≤ r := by
    obtain ⟨j,hj,hne⟩ := differs ((hammingDist_comm w v).trans hd) (mem_erase.mp hxw).1 hvx
    apply close w _ ⟨j,mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,hj.symm⟩),hne⟩
    intro l hl
    by_contra h
    exact hl (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,Ne.symm h⟩))
  have hz : z ∈ link r (link r univ v) w :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => far.not_ge (h.symm ▸ hwx),
      mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => far.not_ge (h.symm ▸ hvx),mem_univ _⟩,hvz⟩⟩,hwz⟩
  have hw : w ∈ link r univ v :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨(hammingDist_pos.mp (by omega : 0 < hammingDist v w)).symm,
      mem_univ _⟩,hd.le⟩
  exact (pay (double_small hn hr v w hw) hx hz far).2

private lemma cone_fill {W : Cell n} {m : ℕ} {c : Cell n → K} {v : Fin n → Bool}
    (hv : v ∈ W) (hW : ∀ x ∈ W, hammingDist v x ≤ r)
    (hc : supported r m W c) (hz : simplicial_boundary c = 0) :
    ∃ b, supported r (m+1) W b ∧ simplicial_boundary b = c := by
  refine ⟨cone v c,?_,?_⟩
  · intro s hs
    have hvs : v ∈ s := by by_contra h; simp [cone,h] at hs
    have hn : c (s.erase v) ≠ 0 := by intro h; simp [cone,h] at hs
    obtain ⟨h1,h2,h3⟩ := hc _ hn
    rw [← insert_erase hvs]
    refine ⟨insert_subset hv h1, by rw [card_insert_of_notMem (notMem_erase _ _),h2],?_⟩
    intro x hx y hy
    rcases mem_insert.mp hx with rfl|hx <;> rcases mem_insert.mp hy with rfl|hy
    · simp
    · exact hW _ (h1 hy)
    · rw [hammingDist_comm]; exact hW _ (h1 hx)
    · exact h3 _ hx _ hy
  let d := simplicial_boundary (cone v c) - c
  have off (s) (hs : v ∉ s) : d s = 0 := by
    unfold d
    rw [Pi.sub_apply,sub_eq_zero,simplicial_boundary,sum_eq_single v]
    · simp only [cone,hs, if_true,mem_insert_self,Finset.erase_insert hs]
      change sgn K v s * (sgn K v s * c s) = c s
      rw [← mul_assoc,signSq,one_mul]
    · intro w _ hw
      simp [cone,Ne.symm hw,hs]
    · simp
  have hd : simplicial_boundary d = 0 := by
    rw [show d = simplicial_boundary (cone v c) - c from rfl,bd_sub,hz,sub_zero]
    exact funext (simplicial_boundary_boundary _)
  apply sub_eq_zero.mp
  funext s
  change d s = 0
  by_cases hs : v ∈ s
  · apply cut_inj v d s hs
    have h := congrFun hd (s.erase v)
    unfold simplicial_boundary at h
    rw [sum_eq_single v] at h
    · exact h
    · intro w _ hw
      rw [off _ (by simp [Ne.symm hw])]
      simp
    · simp
  exact off s hs

/- Delete outer vertices, trimming their link fillings before lifting them.
The remaining inner ball cones at any neighbor of the origin. -/
private lemma outer_fill (hn : r < n) (hr : 3 ≤ r) (v : Fin n → Bool)
    (W : Cell n) (hW : W ⊆ link r univ v)
    (hin : ∀ x, x ≠ v → hammingDist v x < r → x ∈ W)
    (c : Cell n → K) (hc : supported r (2^r-1) W c) (hz : simplicial_boundary c = 0)
    (hl : ∀ w, hammingDist v w = r → ∃ b, supported r (2^r-1) (link r (link r univ v) w) b ∧
      simplicial_boundary b = cut w c) :
    ∃ b, supported r (2^r-1+1) W b ∧ simplicial_boundary b = c := by
  have hp : 2^3 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  induction W using Finset.strongInductionOn generalizing c with
  | _ W ih =>
    by_cases out : ∃ w ∈ W, hammingDist v w = r
    · obtain ⟨w,hw,hd⟩ := out
      obtain ⟨u,hu,he⟩ := hl w hd
      have sub : ∀ s, simplicial_boundary u s ≠ 0 → s ⊆ link r W w := by
        rw [he]
        have hc' : supported r (2^r-2+1) W c := by rwa [show 2^r-2+1 = 2^r-1 by omega]
        exact fun s hs => (su_cut w hc' s hs).1
      have sz : 2^r-1 = 2^r-3+2 := by omega
      rw [sz] at hu
      obtain ⟨g,hg,hge⟩ := restrict _ _ (2^r-3) (triple_small hn (by omega) v w hd) _ hu sub
      rw [← sz] at hg
      have hsh := shrink hw hc hg (hge.trans he)
      let t := cone w g
      have ht : supported r (2^r-1+1) W t := su_cone hw hg
      have next : ∀ x, hammingDist v x = r →
          ∃ b, supported r (2^r-1) (link r (link r univ v) x) b ∧
            simplicial_boundary b = cut x (c + simplicial_boundary t) := by
        intro x hd'
        obtain ⟨u,hu,he⟩ := hl x hd'
        refine ⟨u - cut x t,?_,?_⟩
        · intro s hh
          by_cases h : u s = 0
          · obtain ⟨h1,h2⟩ := su_cut x ht s (by intro hh'; simp [h,hh'] at hh)
            exact ⟨h1.trans (link_sub x hW),h2⟩
          · exact hu s h
        · rw [bd_sub,he]
          funext s
          rw [Pi.sub_apply,bd_cut]
          simp only [cut,Pi.add_apply,mul_add]
          split <;> ring
      have hi : ∀ x, x ≠ v → hammingDist v x < r → x ∈ W.erase w := by
        intro x hx hlt
        exact mem_erase.mpr ⟨fun h => hlt.ne (h.symm ▸ hd),hin x hx hlt⟩
      have z : simplicial_boundary (c + simplicial_boundary t) = 0 := by
        rw [bd_add,hz,zero_add]
        exact funext (simplicial_boundary_boundary _)
      obtain ⟨a,ha,hae⟩ := ih _ (erase_ssubset hw) ((erase_subset _ _).trans hW) hi _ hsh z next
      refine ⟨a - t,?_,?_⟩
      · intro s h
        by_cases h' : a s = 0
        · exact ht s (by intro hh; simp [hh,h'] at h)
        · obtain ⟨h1,h2⟩ := ha s h'
          exact ⟨h1.trans (erase_subset _ _),h2⟩
      · rw [bd_sub,hae]
        exact add_sub_cancel_right c (simplicial_boundary t)
    · let i : Fin n := ⟨0,by omega⟩
      let y := fun j => if j = i then !(v j) else v j
      have hy : hammingDist v y = 1 := by
        have eq : univ.filter (fun j => v j ≠ y j) = {i} := by
          ext j
          by_cases h : j = i <;> simp [y,h]
        rw [hammingDist,eq,card_singleton]
      apply cone_fill (hin y (hammingDist_pos.mp (by omega : 0 < hammingDist v y)).symm
        (by omega)) _ hc hz
      intro x hx
      have hle := (mem_filter.mp (hW hx)).2
      have hne : hammingDist v x ≠ r := fun h => out ⟨x,hx,h⟩
      have htri := hammingDist_triangle y v x
      rw [hammingDist_comm y v,hy] at htri
      omega

/- A maximal facet through two outer vertices reads their two local
coefficients without any contribution from a boundary. -/
private lemma align (hp : PairGeneration n r K) (ht : TripleFacet n r)
    {z : Face n → Face n → K} (hz : rep n r K z) (v : Fin n → Bool) (c : Face n → K)
    (hc : ∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r)
    (hcy : ∀ τ : Face n, v ∈ τ → τ.card = 2 ^ r - 1 → simplicial_boundary c τ = 0) :
    ∃ (α : Face n → K) (b : (Fin n → Bool) → Face n → K),
      (∀ S, α S ≠ 0 → is_hypercube_rips_section n r S ∧ v ∈ S) ∧
      (∀ w, hammingDist v w = r → ∀ s, b w s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1) ∧
      ∀ w, hammingDist v w = r → ∀ F : Face n, v ∈ F → w ∈ F → F.card = 2 ^ r →
        c F - (∑ S, α S * z S F) = simplicial_boundary (b w) F := by
  classical
  choose! a b ha hb he using fun w hd => hp z hz v w hd c hc (fun τ hv _ => hcy τ hv)
  have agree (S) (hS : is_hypercube_rips_section n r S) (hv : v ∈ S)
      (w) (hw : w ∈ S) (x) (hx : x ∈ S) (hdw : hammingDist v w = r)
      (hdx : hammingDist v x = r) : a w S = a x S := by
    obtain ⟨F,hvF,hwF,hxF,hsub,hcard,hface,hmax,hpriv⟩ := ht S hS v hv w hw x hx hdw hdx
    have aux (y) (hy : y ∈ F) (hd : hammingDist v y = r) : c F = a y S * z S F := by
      have e := he y hd F hvF hy hcard
      rw [CubeCoefficient.read hz (fun T h => (ha y hd T h).1) S hpriv,
        CubeCoefficient.vanish (fun s h => (hb y hd s h).1) hmax,sub_eq_zero] at e
      exact e
    exact mul_right_cancel₀ (((hz S hS).1 F).mpr ⟨hsub,hcard,hface⟩)
      ((aux w hwF hdw).symm.trans (aux x hxF hdx))
  let P := fun S : Face n => ∃ w ∈ S, hammingDist v w = r
  choose! t ht' using fun S (h : P S) => (show ∃ w ∈ S, hammingDist v w = r from h)
  let α := fun S => if P S then a (t S) S else 0
  have hα (S) (h : α S ≠ 0) : is_hypercube_rips_section n r S ∧ v ∈ S := by
    by_cases hs : P S
    · have h' := ha (t S) (ht' S hs).2 S (by simpa [α,hs] using h)
      exact ⟨h'.1,h'.2.1⟩
    · simp [α,hs] at h
  refine ⟨α,b,hα,hb,?_⟩
  intro w hd F hv hw hcard
  rw [← he w hd F hv hw hcard]
  congr 1
  apply sum_congr rfl
  intro S _
  by_cases hS : is_hypercube_rips_section n r S
  · by_cases h : z S F = 0
    · simp [h]
    · have sub := (((hz S hS).1 F).mp h).1
      have hs : P S := ⟨w,sub hw,hd⟩
      have e := agree S hS (sub hv) (t S) (ht' S hs).1 w (sub hw) (ht' S hs).2 hd
      simp [α,hs,e]
  · have h₁ : α S = 0 := Classical.byContradiction fun h => hS (hα S h).1
    have h₂ : a w S = 0 := Classical.byContradiction fun h => hS (ha w hd S h).1
    simp [h₁,h₂]

private lemma linear_bd (z : Face n → Face n → K) (a : Face n → K) (τ : Face n) :
    simplicial_boundary (fun F => ∑ S, a S * z S F) τ =
      ∑ S, a S * simplicial_boundary (z S) τ := by
  simp only [simplicial_boundary,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∉ τ
  · simp only [if_pos h]
    exact sum_congr rfl fun S _ => mul_left_comm _ _ _
  · simp [h]

lemma residual {z : Face n → Face n → K} (hz : rep n r K z)
    (P : Face n → Prop) {c α : Face n → K}
    (hc : ∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r)
    (hcy : ∀ τ : Face n, P τ → τ.card = 2 ^ r - 1 → simplicial_boundary c τ = 0)
    (hα : ∀ S, α S ≠ 0 → is_hypercube_rips_section n r S) :
    let u := fun F => c F - ∑ S, α S * z S F
    supported r (2^r) univ u ∧
      ∀ τ : Face n, P τ → τ.card = 2 ^ r - 1 → simplicial_boundary u τ = 0 := by
  intro u
  constructor
  · apply mem_su.mpr
    intro s hs
    have hfact : s ∈ cube_rips_faces n r ∧ s.card = 2^r := by
      by_contra hf
      have zc : c s = 0 := Classical.byContradiction (fun h' => hf (hc _ h'))
      have zh (S) : α S * z S s = 0 := by
        by_cases h : α S = 0
        · simp [h]
        have z0 : z S s = 0 := by
          by_contra h'
          obtain ⟨_,hc1,hf1⟩ := ((hz S (hα S h)).1 s).mp h'
          exact hf ⟨hf1,hc1⟩
        simp [z0]
      simp [u,zc,zh] at hs
    exact ⟨mem_filter.mpr ⟨hfact.1,subset_univ _⟩,hfact.2⟩
  · intro τ hv hτ
    change simplicial_boundary (c - fun F => ∑ S, α S * z S F) τ = 0
    rw [bd_sub,Pi.sub_apply,hcy τ hv hτ,linear_bd]
    rw [sum_eq_zero,sub_zero]
    intro S _
    by_cases h : α S = 0
    · rw [h,zero_mul]
    rw [(hz S (hα S h)).2 τ hτ,mul_zero]

private lemma outer_cuts (hr : 3 ≤ r) (v : Fin n → Bool) {u : Face n → K}
    (hu : supported r (2^r) univ u) (b : (Fin n → Bool) → Face n → K)
    (hb : ∀ w, hammingDist v w = r → ∀ s, b w s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r + 1)
    (he : ∀ w, hammingDist v w = r → ∀ F : Face n, v ∈ F → w ∈ F → F.card = 2 ^ r →
      u F = simplicial_boundary (b w) F) :
    ∀ w, hammingDist v w = r → ∃ g, supported r (2^r-1) (link r (link r univ v) w) g ∧
      simplicial_boundary g = cut w (cut v u) := by
  intro w hd
  have hpow : 2^3 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  have su : supported r (2^r+1) univ (b w) := mem_su.mpr (by simpa using hb w hd)
  have hvb : supported r (2^r-1+1) (link r univ v) (cut v (b w)) := by
    rw [show 2^r-1+1 = 2^r by omega]
    exact su_cut v su
  refine ⟨cut w (cut v (b w)),su_cut w hvb,?_⟩
  have eq (F : Face n) (hv : v ∈ F) (hw : w ∈ F) : u F = simplicial_boundary (b w) F := by
    by_cases h : F.card = 2 ^ r
    · exact he w hd F hv hw h
    have z1 : u F = 0 := Classical.byContradiction (fun h' => h (hu _ h').2.1)
    have z2 : simplicial_boundary (b w) F = 0 :=
      Classical.byContradiction (fun h' => h (su_bd su _ h').2.1)
    exact z1.trans z2.symm
  funext s
  have h := eq (insert v (insert w s)) (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _))
  rw [bd_cut]
  by_cases hw : w ∉ s
  · simp only [cut,if_pos hw,bd_cut,h]
    split <;> ring
  · simp only [cut,if_neg hw,neg_zero]

theorem generation (n r : ℕ) (hr : 3 ≤ r) (hn : r < n) (K : Type*) [Field K]
    [LinearOrder (Fin n → Bool)] (hp : PairGeneration n r K) (ht : TripleFacet n r) :
    hypercube_rips_star_generation n r K := by
  intro z hz v c hc hcy
  obtain ⟨α,b,hα,hb,he⟩ := align hp ht hz v c hc hcy
  let u := fun F => c F - ∑ S, α S * z S F
  obtain ⟨hu,hu'⟩ := residual hz (fun τ => v ∈ τ) (α := α) hc hcy (fun S h => (hα S h).1)
  have hpow : 2^3 ≤ 2^r := Nat.pow_le_pow_right (by decide) hr
  have eq : 2^r-1+1 = 2^r := by omega
  have su : supported r (2^r-1+1) univ u := by rw [eq]; exact hu
  have cycle : simplicial_boundary (cut v u) = 0 := by
    funext s
    have z0 : simplicial_boundary u (insert v s) = 0 := by
      by_contra h
      exact h (hu' _ (mem_insert_self _ _) (su_bd su _ h).2.1)
    rw [bd_cut]
    simp [cut,z0]
  obtain ⟨g,hg,hge⟩ := outer_fill hn hr v _ (Subset.refl _)
    (fun x hx hl => mem_filter.mpr ⟨mem_erase.mpr ⟨hx,mem_univ _⟩,hl.le⟩)
    _ (su_cut v su) cycle (outer_cuts hr v hu b hb he)
  rw [eq] at hg
  let t := cone v g
  have htg : cut v t = g := cut_cone _ _ (fun s hs => by
    by_contra hf
    exact (notMem_erase _ _) (mem_filter.mp ((hg s hf).1 hs)).1)
  have hst : supported r (2^r+1) univ t := su_cone (mem_univ _) hg
  refine ⟨α,0-t,hα,?_,?_⟩
  · intro s hs
    have ht' : t s ≠ 0 := by simpa using hs
    exact ⟨(mem_filter.mp (mem_su.mp hst s ht').1).1,(hst s ht').2.1⟩
  · intro F hv _
    have hcut : cut v (u - simplicial_boundary (0-t)) = 0 := by
      rw [cut_sub,bd_sub,cut_sub]
      funext s
      have h := bd_cut v t s
      rw [htg,hge] at h
      have h0 : simplicial_boundary (0 : Face n → K) = 0 := by
        funext a; simp [simplicial_boundary]
      rw [h0,show cut v (0 : Face n → K) = 0 by funext a; simp [cut]]
      simp only [Pi.sub_apply,Pi.zero_apply]
      rw [h]
      ring
    exact sub_eq_zero.mp (cut_inj v _ F hv (congrFun hcut _))

end RipsStar
end

section
-- The private detector and its verifications are from hypercube_rips_private_pair_facet
-- (OP-4251). The choice of its three free coordinates now handles two distance-r pairs.
namespace CubeTripleFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {x y v : Fin n → Bool}

/-- Number of mismatches on one block of free coordinates. -/
private def mism (A : Finset (Fin n)) (x y : Fin n → Bool) :=
  (A.filter (fun j => x j ≠ y j)).card

private lemma mism_le (A : Finset (Fin n)) (x y : Fin n → Bool) :
    mism A x y ≤ A.card :=
  card_le_card (filter_subset _ _)

private lemma mism_congr (A : Finset (Fin n)) (x : Fin n → Bool)
    (h : ∀ j ∈ A, y j = v j) : mism A x y = mism A x v := by
  unfold mism
  congr 1
  exact filter_congr fun j hj => by rw [h j hj]

private lemma mism_split (hu : I = J ∪ K) (hd : Disjoint J K) (x y : Fin n → Bool) :
    mism I x y = mism J x y + mism K x y := by
  unfold mism
  rw [hu, filter_union, card_union_of_disjoint (hd.mono (filter_subset _ _) (filter_subset _ _))]

private lemma mism_dist (A : Finset (Fin n)) (x y : Fin n → Bool) :
    mism A x y ≤ hammingDist x y ∧
      (mism A x y = hammingDist x y ↔ ∀ i ∉ A, x i = y i) := by
  let D (U : Finset (Fin n)) := U.filter fun j => x j ≠ y j
  have sub : D A ⊆ D univ := fun _ hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
  change (D A).card ≤ (D univ).card ∧ ((D A).card = (D univ).card ↔ _)
  refine ⟨card_le_card sub, ?_, ?_⟩
  · intro h i hi
    by_contra hne
    have hm : i ∈ D A := (eq_of_subset_of_card_le sub h.ge).symm ▸
      (show i ∈ D univ from mem_filter.mpr ⟨mem_univ _,hne⟩)
    exact hi (mem_filter.mp hm).1
  · intro h
    refine congrArg Finset.card (Subset.antisymm sub ?_)
    intro i hi
    have hi' := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨by by_contra hn; exact hi' (h i hn), hi'⟩

private lemma parity_mism (A : Finset (Fin n)) (x y : Fin n → Bool) :
    Even (mism A x y) ↔
      decide (Even (A.filter (fun i => x i)).card) =
      decide (Even (A.filter (fun i => y i)).card) := by
  let X := A.filter fun i => x i = true
  let Y := A.filter fun i => y i = true
  have split : A.filter (fun i => x i ≠ y i) = (X \ Y) ∪ (Y \ X) := by
    ext i
    simp only [X, Y, mem_filter, mem_union, mem_sdiff]
    cases x i <;> cases y i <;> simp
  have hx : (X \ Y).card + (X ∩ Y).card = X.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter X Y), sdiff_union_inter]
  have hy : (Y \ X).card + (X ∩ Y).card = Y.card := by
    rw [inter_comm, ← card_union_of_disjoint (disjoint_sdiff_inter Y X), sdiff_union_inter]
  rw [decide_eq_decide, mism, split, card_union_of_disjoint disjoint_sdiff_sdiff]
  change Even ((X \ Y).card + (Y \ X).card) ↔ (Even X.card ↔ Even Y.card)
  simp only [Nat.even_iff]
  omega

private lemma mism_even_pair (hx : Even (mism I v x)) (hy : Even (mism I v y)) :
    Even (mism I x y) :=
  (parity_mism I x y).mpr (((parity_mism I v x).mp hx).symm.trans ((parity_mism I v y).mp hy))

private def toggle (B : Finset (Fin n)) (v : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ B then !(v i) else v i

private lemma toggle_twice (A : Finset (Fin n)) (v : Fin n → Bool) :
    toggle A (toggle A v) = v := by
  funext i
  by_cases hi : i ∈ A <;> simp [toggle,hi]

private lemma toggle_off (h : J ⊆ I) (v : Fin n → Bool) :
    ∀ i ∉ I, toggle J v i = v i := by
  intro i hi
  simp [toggle, show i ∉ J from fun hj => hi (h hj)]

private lemma toggle_count (h : J ⊆ I) (v : Fin n → Bool) :
    mism I v (toggle J v) = J.card := by
  unfold mism
  congr 1
  ext i
  by_cases hi : i ∈ J
  · simp [toggle, hi, h hi]
  simp [toggle, hi]

private lemma toggle_parity (h : J ⊆ I) (v x : Fin n → Bool) :
    Even (mism I v (toggle J x)) ↔ (Even (mism I v x) ↔ Even J.card) := by
  rw [← toggle_count h x, parity_mism, parity_mism, parity_mism]
  generalize decide (Even (I.filter (fun i => v i)).card) = b
  generalize decide (Even (I.filter (fun i => x i)).card) = c
  generalize decide (Even (I.filter (fun i => toggle J x i)).card) = d
  cases b <;> cases c <;> cases d <;> decide

private lemma toggle_parity_sub (h : J ⊆ I) (v x : Fin n → Bool) :
    Even (mism J v (toggle I x)) ↔ (Even (mism J v x) ↔ Even J.card) := by
  have e : mism J v (toggle I x) = mism J v (toggle J x) := by
    apply mism_congr
    intro i hi
    simp [toggle, hi, h hi]
  rw [e]
  exact toggle_parity (Subset.refl _) _ _

/-- Normalize a section at the specified vertex. The parameter k is 0
for a full subcube and 1 for a parity class. -/
private def centered (I : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :=
  univ.filter fun x : Fin n → Bool =>
    (∀ i ∉ I, x i = v i) ∧ (k = 1 → Even (mism I v x))

private lemma centered_mem :
    x ∈ centered I v k ↔ (∀ i ∉ I, x i = v i) ∧ (k = 1 → Even (mism I v x)) := by
  simp only [centered,mem_filter,mem_univ,true_and]

private lemma normalize (S : Finset (Fin n → Bool)) (hs : is_hypercube_rips_section n r S)
    (v : Fin n → Bool) (hv : v ∈ S) :
    ∃ I : Finset (Fin n), ∃ k : ℕ, (k = 0 ∨ k = 1 ∧ Even r) ∧
      I.card = r + 1 + k ∧ S = centered I v k := by
  rcases hs with ⟨I,w,hI,rfl⟩ | ⟨he,I,w,p,hI,rfl⟩
  · refine ⟨I,0,Or.inl rfl,hI,?_⟩
    have hv' := (mem_filter.mp hv).2
    ext x
    simp only [centered_mem, mem_filter, mem_univ, true_and, Nat.zero_ne_one,
      false_implies, and_true]
    exact forall_congr' fun i => imp_congr_right fun hi => by rw [hv' i hi]
  · refine ⟨I,1,Or.inr ⟨rfl,he⟩,by omega,?_⟩
    obtain ⟨hv',hp⟩ := (mem_filter.mp hv).2
    ext x
    simp only [centered_mem, mem_filter, mem_univ, true_and, true_implies, parity_mism]
    exact and_congr (forall_congr' fun i => imp_congr_right fun hi => by rw [hv' i hi])
      (by rw [hp, eq_comm])

/-- Fix the parity on three of the free coordinates. -/
private def detector (I J : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :=
  (centered I v k).filter fun x => Even (mism J v x)

private lemma detector_mem (hu : I = J ∪ K) (hd : Disjoint J K) :
    x ∈ detector I J v k ↔ (∀ i ∉ I, x i = v i) ∧
      Even (mism J v x) ∧ (k = 1 → Even (mism K v x)) := by
  rw [detector, mem_filter, centered_mem, mism_split hu hd, Nat.even_add]
  tauto

end CubeTripleFacet

namespace CubeTripleFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {x y v : Fin n → Bool}

private lemma detector_card (hS : is_hypercube_rips_section n r (centered I v k))
    (hk : k = 0 ∨ k = 1 ∧ Even r) (hI : I.card = r + 1 + k)
    (hJ : J ⊆ I) (hc : J.card = 3) :
    (detector I J v k).card = 2 ^ r := by
  let P := fun x => Even (mism J v x)
  let S := centered I v k
  have hmem (x) (hx : x ∈ S) : toggle I x ∈ S := by
    obtain ⟨ho,he⟩ := centered_mem.mp hx
    apply centered_mem.mpr
    refine ⟨fun i hi => (toggle_off (Subset.refl _) x i hi).trans (ho i hi), ?_⟩
    intro h
    have even : Even I.card := by
      rw [hI,h]
      exact (hk.resolve_left (by omega)).2.add even_two
    rw [toggle_parity (Subset.refl _)]
    exact iff_of_true (he h) even
  have inv (x) : P (toggle I x) ↔ ¬P x := by
    unfold P
    rw [toggle_parity_sub hJ,hc]
    norm_num
  have eq : (S.filter P).card = (S.filter (fun x => ¬P x)).card := by
    refine card_bij (fun x _ => toggle I x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hs,hp⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hmem x hs, fun h => (inv x).mp h hp⟩
    · intro x _ y _ e
      simpa only [toggle_twice] using congrArg (toggle I) e
    · intro y hy
      obtain ⟨hs,hp⟩ := mem_filter.mp hy
      exact ⟨toggle I y,mem_filter.mpr ⟨hmem y hs,(inv y).mpr hp⟩,toggle_twice I y⟩
  have sum := card_filter_add_card_filter_not (s := S) P
  have card : S.card = 2 ^ (r + 1) := hypercube_rips_section_card n r S hS
  rw [pow_succ] at card
  change (S.filter P).card = _
  omega

/-- A block either has no parity condition (k = 0), or has odd size
and fixed parity (k = 1). Its diameter is the size minus k. -/
private lemma block_diam (h : k = 0 ∨ k = 1 ∧ ¬Even I.card)
    (hx : k = 1 → Even (mism I v x)) (hy : k = 1 → Even (mism I v y)) :
    mism I x y + k ≤ I.card := by
  have hl := mism_le I x y
  rcases h with h|⟨h,hn⟩
  · omega
  have he := mism_even_pair (hx h) (hy h)
  exact by subst k; exact Nat.succ_le_of_lt (lt_of_le_of_ne hl (fun e => hn (e ▸ he)))

private lemma detector_face (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ ¬Even K.card)
    (hc : J.card + K.card = r + 1 + k) (v : Fin n → Bool) :
    detector I J v k ∈ cube_rips_faces n r := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_⟩
  intro x hx y hy
  obtain ⟨hxo,hxj,hxk⟩ := (detector_mem hu hd).mp hx
  obtain ⟨hyo,hyj,hyk⟩ := (detector_mem hu hd).mp hy
  have h1 := block_diam (k:=1) (I:=J) (Or.inr ⟨rfl,by rw [hj]; norm_num⟩)
    (fun _ => hxj) (fun _ => hyj)
  have h2 := block_diam hk hxk hyk
  rw [← (mism_dist I x y).2.mpr (fun i hi => (hxo i hi).trans (hyo i hi).symm),
    mism_split hu hd]
  omega

/-- Complement a block, restoring one bit if the parity requires it.
The lower bound on distance is strict for points of the wrong parity. -/
private lemma block_far (h : k = 0 ∨ k = 1 ∧ ¬Even I.card) (v x : Fin n → Bool) :
    ∃ y : Fin n → Bool, (k = 1 → Even (mism I v y)) ∧
      I.card ≤ mism I x y + k ∧
      (I.card = mism I x y + k → k = 1 → Even (mism I v x)) := by
  rcases h with rfl|⟨rfl,ho⟩
  · exact ⟨toggle I x,by simp,by rw [toggle_count (Subset.refl _)]; omega,by simp⟩
  by_cases he : Even (mism I v x)
  · have hp : 0 < I.card := by
      by_contra! hle
      exact ho (by rw [show I.card = 0 by omega]; norm_num)
    obtain ⟨i,hi⟩ := card_pos.mp hp
    have he' : Even (I.erase i).card := by
      rw [card_erase_of_mem hi]
      rw [Nat.even_iff] at ho ⊢
      omega
    refine ⟨toggle (I.erase i) x, fun _ => ?_, ?_, fun _ _ => he⟩
    · rw [toggle_parity (erase_subset _ _)]
      exact iff_of_true he he'
    · rw [toggle_count (erase_subset _ _),card_erase_of_mem hi]
      omega
  · refine ⟨toggle I x,fun _ => ?_,?_,?_⟩
    · rw [toggle_parity (Subset.refl _)]
      exact iff_of_false he ho
    · rw [toggle_count (Subset.refl _)]
      omega
    rw [toggle_count (Subset.refl _)]
    omega

private lemma detector_maximal (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ ¬Even K.card)
    (hc : J.card + K.card = r + 1 + k) (v x : Fin n → Bool)
    (h : insert x (detector I J v k) ∈ cube_rips_faces n r) :
    x ∈ detector I J v k := by
  obtain ⟨a,ha,la,ea⟩ := block_far (k:=1) (I:=J)
    (Or.inr ⟨rfl,by rw [hj]; norm_num⟩) v x
  obtain ⟨b,hb,lb,eb⟩ := block_far hk v x
  let y : Fin n → Bool := fun i => if i ∈ J then a i else if i ∈ K then b i else v i
  have yj (i) (hi : i ∈ J) : y i = a i := by simp [y,hi]
  have yk (i) (hi : i ∈ K) : y i = b i := by
    simp [y,hi,show i ∉ J from fun hJ => disjoint_left.mp hd hJ hi]
  have yo (i) (hi : i ∉ I) : y i = v i := by
    rw [hu, mem_union,not_or] at hi
    simp [y,hi]
  have hy : y ∈ detector I J v k := by
    rw [detector_mem hu hd,mism_congr J v yj,mism_congr K v yk]
    exact ⟨yo,ha rfl,hb⟩
  have hupp : hammingDist x y ≤ r :=
    (mem_filter.mp h).2 x (mem_insert_self _ _) y (mem_insert_of_mem hy)
  have hl := (mism_dist I x y).1
  have he : mism I x y = mism J x a + mism K x b := by
    rw [mism_split hu hd,mism_congr J x yj,mism_congr K x yk]
  have outside := (mism_dist I x y).2.mp (by omega)
  exact (detector_mem hu hd).mpr ⟨fun i hi => (outside i hi).trans (yo i hi),
    ea (by omega) rfl,eb (by omega)⟩

end CubeTripleFacet

namespace CubeTripleFacet

open Finset

variable {n r k : ℕ} {I J K : Finset (Fin n)} {v : Fin n → Bool}

private lemma detector_base (I J : Finset (Fin n)) (v : Fin n → Bool) (k : ℕ) :
    v ∈ detector I J v k := by
  simp [detector,centered_mem,mism]

private lemma detector_toggle (hu : I = J ∪ K) (hd : Disjoint J K)
    (v : Fin n → Bool) (B : Finset (Fin n))
    (h : (B ⊆ J ∧ Even B.card) ∨ (B ⊆ K ∧ (k = 1 → Even B.card))) :
    toggle B v ∈ detector I J v k := by
  have hBI : B ⊆ I := by
    rw [hu]
    rcases h with h|h
    · exact fun _ hi => mem_union.mpr (.inl (h.1 hi))
    exact fun _ hi => mem_union.mpr (.inr (h.1 hi))
  rw [detector_mem hu hd]
  refine ⟨toggle_off hBI v,?_⟩
  rcases h with ⟨hJ,hc⟩|⟨hK,hc⟩
  · have same : ∀ i ∈ K, toggle B v i = v i := by
      intro i hi
      simp [toggle, show i ∉ B from fun hb => disjoint_left.mp hd (hJ hb) hi]
    rw [toggle_count hJ, mism_congr K v same]
    simp [hc,mism]
  have same : ∀ i ∈ J, toggle B v i = v i := by
    intro i hi
    simp [toggle, show i ∉ B from fun hb => disjoint_left.mp hd hi (hK hb)]
  rw [toggle_count hK,mism_congr J v same]
  exact ⟨by simp [mism],hc⟩

private lemma detector_varies (hu : I = J ∪ K) (hd : Disjoint J K)
    (hj : J.card = 3) (hk : k = 0 ∨ k = 1 ∧ 3 ≤ K.card)
    (v : Fin n → Bool) (i : Fin n) (hi : i ∈ I) :
    ∃ x ∈ detector I J v k, x i ≠ v i := by
  have hpair (A : Finset (Fin n)) (hia : i ∈ A) (hA : 1 < A.card) :
      ∃ B ⊆ A, i ∈ B ∧ Even B.card := by
    obtain ⟨j,hj,hne⟩ := exists_mem_ne hA i
    exact ⟨{j,i}, insert_subset hj (singleton_subset_iff.mpr hia), by simp,
      by rw [card_pair hne]; exact even_two⟩
  suffices ∃ B : Finset (Fin n), i ∈ B ∧ ((B ⊆ J ∧ Even B.card) ∨
      (B ⊆ K ∧ (k = 1 → Even B.card))) by
    obtain ⟨B,hB,h⟩ := this
    exact ⟨_,detector_toggle hu hd v B h,by simp [toggle,hB]⟩
  rw [hu,mem_union] at hi
  rcases hi with hi|hi
  · obtain ⟨B,hB,hiB,he⟩ := hpair J hi (by omega)
    exact ⟨B,hiB,.inl ⟨hB,he⟩⟩
  rcases hk with rfl|⟨_,hK⟩
  · exact ⟨{i},by simp,.inr ⟨singleton_subset_iff.mpr hi,by simp⟩⟩
  obtain ⟨B,hB,hiB,he⟩ := hpair K hi (by omega)
  exact ⟨B,hiB,.inr ⟨hB,fun _ => he⟩⟩

/-- The varying coordinates identify the free set. A single-bit change
in the unrestricted second block rules out a larger parity section. -/
private lemma detector_private (hu : I = J ∪ K) (hd : Disjoint J K) (hj : J.card = 3)
    (hk : k = 0 ∨ k = 1 ∧ 3 ≤ K.card) (hne : 0 < K.card) (hc : I.card = r + 1 + k)
    (v : Fin n → Bool) (T : Finset (Fin n → Bool)) (ht : is_hypercube_rips_section n r T)
    (h : detector I J v k ⊆ T) : T = centered I v k := by
  obtain ⟨A,l,hl,ha,rfl⟩ := normalize T ht v (h (detector_base I J v k))
  have sub : I ⊆ A := by
    intro i hi
    obtain ⟨x,hx,hne⟩ := detector_varies hu hd hj hk v i hi
    by_contra hn
    exact hne ((centered_mem.mp (h hx)).1 i hn)
  have eq : k = l := by
    have hle := card_le_card sub
    by_contra he
    have hk0 : k = 0 := by omega
    have hl1 : l = 1 := by omega
    obtain ⟨i,hi⟩ := card_pos.mp hne
    have hiA : i ∈ A := sub (by rw [hu]; exact mem_union.mpr (.inr hi))
    have hx : toggle {i} v ∈ detector I J v k :=
      detector_toggle hu hd v _ (.inr ⟨singleton_subset_iff.mpr hi,by simp [hk0]⟩)
    have bad := (centered_mem.mp (h hx)).2 hl1
    rw [toggle_count (singleton_subset_iff.mpr hiA),card_singleton] at bad
    norm_num at bad
  rw [← eq,← eq_of_subset_of_card_le sub (by omega)]

private lemma two_mism {w : Fin n → Bool} {i : Fin n} {B : Finset (Fin n)}
    (hi : v i = w i) (hc : B.card = 2) (hb : ∀ j ∈ B, v j ≠ w j) :
    Even (mism (insert i B) v w) := by
  have hall : B.filter (fun j => v j ≠ w j) = B := filter_eq_self.mpr hb
  rw [mism, filter_insert, if_neg (not_not.mpr hi), hall, hc]
  exact even_two

private lemma select_three (I : Finset (Fin n)) (v w x : Fin n → Bool)
    (hI : I.card = r + 1 + k) (hr : 3 + k ≤ r)
    (hw : mism I v w = r) (hx : mism I v x = r) :
    ∃ J ⊆ I, J.card = 3 ∧ Even (mism J v w) ∧ Even (mism J v x) := by
  let W := I.filter fun i => v i ≠ w i
  let X := I.filter fun i => v i ≠ x i
  change W.card = r at hw
  change X.card = r at hx
  have sw : W ⊆ I := filter_subset _ _
  have sx : X ⊆ I := filter_subset _ _
  have two : 2 ≤ (W ∩ X).card := by
    have := card_le_card (union_subset sw sx)
    have he := card_union_add_card_inter W X
    omega
  by_cases h : ∃ i ∈ I, v i = w i ∧ v i = x i
  · obtain ⟨i,hi,hiw,hix⟩ := h
    obtain ⟨B,hB,hb⟩ := exists_subset_card_eq two
    have bw : ∀ j ∈ B, v j ≠ w j :=
      fun j hj => (mem_filter.mp (mem_inter.mp (hB hj)).1).2
    have bx : ∀ j ∈ B, v j ≠ x j :=
      fun j hj => (mem_filter.mp (mem_inter.mp (hB hj)).2).2
    have hin : i ∉ B := fun hbi => bw i hbi hiw
    exact ⟨insert i B,insert_subset hi (fun j hj => sw (mem_inter.mp (hB hj)).1),
      by rw [card_insert_of_notMem hin,hb], two_mism hiw hb bw, two_mism hix hb bx⟩
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (I \ W).card by rw [card_sdiff_of_subset sw]; omega)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (I \ X).card by rw [card_sdiff_of_subset sx]; omega)
  obtain ⟨l,hl⟩ := card_pos.mp (show 0 < (W ∩ X).card by omega)
  obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨hlw,hlx⟩ := mem_inter.mp hl
  have hiw : v i = w i := by
    by_contra he
    exact hi' (mem_filter.mpr ⟨hi,he⟩)
  have hjx : v j = x j := by
    by_contra he
    exact hj' (mem_filter.mpr ⟨hj,he⟩)
  have hix : v i ≠ x i := fun he => h ⟨i,hi,hiw,he⟩
  have hjw : v j ≠ w j := fun he => h ⟨j,hj,he,hjx⟩
  have hij : i ≠ j := fun he => hjw (by rw [← he]; exact hiw)
  have hil : i ≠ l := fun he => hi' (by rw [he]; exact hlw)
  have hjl : j ≠ l := fun he => hj' (by rw [he]; exact hlx)
  refine ⟨{i,j,l},insert_subset hi (insert_subset hj (singleton_subset_iff.mpr (sw hlw))),?_,?_,?_⟩
  · have hn : i ∉ ({j,l} : Finset (Fin n)) := by simp [hij,hil]
    rw [card_insert_of_notMem hn,card_pair hjl]
  · apply two_mism hiw (card_pair hjl)
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact hjw
    · exact (mem_filter.mp hlw).2
  · rw [insert_comm i j]
    apply two_mism hjx (card_pair hil)
    intro q hq
    simp only [mem_insert,mem_singleton] at hq
    rcases hq with rfl|rfl
    · exact hix
    · exact (mem_filter.mp hlx).2

end CubeTripleFacet

open CubeTripleFacet in
theorem RipsStar.triple_facet {n r : ℕ} (hr : 3 ≤ r) : RipsStar.TripleFacet n r := by
  intro S hS v hv w hw x hx hdw hdx
  obtain ⟨I,k,hk,hI,rfl⟩ := normalize S hS v hv
  have hkr : 3 + k ≤ r := by
    rcases hk with h|⟨h,he⟩
    · omega
    rw [Nat.even_iff] at he
    omega
  have mw : mism I v w = r :=
    ((mism_dist I v w).2.mpr (fun i hi => ((centered_mem.mp hw).1 i hi).symm)).trans hdw
  have mx : mism I v x = r :=
    ((mism_dist I v x).2.mpr (fun i hi => ((centered_mem.mp hx).1 i hi).symm)).trans hdx
  obtain ⟨J,hJ,hj,hwJ,hxJ⟩ := select_three I v w x hI hkr mw mx
  let K := I \ J
  have hu : I = J ∪ K := (Finset.union_sdiff_of_subset hJ).symm
  have hd : Disjoint J K := Finset.disjoint_sdiff
  have hc : J.card + K.card = r + 1 + k :=
    (Finset.card_union_of_disjoint hd).symm.trans (hu.symm ▸ hI)
  have hK : k = 0 ∨ k = 1 ∧ ¬Even K.card ∧ 3 ≤ K.card := by
    rcases hk with h|⟨h,he⟩
    · exact .inl h
    rw [Nat.even_iff] at he ⊢
    omega
  have ho : k = 0 ∨ k = 1 ∧ ¬Even K.card := hK.imp_right fun h => ⟨h.1,h.2.1⟩
  have hs : k = 0 ∨ k = 1 ∧ 3 ≤ K.card := hK.imp_right fun h => ⟨h.1,h.2.2⟩
  exact ⟨detector I J v k,detector_base I J v k,Finset.mem_filter.mpr ⟨hw,hwJ⟩,
    Finset.mem_filter.mpr ⟨hx,hxJ⟩,Finset.filter_subset _ _,
    detector_card hS hk hI hJ hj,detector_face hu hd hj ho hc v,
    detector_maximal hu hd hj ho hc v,detector_private hu hd hj hs (by omega) hI v⟩
end

theorem hypercube_rips_star_of_pair_generation (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (K : Type*) [Field K] [LinearOrder (Fin n → Bool)]
    (hp : RipsStar.PairGeneration n r K) : hypercube_rips_star_generation n r K := by
  exact RipsStar.generation n r hr hn K hp (RipsStar.triple_facet hr)
