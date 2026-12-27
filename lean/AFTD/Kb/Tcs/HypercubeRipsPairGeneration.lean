import AFTD.Prelude
import AFTD.Kb.Tcs.HypercubeRipsBridgeDetection
import AFTD.Kb.Tcs.HypercubeRipsStarOfPairGeneration
import AFTD.Kb.Tcs.RipsFoldedSupportClassification
import AFTD.Kb.Tcs.SimplicialBoundaryBoundary
import AFTD.Kb.Tcs.HypercubeRipsTopBoundaryRestrict
import AFTD.Kb.Tcs.IsHypercubeRipsSection
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CubeRipsFaces
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.RipsDoubleLinkLaterSplit
import AFTD.Kb.Tcs.HypercubeRipsSectionsIndependent
import AFTD.Kb.Tcs.SimplicialBoundary

/-!
# hypercube_rips_pair_generation

Topic: combinatorics   Node: 7a3d19206477

Provenance: helper lemma. Proposed here for OP-4251. See state/campaigns/hypercube_rips_top_parity_basis/support.md.

At any pair of vertices at distance r, every incident cycle on faces of size 2^r agrees, modulo a boundary at that pair, with a combination of the cycles of sections through the pair. The coefficients can be taken in any field.
-/

section
open scoped Classical
namespace RipsCompare
open Finset RipsGate

theorem vary_support {V : Type*} [Fintype V] [DecidableEq V] [LinearOrder V] {K : Type*} [Field K]
    (U : Finset V) (L R : V → Prop) (c : Finset V → K)
    (hcy : ∀ x ∉ U, simplicial_boundary c (insert x U) = 0)
    (hs : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → c (insert x (insert y U)) ≠ 0 →
      (L x ∨ R x) ∧ ¬ (L x ∧ R x))
    {a b : V} (ha : a ∉ U) (hb : b ∉ U) (hab : a ≠ b) (hla : L a) (hrb : R b)
    (hc : c (insert a (insert b U)) ≠ 0) :
    ∃ x ∉ U, ∃ y ∉ U, x ≠ y ∧ L x ∧ R y ∧ c (insert x (insert y U)) ≠ 0 ∧
      (x ≠ a ∨ y ≠ b) := by
  by_contra hn
  let leftOnly : Finset V → Prop := fun F => ∀ x ∈ F, x ∉ U → L x
  let d : Finset V → K := fun F => if leftOnly F then c F else 0
  have agree (x : V) (hx : x ∉ U) (hlx : L x) (y : V) (hd : x ≠ a ∨ y ≠ b) :
      cut y d (insert x U) = cut y c (insert x U) := by
    unfold cut
    by_cases hy : y ∉ insert x U
    · rw [if_pos hy, if_pos hy]
      have hyu : y ∉ U := fun h => hy (mem_insert_of_mem h)
      have hyx : y ≠ x := fun h => hy (mem_insert.mpr (.inl h))
      by_cases he : c (insert y (insert x U)) = 0
      · simp [d,he]
      have hly : L y := (hs y hyu x hx hyx he).1.resolve_right (fun h =>
        hn ⟨x,hx,y,hyu,hyx.symm,hlx,h,by rwa [insert_comm],hd⟩)
      have hl : leftOnly (insert y (insert x U)) := by
        intro z hz hu
        rcases mem_insert.mp hz with rfl|hz
        · exact hly
        rcases mem_insert.mp hz with rfl|hz
        · exact hlx
        · exact (hu hz).elim
      rw [show d (insert y (insert x U)) = c (insert y (insert x U)) from if_pos hl]
    · rw [if_neg hy,if_neg hy]
  have off (x : V) (hx : x ∉ U) (hne : x ≠ a) :
      simplicial_boundary d (insert x U) = 0 := by
    by_cases h : L x
    · rw [← hcy x hx]
      change (∑ y : V, cut y d (insert x U)) = ∑ y : V, cut y c (insert x U)
      exact sum_congr rfl fun y _ => agree x hx h y (.inl hne)
    · change (∑ y : V, cut y d (insert x U)) = 0
      apply sum_eq_zero
      intro y _
      have hl : ¬ leftOnly (insert y (insert x U)) :=
        fun he => h (he x (mem_insert_of_mem (mem_insert_self ..)) hx)
      simp [cut,d,hl]
  have hsg (x : V) (F : Finset V) : sgn K x F ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hd : simplicial_boundary d (insert a U) = 0 := by
    have h := simplicial_boundary_boundary d U
    change (∑ x : V, cut x (simplicial_boundary d) U) = 0 at h
    rw [sum_eq_single_of_mem a (mem_univ a)] at h
    · rw [cut,if_pos ha] at h
      exact (mul_eq_zero.mp h).resolve_left (hsg a U)
    · intro x _ hne
      unfold cut
      split
      next hx => rw [off x hx hne,mul_zero]
      next _ => rfl
  have hz : (∑ y : V, (cut y c (insert a U) - cut y d (insert a U))) = 0 := by
    rw [sum_sub_distrib]
    change simplicial_boundary c (insert a U) - simplicial_boundary d (insert a U) = 0
    rw [hcy a ha,hd,sub_self]
  rw [sum_eq_single_of_mem b (mem_univ b)] at hz
  · have hba : b ∉ insert a U := by simp [hab.symm,hb]
    have hcb : c (insert b (insert a U)) ≠ 0 := by rwa [insert_comm]
    have hl : ¬ leftOnly (insert b (insert a U)) :=
      fun h => (hs b hb a ha hab.symm hcb).2 ⟨h b (mem_insert_self ..) hb,hrb⟩
    simp only [cut,if_pos hba,d,if_neg hl,mul_zero,sub_zero] at hz
    exact mul_ne_zero (hsg b _) hcb hz
  · intro y _ hne
    rw [agree a ha hla y (.inr hne), sub_self]

end RipsCompare
end

section
namespace RipsStar
open Finset RipsGate CubeCoefficient

def BridgeMatch (n r : ℕ) (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] : Prop :=
  ∀ z : Face n → Face n → K, rep n r K z →
    ∀ (v w : Fin n → Bool), hammingDist v w = r → ∀ c : Face n → K,
      (∀ s, c s ≠ 0 → s ∈ cube_rips_faces n r ∧ s.card = 2 ^ r) →
      (∀ τ : Face n, v ∈ τ → w ∈ τ → τ.card = 2 ^ r - 1 → simplicial_boundary c τ = 0) →
      ∃ a : Face n → K,
        (∀ S, a S ≠ 0 → is_hypercube_rips_section n r S ∧ v ∈ S ∧ w ∈ S) ∧
        ∀ F : Face n, v ∈ F → w ∈ F → F.card = 2 ^ r → F ∈ cube_rips_faces n r →
          (∀ x ∈ F, ∀ y ∈ F, (∀ i, v i ≠ w i → x i = y i) → x = y) →
          c F = ∑ S, a S * z S F

theorem pair_of_bridge_match {n r : ℕ} (hr : 3 ≤ r) (hn : r < n) {K : Type*} [Field K]
    [LinearOrder (Fin n → Bool)] (hm : BridgeMatch n r K) : PairGeneration n r K := by
  intro z hz v w hd c hc hcy
  obtain ⟨a,ha,he⟩ := hm z hz v w hd c hc hcy
  let P := fun F : Face n => v ∈ F ∧ w ∈ F
  let u := fun F => c F - ∑ S, a S * z S F
  obtain ⟨hu,hcyu⟩ := residual hz P (α := a) hc (fun τ h => hcy τ h.1 h.2) (fun S h => (ha S h).1)
  let d := fun F => if P F then u F else 0
  have hd0 (F : Face n) (hv : v ∈ F) (hw : w ∈ F) : d F = u F := if_pos ⟨hv,hw⟩
  have hsu (F : Face n) (h : d F ≠ 0) : F ∈ cube_rips_faces n r ∧ F.card = 2 ^ r ∧ v ∈ F ∧ w ∈ F := by
    have hP : P F := by by_contra h'; simp [d,h'] at h
    rw [hd0 F hP.1 hP.2] at h
    obtain ⟨hF,hc'⟩ := mem_su.mp hu F h
    exact ⟨(mem_filter.mp hF).1,hc',hP⟩
  have hcycle (τ : Face n) (hv : v ∈ τ) (hw : w ∈ τ) (hτ : τ.card = 2 ^ r - 1) :
      simplicial_boundary d τ = 0 := by
    refine Eq.trans ?_ (hcyu τ ⟨hv,hw⟩ hτ)
    unfold simplicial_boundary
    apply sum_congr rfl
    intro x _
    rw [hd0 _ (mem_insert_of_mem hv) (mem_insert_of_mem hw)]
  have hzero (F : Face n) (hv : v ∈ F) (hw : w ∈ F) (hcard : F.card = 2 ^ r)
      (hi : ∀ x ∈ F, ∀ y ∈ F, (∀ i, v i ≠ w i → x i = y i) → x = y) : d F = 0 := by
    by_contra h
    have eq := he F hv hw hcard (hsu F h).1 hi
    exact h ((hd0 F hv hw).trans (sub_eq_zero.mpr eq))
  obtain ⟨b,hb,he'⟩ := hypercube_rips_bridge_detection n r hr hn K v w hd d hsu hcycle hzero
  refine ⟨a,b,ha,fun F h => ⟨(hb F h).1,(hb F h).2.1⟩,?_⟩
  intro F hv hw hcard
  exact (hd0 F hv hw).symm.trans (he' F hv hw hcard)

end RipsStar
end

section
open scoped Classical symmDiff
namespace RipsLine
open Finset RipsPattern RipsProp
variable {n r : ℕ}
abbrev Pt (n : ℕ) := Fin n → Bool
abbrev Sheet (n : ℕ) := Finset (Pt n)
abbrev Mask (n : ℕ) := Finset (Fin n)
variable {v w x y : Pt n} {A P Q : Mask n} {F : Sheet n} {f g : Mask n → Mask n}
def pr (v : Pt n) (A : Mask n) (x : Pt n) := diff v x ∩ A
def out (v : Pt n) (A : Mask n) (x : Pt n) := diff v x \ A
@[simp] lemma pr_self (v : Pt n) (A : Mask n) : pr v A v = ∅ := by simp [pr,diff_self]
@[simp] lemma out_self (v : Pt n) (A : Mask n) : out v A v = ∅ := by simp [out,diff_self]
@[simp] lemma pr_end (v w : Pt n) : pr v (diff v w) w = diff v w := by simp [pr]
lemma pr_sub (v : Pt n) (A : Mask n) (x : Pt n) : pr v A x ⊆ A := inter_subset_right
lemma restore (v : Pt n) (A : Mask n) (x : Pt n) :
    pr v A x ∪ out v A x = diff v x := by
  rw [union_comm]; exact sdiff_union_inter _ _
lemma identify (hp : pr v A x = pr v A y) (ho : out v A x = out v A y) : x = y := by
  apply diff_inj v
  rw [← restore v A x,← restore v A y,hp,ho]

lemma parts (v : Pt n) (A : Mask n) (x y : Pt n) :
    (pr v A x ∆ pr v A y).card + (out v A x ∆ out v A y).card = hammingDist x y := by
  have he : pr v A x ∆ pr v A y = (diff v x ∆ diff v y) ∩ A := by
    ext i
    simp only [mem_symmDiff,pr,mem_inter]
    tauto
  rw [he,show out v A x ∆ out v A y = _ from residue_diff A (diff v x) (diff v y),
    card_inter_add_card_sdiff,diff_dist]

lemma cross_bound (hd : hammingDist x y ≤ A.card) (h : pr v A y = A \ pr v A x) :
    out v A x = out v A y := by
  have he : pr v A x ∆ pr v A y = A := by
    ext i
    rw [h,mem_symmDiff]
    simp only [mem_sdiff]
    have hm : i ∈ pr v A x → i ∈ A := fun hi => pr_sub _ _ _ hi
    tauto
  have ht := parts v A x y
  rw [he] at ht
  apply symmDiff_eq_bot.mp
  exact card_eq_zero.mp (by omega)

def Full (v : Pt n) (A : Mask n) (F : Sheet n) :=
  ∀ P ⊆ A, ∃ x ∈ F, pr v A x = P

def MapOn (v : Pt n) (A : Mask n) (F : Sheet n) (f : Mask n → Mask n) :=
  ∀ x ∈ F, f (pr v A x) = out v A x

lemma full_of_inj (hs : F.card = 2^A.card)
    (hi : ∀ x ∈ F, ∀ y ∈ F, (∀ i ∈ A, x i = y i) → x = y) : Full v A F := by
  have hinj : Set.InjOn (pr v A) F := by
    intro a ha b hb he
    apply hi _ ha _ hb
    intro i h
    apply eq_bit (v := v)
    have hm : i ∈ pr v A a ↔ i ∈ pr v A b := by rw [he]
    simpa only [pr,mem_inter, h, and_true] using hm
  have he : F.image (pr v A) = A.powerset := by
    apply eq_of_subset_of_card_le
    · intro P hP
      obtain ⟨a,_,rfl⟩ := mem_image.mp hP
      exact mem_powerset.mpr (pr_sub _ _ _)
    · rw [card_image_of_injOn hinj,hs,card_powerset]
  intro P hP
  apply mem_image.mp
  rw [he]
  exact mem_powerset.mpr hP

lemma Full.map (hf : Full v A F) (hd : F ∈ cube_rips_faces n A.card) :
    ∃ f, MapOn v A F f := by
  have hall (P : Mask n) : ∃ L, ∀ x ∈ F, pr v A x = P → L = out v A x := by
    by_cases hs : P ⊆ A
    · obtain ⟨y,hy,he⟩ := hf (A \ P) sdiff_subset
      refine ⟨out v A y,?_⟩
      intro x hx he'
      exact (cross_bound ((mem_filter.mp hd).2 x hx y hy) (v := v) (by rw [he',he])).symm
    · exact ⟨∅,fun x _ h => False.elim (hs (h ▸ pr_sub v A x))⟩
  choose f h using hall
  exact ⟨f,fun x hx => h _ x hx rfl⟩

lemma MapOn.inj (hm : MapOn v A F f) {a b : Pt n} (ha : a ∈ F) (hb : b ∈ F)
    (hp : pr v A a = pr v A b) : a = b :=
  identify hp (by rw [← hm a ha,← hm b hb,hp])

lemma MapOn.mirror (hm : MapOn v A F f) (hf : Full v A F)
    (hd : F ∈ cube_rips_faces n A.card) (hP : P ⊆ A) : f (A \ P) = f P := by
  obtain ⟨a,ha,he⟩ := hf P hP
  obtain ⟨b,hb,he'⟩ := hf (A \ P) sdiff_subset
  have hh := cross_bound ((mem_filter.mp hd).2 a ha b hb) (v := v) (by rw [he,he'])
  rw [← hm a ha,← hm b hb,he,he'] at hh
  exact hh.symm

lemma MapOn.edge (hm : MapOn v A F f) (hf : Full v A F)
    (hd : F ∈ cube_rips_faces n A.card) (hP : P ⊆ A) (i : Fin n) (hi : i ∈ P) :
    (f P ∆ f (P.erase i)).card ≤ 1 := by
  obtain ⟨a,ha,he⟩ := hf P hP
  obtain ⟨b,hb,he'⟩ := hf (A \ P.erase i) sdiff_subset
  have h : pr v A a ∆ pr v A b = A.erase i := by
    ext j
    rw [he,he']
    simp only [mem_erase,mem_symmDiff,mem_sdiff]
    by_cases hj : j = i
    · subst j; simp [hi,hP hi]
    have hh : j ∈ P → j ∈ A := fun h => hP h
    tauto
  have hh := parts v A a b
  rw [h,card_erase_of_mem (hP hi),← hm a ha,← hm b hb, he, he',
    hm.mirror hf hd ((erase_subset _ _).trans hP)] at hh
  have hc := (mem_filter.mp hd).2 a ha b hb
  omega

lemma MapOn.ext {G : Sheet n} (hm : MapOn v A F f) (hf : Full v A F)
    (hg : MapOn v A G g) (hg' : Full v A G) (he : ∀ T ⊆ A, f T = g T) : F = G := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨y,hy,hp⟩ := hg' _ (pr_sub v A x)
    have h := identify hp (by rw [← hg y hy,← hm x hx,hp,he _ (pr_sub ..)])
    exact h ▸ hy
  · intro x hx
    obtain ⟨y,hy,hp⟩ := hf _ (pr_sub v A x)
    have h := identify hp (by rw [← hm y hy,← hg x hx,hp,he _ (pr_sub ..)])
    exact h ▸ hy

end RipsLine
end

section
open scoped Classical symmDiff
namespace RipsLine
open Finset RipsPattern RipsProp
variable {n : ℕ}
variable {v w x y a b : Pt n} {A P Q : Mask n} {F U : Sheet n} {f g : Mask n → Mask n}

def remaining (v : Pt n) (A P : Mask n) (F : Sheet n) :=
  F.filter (fun x => pr v A x ≠ P ∧ pr v A x ≠ A \ P)

lemma left_over (hf : Full v A F) (hm : MapOn v A F f)
    (ha : a ∈ F) (ha' : pr v A a = P) (hb : b ∈ F) (hb' : pr v A b = A \ P) :
    F = insert a (insert b (remaining v A P F)) := by
  refine Subset.antisymm ?_ (insert_subset ha (insert_subset hb (filter_subset ..)))
  intro x hx
  by_cases h : pr v A x = P
  · exact mem_insert.mpr (.inl (hm.inj hx ha (h.trans ha'.symm)))
  apply mem_insert_of_mem
  by_cases h' : pr v A x = A \ P
  · exact mem_insert.mpr (.inl (hm.inj hx hb (h'.trans hb'.symm)))
  exact mem_insert_of_mem (mem_filter.mpr ⟨hx,h,h'⟩)

lemma remaining.extend (hf : Full v A F) (ha : pr v A a = P) (hb : pr v A b = A \ P) :
    Full v A (insert a (insert b (remaining v A P F))) := by
  intro T hT
  by_cases h : T = P
  · exact ⟨a,mem_insert_self ..,ha.trans h.symm⟩
  by_cases h' : T = A \ P
  · exact ⟨b,mem_insert_of_mem (mem_insert_self ..),hb.trans h'.symm⟩
  obtain ⟨z,hz,he⟩ := hf T hT
  exact ⟨z,mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr
    ⟨hz,by rw [he];exact h,by rw [he];exact h'⟩)),he⟩

lemma complement_swap (hp : P ⊆ A) : A \ (A \ P) = P := by
  ext i
  simp only [mem_sdiff]
  have hi : i ∈ P → i ∈ A := fun h => hp h
  tauto

lemma remaining.exclusive (hf : Full v A F) (hd : F ∈ cube_rips_faces n A.card)
    (hp : P ⊆ A) (hx : x ∉ remaining v A P F)
    (hd' : insert x (remaining v A P F) ∈ cube_rips_faces n A.card) :
    pr v A x = P ∨ pr v A x = A \ P := by
  by_contra! h
  obtain ⟨y,hy,he⟩ := hf (pr v A x) (pr_sub ..)
  obtain ⟨z,hz,he'⟩ := hf (A \ pr v A x) sdiff_subset
  have hzs : z ∈ remaining v A P F := by
    refine mem_filter.mpr ⟨hz,?_,?_⟩
    · intro ho
      apply h.2
      rw [← ho,he',complement_swap (pr_sub ..)]
    · intro ho
      apply h.1
      have hl := congrArg (fun m => A \ m) (he'.symm.trans ho)
      simpa only [complement_swap hp,complement_swap (pr_sub ..)] using hl
  have hxz := cross_bound ((mem_filter.mp hd').2 x (mem_insert_self ..) z
    (mem_insert_of_mem hzs)) he'
  have hyz := cross_bound ((mem_filter.mp hd).2 y hy z hz) (v := v) (by rw [he,he'])
  have heq := identify he (hyz.trans hxz.symm)
  exact hx (mem_filter.mpr ⟨heq ▸ hy,h⟩)

variable {K : Type*} [Field K] [LinearOrder (Pt n)] {c : Sheet n → K}
def supportedAt (v w : Pt n) (A : Mask n) (c : Sheet n → K) (f : Mask n → Mask n) :=
  ∃ F : Sheet n, v ∈ F ∧ w ∈ F ∧ c F ≠ 0 ∧ Full v A F ∧ MapOn v A F f

structure Good (v w : Pt n) (A : Mask n) (c : Sheet n → K) : Prop where
  support : ∀ F, c F ≠ 0 → F ∈ cube_rips_faces n A.card ∧ F.card = 2 ^ A.card
  cycle : ∀ τ : Sheet n, v ∈ τ → w ∈ τ → τ.card = 2 ^ A.card - 1 →
    simplicial_boundary c τ = 0

set_option maxHeartbeats 800000 in
lemma Good.family (hu : pr v A w = A) (hc : Good v w A c) :
    Family A (supportedAt v w A c) := by
  constructor
  · rintro f ⟨F,hv,_,_,_,hm⟩
    simpa using hm v hv
  · rintro f ⟨F,hv,hw,hn,hf,hm⟩ T hT
    exact hm.mirror hf (hc.support _ hn).1 hT
  · rintro f ⟨F,hv,hw,hn,hf,hm⟩ T hT i hi
    exact hm.edge hf (hc.support _ hn).1 hT i hi
  rintro f ⟨F,hv,hw,hn,hf,hm⟩ T hT ht hne
  let U := remaining v A T F
  have h₁ : A \ T ≠ ∅ := fun h => hne (Subset.antisymm hT (sdiff_eq_empty_iff_subset.mp h))
  have h₂ : T ≠ A \ T := by
    obtain ⟨i,hi⟩ := ht
    intro he
    exact (mem_sdiff.mp (show i ∈ A \ T by rwa [← he])).2 hi
  have h₃ : A ≠ A \ T := by
    obtain ⟨i,hi⟩ := ht
    intro he
    exact (mem_sdiff.mp (show i ∈ A \ T from he ▸ hT hi)).2 hi
  have hv' : v ∈ U := mem_filter.mpr ⟨hv,by rw [pr_self]; exact ht.ne_empty.symm,
    by rw [pr_self]; exact h₁.symm⟩
  have hw' : w ∈ U := mem_filter.mpr ⟨hw,by rw [hu];exact hne.symm,by rw [hu];exact h₃⟩
  obtain ⟨a,ha,he⟩ := hf T hT
  obtain ⟨b,hb,he'⟩ := hf (A \ T) sdiff_subset
  have hab : a ≠ b := fun h => h₂ (he.symm.trans (by rw [h,he'] : pr v A a = A \ T))
  have ha' : a ∉ U := fun h => (mem_filter.mp h).2.1 he
  have hb' : b ∉ U := fun h => (mem_filter.mp h).2.2 he'
  have hF : F = insert a (insert b U) := left_over hf hm ha he hb he'
  have hsize := (hc.support _ hn).2
  rw [hF,card_insert_of_notMem (by simp [hab,ha']),card_insert_of_notMem hb'] at hsize
  have hcy : ∀ x ∉ U, simplicial_boundary c (insert x U) = 0 := by
    intro x hx
    apply hc.cycle _ (mem_insert_of_mem hv') (mem_insert_of_mem hw')
    rw [card_insert_of_notMem hx]
    omega
  let L := fun x => pr v A x = T
  let R := fun x => pr v A x = A \ T
  have hh : ∀ x ∉ U, ∀ y ∉ U, x ≠ y → c (insert x (insert y U)) ≠ 0 →
      (L x ∨ R x) ∧ ¬(L x ∧ R x) := by
    intro x hx y _ _ h
    have hsub : insert x U ⊆ insert x (insert y U) := insert_subset_insert x (subset_insert y U)
    have hd := (mem_filter.mp (hc.support _ h).1).2
    refine ⟨remaining.exclusive hf (hc.support _ hn).1 hT hx ?_,
      fun hh => h₂ (hh.1.symm.trans hh.2)⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),fun i hi j hj =>
      hd i (hsub hi) j (hsub hj)⟩
  obtain ⟨x,hx,y,hy,hxy,hL,hR,hn',halt⟩ := RipsCompare.vary_support U L R c hcy hh
    ha' hb' hab he he' (by rwa [← hF])
  change pr v A x = T at hL
  change pr v A y = A \ T at hR
  let G := insert x (insert y U)
  have hG : Full v A G := remaining.extend hf hL hR
  have hGd := (hc.support _ hn').1
  obtain ⟨g,hg⟩ := hG.map hGd
  have sub : U ⊆ G := (subset_insert _ _).trans (subset_insert ..)
  refine ⟨g,⟨G,sub hv',sub hw',hn',hG,hg⟩,?_,?_⟩
  · intro h
    have h' := (hg.mirror hG hGd hT).trans (h.trans (hm.mirror hf (hc.support _ hn).1 hT).symm)
    rcases halt with hne'|hne'
    · apply hne'
      apply identify (hL.trans he.symm)
      rw [← hg x (mem_insert_self ..),← hm a ha,hL,he,h]
    · apply hne'
      apply identify (hR.trans he'.symm)
      rw [← hg y (mem_insert_of_mem (mem_insert_self ..)),← hm b hb,hR,he',h']
  intro Q hQ h₁ h₂
  obtain ⟨z,hz,heq⟩ := hf Q hQ
  have hz' : z ∈ U := mem_filter.mpr ⟨hz,by rwa [heq],by rwa [heq]⟩
  rw [← heq,hg z (sub hz'),hm z hz]

end RipsLine
end

section
open scoped Classical symmDiff
namespace RipsLine
open Finset RipsPattern RipsProp
variable {n : ℕ}
variable {v w x y : Pt n} {A I s t : Mask n} {F : Sheet n} {f g : Mask n → Mask n}

lemma region : diff v x ⊆ I ↔ ∀ i ∉ I, x i = v i := by
  constructor
  · intro hs i hi
    by_contra hh
    exact hi (hs (mem_diff.mpr (Ne.symm hh)))
  · intro h i hi
    by_contra hh
    exact (mem_diff.mp hi) (h i hh).symm

lemma pieces (h : Disjoint A I) : diff v x ⊆ A ∪ I ↔ out v A x ⊆ I := by
  constructor
  · intro hs i hi
    exact (mem_union.mp (hs (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2
  intro hs
  rw [← restore v A x]
  exact union_subset_union (pr_sub ..) hs

lemma parity_iff (hi : diff v x ⊆ I) :
    Even (diff v x).card ↔
      decide (Even (I.filter (fun i => x i)).card) =
      decide (Even (I.filter (fun i => v i)).card) := by
  let X := I.filter fun i => x i = true
  let Y := I.filter fun i => v i = true
  have split : diff v x = (X \ Y) ∪ (Y \ X) := by
    ext i
    by_cases h : i ∈ I
    · simp only [X, Y, mem_filter, mem_union, mem_sdiff,mem_diff,h]
      cases x i <;> cases v i <;> simp
    · simp [X,Y,h,show i ∉ diff v x from fun he => h (hi he)]
  have hx : (X \ Y).card + (X ∩ Y).card = X.card := by
    rw [← card_union_of_disjoint (disjoint_sdiff_inter X Y), sdiff_union_inter]
  have hy : (Y \ X).card + (X ∩ Y).card = Y.card := by
    rw [inter_comm, ← card_union_of_disjoint (disjoint_sdiff_inter Y X), sdiff_union_inter]
  rw [decide_eq_decide, split, card_union_of_disjoint disjoint_sdiff_sdiff]
  change Even ((X \ Y).card + (Y \ X).card) ↔ (Even X.card ↔ Even Y.card)
  simp only [Nat.even_iff]
  omega

lemma split_size (v : Pt n) (A : Mask n) (x : Pt n) :
    (pr v A x).card + (out v A x).card = (diff v x).card :=
  card_inter_add_card_sdiff _ _

lemma MapOn.outside (hm : MapOn v A F f) (hf : Full v A F) {i : Fin n} (hi : i ∈ A) :
    Disjoint A (f {i}) := by
  obtain ⟨x,hx,he⟩ := hf _ (singleton_subset_iff.mpr hi)
  rw [← he,hm x hx]
  exact disjoint_left.mpr fun _ h ha => (mem_sdiff.mp ha).2 h

lemma label_sizes (h : Product A s t) :
    (s = ∅ ∧ t.card = 1) ∨ (t = ∅ ∧ s.card = 1) ∨
    (s.card = 1 ∧ t.card = 1 ∧ Even A.card) := by
  have hl := h.left
  have hr := h.right
  by_cases hs : s = ∅
  · have hn := card_pos.mpr (nonempty_iff_ne_empty.mpr (show t ≠ ∅ from
      fun h' => h.ne (hs.trans h'.symm)))
    exact .inl ⟨hs,by omega⟩
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
  by_cases ht : t = ∅
  · exact .inr (.inl ⟨ht,by omega⟩)
  have hq := card_pos.mpr (nonempty_iff_ne_empty.mpr ht)
  exact .inr (.inr ⟨by omega,by omega,(h.parity.resolve_left hs).resolve_left ht⟩)

lemma minimal_mask {U : Mask n} (h : I.card = 1) (hs : U ⊆ I) : U = ∅ ∨ U = I := by
  by_cases he : U = ∅
  · exact .inl he
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr he)
  exact .inr (eq_of_subset_of_card_le hs (by omega))

lemma two_mask {U : Mask n} (hs : s.card = 1) (ht : t.card = 1)
    (hsub : U ⊆ s ∪ t) (hc : U.card = 1) : U = s ∨ U = t := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hc
  rcases mem_union.mp (singleton_subset_iff.mp hsub) with h|h
  · exact .inl (eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simp [hs]))
  · exact .inr (eq_of_subset_of_card_le (singleton_subset_iff.mpr h) (by simp [ht]))

lemma pair_size (hs : s.card = 1) (ht : t.card = 1) (hne : s ≠ t) :
    (s ∪ t).card = 2 := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  obtain ⟨j,rfl⟩ := card_eq_one.mp ht
  have h : i ≠ j := by simpa using hne
  simp [h]

theorem choose_section (hp : Product A s t) (hs : Disjoint A s) (ht : Disjoint A t)
    (hm : MapOn v A F f) (hfit : ∀ T ⊆ A, fits s t T (f T)) :
    ∃ S : Sheet n, is_hypercube_rips_section n A.card S ∧ F ⊆ S ∧
      ∀ x ∈ S, (pr v A x).card = 1 → out v A x = s ∨ out v A x = t := by
  let I := A ∪ (s ∪ t)
  have hdis : Disjoint A (s ∪ t) := disjoint_union_right.mpr ⟨hs,ht⟩
  have hi : I.card = A.card + (s ∪ t).card := card_union_of_disjoint hdis
  have hF (x : Pt n) (hx : x ∈ F) : fits s t (pr v A x) (out v A x) := by
    rw [← hm x hx]
    exact hfit _ (pr_sub ..)
  have hsub (x : Pt n) (hx : x ∈ F) : diff v x ⊆ I := by
    apply (pieces hdis).mpr
    have h := hF x hx
    unfold fits at h
    split at h
    · rcases h with h|h <;> rw [h] <;> simp
    · rcases h with h|h
      · rw [h]; exact subset_union_left
      · rw [h]; exact subset_union_right
  by_cases h1 : (s ∪ t).card = 1
  · refine ⟨univ.filter (fun x : Pt n => ∀ i ∉ I, x i = v i),
      .inl ⟨I,v,by omega,rfl⟩,fun x hx => mem_filter.mpr ⟨mem_univ _,region.mp (hsub x hx)⟩,?_⟩
    intro x hx _
    have hh := minimal_mask h1 ((pieces hdis).mp (region.mpr (mem_filter.mp hx).2))
    rcases label_sizes hp with h|h|h
    · simpa [h.1] using hh
    · simpa [h.1,or_comm] using hh
    · have := pair_size h.1 h.2.1 hp.ne
      omega
  obtain ⟨hsc,htc,hpar⟩ : s.card = 1 ∧ t.card = 1 ∧ Even A.card := by
    rcases label_sizes hp with h|h|h
    · simp [h.1,h.2] at h1
    · simp [h.1,h.2] at h1
    · exact h
  have h2 := pair_size hsc htc hp.ne
  let p := decide (Even (I.filter (fun i => v i)).card)
  refine ⟨univ.filter (fun x : Pt n => (∀ i ∉ I, x i = v i) ∧
    decide (Even (I.filter (fun i => x i)).card) = p),.inr ⟨hpar,I,v,p,by omega,rfl⟩,?_,?_⟩
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _,region.mp (hsub x hx),(parity_iff (hsub x hx)).mp ?_⟩
    rw [← split_size v A x,Nat.even_add]
    have h := hF x hx
    unfold fits at h
    split at h
    · rcases h with h|h <;> rw [h] <;> simp_all only [h2,card_empty,even_two,Even.zero]
    · rcases h with h|h <;> rw [h] <;> simp_all only [hsc,htc,Nat.not_even_one]
  · intro x hx he
    obtain ⟨hx',hpx⟩ := (mem_filter.mp hx).2
    have hdx := region.mpr hx'
    have hev := (parity_iff hdx).mpr hpx
    have ho := (pieces hdis).mp hdx
    have hl := card_le_card ho
    rw [← split_size v A x,he,Nat.even_iff] at hev
    exact two_mask hsc htc ho (by omega)

end RipsLine
end

section
open scoped Classical symmDiff
namespace RipsLine
open Finset RipsPattern RipsProp RipsStar CubeCoefficient RipsGate
variable {n r : ℕ} {K : Type*} [Field K] [LinearOrder (Fin n → Bool)]
variable {v w : Pt n} {A s t : Mask n} {F : Sheet n} {f g : Mask n → Mask n}
  {c d : Sheet n → K}

def mixed (v w : Pt n) (A : Mask n) (F : Sheet n) : Prop :=
  v ∈ F ∧ w ∈ F ∧ Full v A F ∧
    ∃ f, MapOn v A F f ∧ ∃ i ∈ A, ∃ j ∈ A, f {i} ≠ f {j}

lemma Good.nonzero (hu : pr v A w = A) (hA : 3 ≤ A.card) (hc : Good v w A c)
    (hv : v ∈ F) (hw : w ∈ F) (hf : Full v A F) (hn : c F ≠ 0) :
    ∃ G, mixed v w A G ∧ c G ≠ 0 := by
  obtain ⟨f,hm⟩ := hf.map (hc.support _ hn).1
  obtain ⟨g,⟨G,hv',hw',hn',hf',hm'⟩,h⟩ :=
    (hc.family hu).has_mixed hA (f := f) ⟨F,hv,hw,hn,hf,hm⟩
  exact ⟨G,⟨hv',hw',hf',g,hm',h⟩,hn'⟩

lemma mixed.both {S G : Sheet n} (hG : mixed v w A G) (hs : G ⊆ S)
    (hne : s ≠ t) (hlabels : ∀ x ∈ S, (pr v A x).card = 1 → out v A x = s ∨ out v A x = t)
    (hn : d G ≠ 0) :
    ∃ g, supportedAt v w A d g ∧ Both A g s t := by
  obtain ⟨hv,hw,hf,g,hm,i,hi,j,hj,hd⟩ := hG
  have hh (l : Fin n) (hl : l ∈ A) : g {l} = s ∨ g {l} = t := by
    obtain ⟨x,hx,he⟩ := hf _ (singleton_subset_iff.mpr hl)
    rw [← he,hm x hx]
    exact hlabels x (hs hx) (by rw [he,card_singleton])
  refine ⟨g,⟨G,hv,hw,hn,hf,hm⟩,hne,?_,?_⟩
  · rcases hh i hi with he|he
    · exact ⟨i,hi,he⟩
    · exact ⟨j,hj,(hh j hj).resolve_right (fun h => hd (he.trans h.symm))⟩
  · rcases hh i hi with he|he
    · exact ⟨j,hj,(hh j hj).resolve_left (fun h => hd (he.trans h.symm))⟩
    · exact ⟨i,hi,he⟩

/-- Among all mixed full projections inside the chosen section, vanishing at
one forces vanishing at every other, for any incident cycle. -/
theorem mixed.section (hu : pr v A w = A) (hA : 3 ≤ A.card)
    (hF : mixed v w A F) (hc : Good v w A c) (hn : c F ≠ 0) :
    ∃ S : Sheet n, is_hypercube_rips_section n A.card S ∧ F ⊆ S ∧
    ∀ d : Sheet n → K, Good v w A d → d F = 0 →
      ∀ G, mixed v w A G → G ⊆ S → d G = 0 := by
  obtain ⟨hv,hw,hf,f,hm,i,hi,j,hj,hij⟩ := hF
  have he : supportedAt v w A c f := ⟨F,hv,hw,hn,hf,hm⟩
  obtain ⟨hp,hfit⟩ := (hc.family hu).classify hA he hi hj hij
  obtain ⟨S,hS,hs,hlabels⟩ := choose_section hp (hm.outside hf hi) (hm.outside hf hj) hm hfit
  refine ⟨S,hS,hs,?_⟩
  intro d hd hz G hG hsub
  by_contra hne
  obtain ⟨g,hg,hb⟩ := hG.both hsub hij hlabels hne
  have hbf : Both A f (f {i}) (f {j}) := ⟨hij,⟨i,hi,rfl⟩,⟨j,hj,rfl⟩⟩
  obtain ⟨u,⟨H,_,_,hn',hf',hm'⟩,hu'⟩ :=
    (hd.family hu).reach hA hg hb hbf ((hc.family hu).zero f he)
      ((hc.family hu).mirror f he) hfit
  exact hn' ((congrArg d (hm'.ext hf' hm hf hu')).trans hz)

noncomputable def active (v w : Pt n) (A : Mask n) (c : Sheet n → K) : Finset (Sheet n) :=
  univ.filter fun G => mixed v w A G ∧ c G ≠ 0

lemma active_mem : F ∈ active v w A c ↔ mixed v w A F ∧ c F ≠ 0 := by simp [active]

set_option maxHeartbeats 1000000 in
theorem match_full (hu : pr v A w = A) (hA : 3 ≤ A.card)
    {z : Sheet n → Sheet n → K} (hz : rep n A.card K z)
    (hc : Good v w A c) :
    ∃ a : Sheet n → K, (∀ S, a S ≠ 0 → is_hypercube_rips_section n A.card S ∧ v ∈ S ∧ w ∈ S) ∧
      ∀ F, v ∈ F → w ∈ F → Full v A F → c F = ∑ S, a S * z S F := by
  let allowed (a : Sheet n → K) :=
    ∀ S, a S ≠ 0 → is_hypercube_rips_section n A.card S ∧ v ∈ S ∧ w ∈ S
  let R (a : Sheet n → K) := fun F => c F - ∑ S, a S * z S F
  have good (a) (ha : allowed a) : Good v w A (R a) := by
    obtain ⟨hs,hd⟩ := residual hz (fun F => v ∈ F ∧ w ∈ F) (α := a) hc.support
      (fun τ h => hc.cycle τ h.1 h.2) (fun S h => (ha S h).1)
    exact ⟨fun F h => ⟨(mem_filter.mp (mem_su.mp hs F h).1).1,(mem_su.mp hs F h).2⟩,
      fun F hv hw => hd F ⟨hv,hw⟩⟩
  let count := fun a => (active v w A (R a)).card
  have hex : ∃ k, ∃ a, allowed a ∧ count a = k := ⟨_,0,fun _ h => False.elim (h rfl),rfl⟩
  obtain ⟨a,ha,he⟩ := Nat.find_spec hex
  refine ⟨a,ha,?_⟩
  intro H hv hw hf
  apply sub_eq_zero.mp
  change R a H = 0
  by_contra hn
  obtain ⟨F,hm,hF⟩ := (good a ha).nonzero hu hA hv hw hf hn
  obtain ⟨S,hS,hs,hz'⟩ := hm.section hu hA (good a ha) hF
  have hzF := ((hz S hS).1 F).mpr
    ⟨hs,((good a ha).support _ hF).2,((good a ha).support _ hF).1⟩
  let t := R a F / z S F
  let b := fun T => a T + if T = S then t else 0
  have hb : allowed b := by
    intro T h
    by_cases hT : T = S
    · subst T
      exact ⟨hS,hs hm.1,hs hm.2.1⟩
    exact ha T (by simpa [b,hT] using h)
  have heq (G : Sheet n) : R b G = R a G - t * z S G := by
    simp only [R,b,add_mul,sum_add_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,
      if_true]
    ring
  have hzero : R b F = 0 := by rw [heq,show t * z S F = R a F from div_mul_cancel₀ _ hzF,sub_self]
  have hlt : active v w A (R b) ⊂ active v w A (R a) := by
    constructor
    · intro G hG
      obtain ⟨hmg,hng⟩ := active_mem.mp hG
      refine active_mem.mpr ⟨hmg,?_⟩
      have hzg : z S G = 0 := by
        by_contra h
        exact hng (hz' _ (good b hb) hzero G hmg (((hz S hS).1 G).mp h).1)
      rwa [heq,hzg,mul_zero,sub_zero] at hng
    · exact fun h => (active_mem.mp (h (active_mem.mpr ⟨hm,hF⟩))).2 hzero
  have hl : count b < count a := card_lt_card hlt
  exact Nat.not_lt_of_ge (Nat.find_min' hex (show ∃ x, allowed x ∧ count x = count b from
    ⟨b,hb,rfl⟩)) (hl.trans_eq he)

theorem matching (hr : 3 ≤ r) : BridgeMatch n r K := by
  intro z hz v w hd c hc hcy
  have hA : (diff v w).card = r := hd
  subst r
  obtain ⟨a,ha,he⟩ := match_full (pr_end v w) hr hz (c := c)
    ⟨hc,fun τ hv hw => hcy τ hv hw⟩
  refine ⟨a,ha,?_⟩
  intro F hv hw hcard _ hinj
  exact he F hv hw (full_of_inj hcard (fun x hx y hy he' =>
    hinj x hx y hy (fun i hi => he' i (mem_diff.mpr hi))))

end RipsLine
end

theorem hypercube_rips_pair_generation (n r : ℕ) (hr : 3 ≤ r) (hn : r < n)
    (K : Type*) [Field K] [LinearOrder (Fin n → Bool)] : RipsStar.PairGeneration n r K := by
  exact RipsStar.pair_of_bridge_match hr hn (RipsLine.matching hr)
