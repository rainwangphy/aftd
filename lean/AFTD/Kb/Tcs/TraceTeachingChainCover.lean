import AFTD.Prelude
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# trace_teaching_chain_cover

Topic: learning   Node: 79f1036c9af8

Provenance: original. Related work: OP-3800. The chain description of coordinate thresholds in An Exponential Separation Between Stable and Unrestricted Sample Compression, https://hexagonmath.org/2612.04045v1 (2026-12-18), Section 1, motivates a bound on all projections. Page 5 there uses a general quadratic VC bound for projections. Its teaching-one result concerns the whole grid.

Let X and I be arbitrary types, H a set of functions X → Bool, and L an I-indexed family of sets of such functions. Assume that each L i is linearly ordered by pointwise comparison with false below true. For a natural number q let D be a finite subset of I with at most 2^q elements, such that every member of H belongs to L i for some i in D. Then H has projected no-clash teaching at budget 2q+1. Projected no-clash teaching at budget p means that on every finite coordinate subset U separately each distinct restriction to U is assigned at most p points of U, with every two different restrictions disagreeing at a point assigned to one of them.
-/

open Finset
open scoped Classical

namespace StableChains
variable {X I : Type*}

def linear (H : Set (X → Bool)) : Prop :=
  ∀ f ∈ H, ∀ g ∈ H, f ≤ g ∨ g ≤ f

def isolates (H : Set (X → Bool)) (k : ℕ) : Prop :=
  ∃ f ∈ H, ∃ T : Finset X, T.card ≤ k ∧ ∀ g ∈ H, (∀ x ∈ T, f x = g x) → g = f

lemma top [Finite X] {H : Set (X → Bool)} (hl : linear H) (hne : H.Nonempty) :
    ∃ f ∈ H, ∀ g ∈ H, g ≤ f := by
  obtain ⟨f, hf, hm⟩ := Set.Finite.exists_maximalFor id H H.toFinite hne
  exact ⟨f, hf, fun g hg => (hl g hg f hf).elim id (hm hg)⟩

lemma single [Finite X] {H : Set (X → Bool)} (hl : linear H) (hne : H.Nonempty)
    (q : ℕ) : isolates H (2*q + 1) := by
  obtain ⟨f, hf, hmax⟩ := top hl hne
  let K := {g | g ∈ H ∧ g ≠ f}
  by_cases hn : K.Nonempty
  · obtain ⟨u, hu, hle⟩ := top (H := K) (fun a ha b hb => hl a ha.1 b hb.1) hn
    have hnot : ¬ f ≤ u := fun h => hu.2 (le_antisymm (hmax u hu.1) h)
    obtain ⟨x,hx⟩ := not_forall.mp (Pi.le_def.not.mp hnot)
    refine ⟨f, hf, {x}, by simp, fun g hg he => ?_⟩
    by_contra h
    exact hx ((he x (by simp)).le.trans (hle g ⟨hg,h⟩ x))
  exact ⟨f, hf, ∅, by simp, fun g hg _ => by_contra fun h => hn ⟨g,hg,h⟩⟩

noncomputable def pool (L : I → Set (X → Bool)) (D : Finset I) (x y : X) : Finset I :=
  D.filter fun i => ∃ f ∈ L i, f x < f y

lemma fork {L : I → Set (X → Bool)} (hL : ∀ i, linear (L i))
    (D : Finset I) (x y : X) :
    (pool L D x y).card + (pool L D y x).card ≤ D.card := by
  have hd : Disjoint (pool L D x y) (pool L D y x) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,f,hf,hxy⟩ := mem_filter.mp hi
    obtain ⟨_,g,hg,hyx⟩ := mem_filter.mp hj
    obtain ⟨fx,fy⟩ := Bool.lt_iff.mp hxy
    obtain ⟨gy,gx⟩ := Bool.lt_iff.mp hyx
    rcases hL i f hf g hg with h | h
    · exact (not_le_of_gt (Bool.lt_iff.mpr ⟨gy,fy⟩)) (h y)
    · exact (not_le_of_gt (Bool.lt_iff.mpr ⟨fx,gx⟩)) (h x)
  rw [← card_union_of_disjoint hd]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

lemma pick [Finite X] (L : I → Set (X → Bool)) (hL : ∀ i, linear (L i))
    (q : ℕ) (D : Finset I) (hD : D.card ≤ 2^q)
    (H : Set (X → Bool)) (hne : H.Nonempty) (hc : ∀ f ∈ H, ∃ i ∈ D, f ∈ L i) :
    isolates H (2*q + 1) := by
  induction q generalizing D H
  all_goals
    by_cases hl : linear H
    · exact single hl hne _
    unfold linear at hl
    push Not at hl
    obtain ⟨f,hf,g,hg,hfg,hgf⟩ := hl
    obtain ⟨x,hx⟩ := not_forall.mp (Pi.le_def.not.mp hgf)
    obtain ⟨y,hy⟩ := not_forall.mp (Pi.le_def.not.mp hfg)
    have hfxy : f x < f y := by
      obtain ⟨ha,hb⟩ := Bool.lt_iff.mp (lt_of_not_ge hx)
      obtain ⟨hc',hd⟩ := Bool.lt_iff.mp (lt_of_not_ge hy)
      exact Bool.lt_iff.mpr ⟨ha,hd⟩
    have hgyx : g y < g x := Bool.lt_iff.mpr
      ⟨(Bool.lt_iff.mp (lt_of_not_ge hy)).1,(Bool.lt_iff.mp (lt_of_not_ge hx)).2⟩
    have sum := fork hL D x y
  ·
      obtain ⟨i,hi,hfi⟩ := hc f hf
      obtain ⟨j,hj,hgj⟩ := hc g hg
      have u : 0 < (pool L D x y).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,f,hfi,hfxy⟩⟩
      have v : 0 < (pool L D y x).card := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,g,hgj,hgyx⟩⟩
      simp at hD
      omega
  · rename_i q ih
    have cut (a b : X) (u : X → Bool) (hu : u ∈ H) (hab : u a < u b)
          (hs : (pool L D a b).card ≤ 2^q) : isolates H (2*(q+1) + 1) := by
        let K := {v | v ∈ H ∧ v a < v b}
        have hk : ∀ v ∈ K, ∃ i ∈ pool L D a b, v ∈ L i := by
          intro v hv
          obtain ⟨i,hi,hv'⟩ := hc v hv.1
          exact ⟨i,mem_filter.mpr ⟨hi,v,hv',hv.2⟩,hv'⟩
        obtain ⟨w,hw,T,ht,he⟩ := ih _ hs K ⟨u,hu,hab⟩ hk
        refine ⟨w,hw.1,insert a (insert b T), ?_, ?_⟩
        · have := card_insert_le a (insert b T)
          have := card_insert_le b T
          omega
        intro v hv heq
        apply he v
        · refine ⟨hv, ?_⟩
          rw [← heq a (by simp), ← heq b (by simp)]
          exact hw.2
        exact fun z hz => heq z (by simp [hz])
    rw [pow_succ] at hD
    by_cases small : (pool L D x y).card ≤ 2^q
    · exact cut x y f hf hfxy small
    exact cut y x g hg hgyx (by omega)


lemma teach [Finite X] (k : ℕ) (H : Set (X → Bool))
    (hw : ∀ K ⊆ H, K.Nonempty → isolates K k) :
    ∃ T : (X → Bool) → Finset X, (∀ f ∈ H, (T f).card ≤ k) ∧
      ∀ f ∈ H, ∀ g ∈ H, f ≠ g → ∃ x, (x ∈ T f ∨ x ∈ T g) ∧ f x ≠ g x := by
  induction H using WellFounded.induction (measure (Set.ncard (α := X → Bool))).wf with
  | h H ih =>
    by_cases hn : H.Nonempty
    · obtain ⟨u,hu,T,ht,he⟩ := hw H (Set.Subset.refl _) hn
      let K := {v | v ∈ H ∧ v ≠ u}
      have sub : K ⊆ H := fun _ hv => hv.1
      have lt : K ⊂ H := (Set.ssubset_iff_of_subset sub).mpr ⟨u,hu,fun h => h.2 rfl⟩
      obtain ⟨F,hF,hpair⟩ := ih K (Set.ncard_lt_ncard lt)
        (fun R hs => hw R (hs.trans sub))
      have sep (v) (hv : v ∈ H) (hne : v ≠ u) : ∃ x ∈ T, u x ≠ v x := by
        by_contra! h
        exact hne (he v hv h)
      refine ⟨fun v => if v = u then T else F v, ?_, ?_⟩
      · intro v hv
        dsimp only
        split
        · exact ht
        · exact hF _ ⟨hv,by assumption⟩
      intro v hv w h' hn'
      by_cases a : v = u
      · subst v
        obtain ⟨x,hx,hne⟩ := sep w h' hn'.symm
        exact ⟨x,Or.inl (by simpa using hx),hne⟩
      by_cases b : w = u
      · subst w
        obtain ⟨x,hx,hne⟩ := sep v hv hn'
        exact ⟨x,Or.inr (by simpa using hx),hne.symm⟩
      simpa only [if_neg a,if_neg b] using hpair v ⟨hv,a⟩ w ⟨h',b⟩ hn'
    exact ⟨fun _ => ∅, fun f hf => (hn ⟨f,hf⟩).elim, fun f hf => (hn ⟨f,hf⟩).elim⟩

end StableChains

theorem trace_teaching_chain_cover {X I : Type*} (H : Set (X → Bool))
    (L : I → Set (X → Bool)) (hL : ∀ i, StableChains.linear (L i))
    (q : ℕ) (D : Finset I) (hD : D.card ≤ 2^q)
    (hc : ∀ f ∈ H, ∃ i ∈ D, f ∈ L i) : has_trace_no_clash_teaching H (2*q + 1) := by
  intro U
  apply StableChains.teach
  intro K hs hn
  let F := fun i => U.restrict '' (L i)
  have hlin : ∀ i, StableChains.linear (F i) := by
    rintro i _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
    exact (hL i f hf g hg).imp (fun h x => h x.val) (fun h x => h x.val)
  apply StableChains.pick F hlin q D hD K hn
  intro u hu
  obtain ⟨f,hf,rfl⟩ := hs hu
  obtain ⟨i,hi,hl⟩ := hc f hf
  exact ⟨i,hi,f,hl,rfl⟩
