import AFTD.Prelude
import AFTD.Kb.Tcs.CslibHasFreshToInfinite
import AFTD.Kb.Tcs.CslibInstHasFreshRat
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# multiset_probe_product_separation

Topic: graphs   Node: c9a586cfd137

Provenance: helper lemma. Rooted-hierarchy separating invariants for OP-2803. Compare the invariant theory of iterated symmetric wreath products, Quarterly Journal of Mathematics 50 (1999), 93–105.

Suppose a rational linear space of scalar probes on arbitrary objects contains the constant one and separates distinct objects. If two finite multisets give equal products of probe values for every probe in this space, the multisets are equal.
-/

open Finset

/- One linear combination separates a finite set whenever the space of probes
separates pairs. -/
theorem finite_linear_probe_injective {A : Type*} (S : Finset A) (P : Submodule ℚ (A → ℚ))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x≠y → ∃ f ∈ P, f x ≠ f y) :
    ∃ f ∈ P, Set.InjOn f (S:Set A) := by
  classical
  let D := (S ×ˢ S).filter fun z => z.1≠z.2
  have sep (K : Finset (A × A)) (hK : K ⊆ D) : ∃ f ∈ P, ∀ z ∈ K, f z.1≠f z.2 := by
    induction K using Finset.induction_on with
    | empty => exact ⟨0,P.zero_mem,by simp⟩
    | @insert b K hb ih =>
      obtain ⟨g,hg,hgK⟩ := ih (Subset.trans (subset_insert _ _) hK)
      have hbD := mem_filter.mp (hK (mem_insert_self b K))
      obtain ⟨h,hh,hhb⟩ := hs b.1 (mem_product.mp hbD.1).1 b.2 (mem_product.mp hbD.1).2 hbD.2
      let bad := (insert b K).image (fun z => (g z.2-g z.1)/(h z.1-h z.2))
      obtain ⟨c,hc⟩ := bad.exists_notMem
      refine ⟨g+c • h,P.add_mem hg (P.smul_mem c hh),?_⟩
      intro z hz eq_
      change g z.1+c*h z.1=g z.2+c*h z.2 at eq_
      by_cases he : h z.1=h z.2
      · have hne : z≠b := fun e => hhb (e ▸ he)
        exact hgK z ((mem_insert.mp hz).resolve_left hne) (by rw [he] at eq_; linarith)
      · apply hc
        apply mem_image.mpr
        refine ⟨z,hz,?_⟩
        apply (div_eq_iff (sub_ne_zero.mpr he)).mpr
        linarith [eq_]
  obtain ⟨f,hf,he⟩ := sep D (Subset.rfl)
  refine ⟨f,hf,fun x hx y hy hxy => ?_⟩
  by_contra hn
  exact he (x,y) (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hn⟩) hxy

open Finset SimpleGraph in
theorem multiset_probe_product_separation {A : Type*} (P : Submodule ℚ (A → ℚ))
    (hone : (1 : A → ℚ) ∈ P) (hs : ∀ x y : A, x≠y → ∃ f ∈ P, f x≠f y)
    (s t : Multiset A) (h : ∀ f ∈ P, (s.map f).prod=(t.map f).prod) : s=t := by
  classical
  let S := s.toFinset ∪ t.toFinset
  obtain ⟨f,hf,inj⟩ := finite_linear_probe_injective S P (fun x _ y _ hh => hs x y hh)
  let q (m : Multiset ℚ) : Polynomial ℚ := (m.map fun z => Polynomial.X-Polynomial.C z).prod
  have eqpoly : q (s.map f)=q (t.map f) := by
    apply Polynomial.eq_of_infinite_eval_eq
    have eqall (z : ℚ) : (q (s.map f)).eval z=(q (t.map f)).eval z := by
      let g := z • (1 : A → ℚ)-f
      have hg := P.sub_mem (P.smul_mem z hone) hf
      simpa [q,Polynomial.eval_multiset_prod,Multiset.map_map,Function.comp_def,g] using h g hg
    simpa [eqall] using (Set.infinite_univ : (Set.univ:Set ℚ).Infinite)
  have hmap : s.map f=t.map f := by
    simpa only [q,Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots eqpoly
  have hmem (x) : x∈s ↔ x∈t := by
    constructor
    · intro hx
      obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp (hmap ▸ Multiset.mem_map_of_mem f hx)
      exact (inj (mem_union_right _ (Multiset.mem_toFinset.mpr hy))
        (mem_union_left _ (Multiset.mem_toFinset.mpr hx)) he) ▸ hy
    · intro hx
      obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp (hmap.symm ▸ Multiset.mem_map_of_mem f hx)
      exact (inj (mem_union_left _ (Multiset.mem_toFinset.mpr hy))
        (mem_union_right _ (Multiset.mem_toFinset.mpr hx)) he) ▸ hy
  apply Multiset.ext.mpr
  intro x
  by_cases hx : x∈s
  · have hs' : Set.InjOn f {x | x∈s} := inj.mono fun _ h => mem_union_left _ (Multiset.mem_toFinset.mpr h)
    have ht' : Set.InjOn f {x | x∈t} := inj.mono fun _ h => mem_union_right _ (Multiset.mem_toFinset.mpr h)
    rw [←Multiset.count_map_eq_count f s hs' x hx,←Multiset.count_map_eq_count f t ht' x ((hmem x).mp hx),hmap]
  · simp [Multiset.count_eq_zero.mpr hx,Multiset.count_eq_zero.mpr (mt (hmem x).mpr hx)]
