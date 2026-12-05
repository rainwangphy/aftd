import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreTerminalMassFlagLaw
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.Weight

/-!
# fixed_core_uniform_interior_orbit_word_reconstruction

Topic: graphs   Node: 0d1f2753d1ae

Provenance: helper lemma. Sufficient condition for the original fixed-core reconstruction question arXiv:2612.02091v1, Conjecture 4.4, using its Corollary 4.6. The order hypothesis is a finite property of the known unweighted core, motivated by unit trivalent down-split words in https://pmc.ncbi.nlm.nih.gov/articles/PMC6135540/, Section 7.

Let an unweighted unit core with at least two vertices have a terminal order p such that every order realizing its same entire prefix hull-cardinality word is the image of p under one core automorphism. Suppose two placements of m labelled leaves on this fixed core cover its terminals and have the same original length-record law. If the first placement attaches the same number c to every nonterminal vertex, there is a core automorphism and a permutation of the m labels carrying it to the second placement. Its counts on the terminals can be arbitrary.
-/

open Finset SimpleGraph RecognizedSeed

namespace TerminalOrderOrbit

noncomputable def weight {v m : ℕ} (a : Fin m → Fin v) (x : Fin v) : ℕ :=
    (univ.filter fun i => a i=x).card

private theorem single_hull {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (ht : G.IsTree) (x : V) : tree_metric_hull G {x}={x} := by
  ext y
  rw [tree_metric_hull_mem]
  simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
  constructor
  · intro h
    exact (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist x y=0)).symm
  · rintro rfl; simp

private theorem seen_single {q : ℕ} (p : Equiv.Perm (Fin q)) (z : Fin q) (hz : z.val=0) :
    seen p 1={p z} := by
  ext x
  simp only [seen,mem_map,mem_filter,mem_univ,true_and,mem_singleton,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i,h,rfl⟩
    exact congrArg p (Fin.ext (by omega))
  · rintro rfl; exact ⟨z,by omega,rfl⟩

private theorem obs_single {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (p : Equiv.Perm (Fin q)) (z : Fin q) (hz : z.val=0) :
    (obs G t a (seen p 1)).2 = weight a (t (p z)) := by
  rw [seen_single p z hz]
  unfold obs weight
  simp only [image_singleton,single_hull ht,mem_singleton]

private def precompose {q : ℕ} (e : Equiv.Perm (Fin q)) : Equiv.Perm (Equiv.Perm (Fin q)) where
  toFun p := e.trans p
  invFun p := e.symm.trans p
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

private theorem uniform_position {q : ℕ} (f : Fin q → ℕ) (i j : Fin q) :
    (∑ p : Equiv.Perm (Fin q), f (p i))=∑ p : Equiv.Perm (Fin q), f (p j) := by
  classical
  have he := Equiv.sum_comp (precompose (Equiv.swap i j)) (fun p : Equiv.Perm (Fin q) => f (p i))
  simpa [precompose] using he.symm

private theorem total_over_positions {q : ℕ} (f : Fin q → ℕ) :
    (∑ i : Fin q, ∑ p : Equiv.Perm (Fin q), f (p i)) =
    Fintype.card (Equiv.Perm (Fin q)) * ∑ i, f i := by
  rw [sum_comm]
  simp only [Equiv.sum_comp,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]

private theorem seen_step {q : ℕ} (p : Equiv.Perm (Fin q)) (i : Fin q) :
    seen p (i.val+1)=insert (p i) (seen p i.val) ∧ p i ∉ seen p i.val := by
  classical
  have hmem (k : ℕ) (j : Fin q) : p j∈seen p k ↔ j.val<k := by
    change p.toEmbedding j∈((univ.filter fun x : Fin q => x.val<k).map p.toEmbedding) ↔ _
    simp only [mem_map_equiv,mem_filter,mem_univ,true_and,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  constructor
  · ext x
    obtain ⟨j,rfl⟩ := p.surjective x
    rw [hmem,mem_insert,hmem,p.injective.eq_iff]
    constructor
    · intro h
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with h|h
      · exact Or.inr h
      · exact Or.inl (Fin.ext h)
    · rintro (rfl|h) <;> omega
  · simp [hmem]

end TerminalOrderOrbit



open Finset SimpleGraph RecognizedSeed

namespace TerminalOrderOrbit

private theorem term_moment {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a b : Fin m → Fin v) (hq : 0<q)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p, obs G t b (seen (E p) 1)=obs G t a (seen p 1)) (F : ℕ → ℕ) :
    (∑ i, F (weight a (t i)))=∑ i,F (weight b (t i)) := by
  classical
  let z : Fin q := ⟨0,hq⟩
  have hh (p : Equiv.Perm (Fin q)) :
      F (weight a (t (p z)))=F (weight b (t ((E p) z))) := by
    have h := congrArg Prod.snd (hE p)
    rw [obs_single G ht t b (E p) z rfl,obs_single G ht t a p z rfl] at h
    exact congrArg F h.symm
  have first : (∑ p : Equiv.Perm (Fin q), F (weight a (t (p z))))=∑ p : Equiv.Perm (Fin q), F (weight b (t (p z))) :=
    (sum_congr rfl (fun p _ => hh p)).trans (Equiv.sum_comp E (fun p => F (weight b (t (p z)))))
  have eq_ (i : Fin q) : (∑ p : Equiv.Perm (Fin q), F (weight a (t (p i))))=∑ p : Equiv.Perm (Fin q), F (weight b (t (p i))) :=
    (uniform_position (fun v => F (weight a (t v))) i z).trans
      (first.trans (uniform_position (fun v => F (weight b (t v))) z i))
  have all_ := sum_congr (s₁ := univ) rfl (fun i _ => eq_ i)
  rw [total_over_positions (fun i => F (weight a (t i))),total_over_positions (fun i => F (weight b (t i)))] at all_
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos all_

private theorem iid_diag {v : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (g : Fin 2 → Fin v) :
    iidCoreSignature G g 2=1 ↔ g 0=g 1 := by
  classical
  have he : coreDrawPrefix g 2={g 0,g 1} := by
    ext x
    rw [coreDrawPrefix_mem,mem_insert,mem_singleton]
    constructor
    · rintro ⟨i,_,rfl⟩
      fin_cases i <;> simp
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
  change (tree_metric_hull G (coreDrawPrefix g 2)).card=1 ↔ _
  rw [he,tree_two_point_hull_card G ht]
  simpa using (ht.connected.dist_eq_zero_iff (u := g 0) (v := g 1))

private theorem site_second_moment {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (a b : Fin m → Fin v) (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    (∑ x, (weight a x)^2)=∑ x,(weight b x)^2 := by
  classical
  let T (w : Fin 3 → ℕ) := if w 2=1 then 1 else 0
  have eval (c : Fin m → Fin v) :
      (∑ g : Fin 2 → Fin v,T (iidCoreSignature G g)*∏ i,coreLocationWeight c (g i)) =
      ∑ x, (weight c x)^2 := by
    let f (xy : Fin v × Fin v) := if xy.1=xy.2 then (weight c xy.1)^2 else 0
    calc _ = ∑ g : Fin 2 → Fin v,f (finTwoArrowEquiv _ g) := by
          apply sum_congr rfl
          intro g _
          simp only [T,f,iid_diag G ht,Fin.prod_univ_two,finTwoArrowEquiv_apply]
          by_cases h : g 0=g 1
          · simp [h,weight,coreLocationWeight,pow_two]
          · simp [h]
        _ = ∑ xy : Fin v × Fin v, f xy := Equiv.sum_comp (finTwoArrowEquiv _) f
        _ = _ := by rw [Fintype.sum_prod_type]; simp [f]
  exact (eval a).symm.trans ((fixed_core_iid_polynomial_observability (r := 2) G ht a b hlaw T).trans (eval b))

private theorem total_weight {v m : ℕ} (a : Fin m → Fin v) : ∑ x,weight a x=m := by
  classical
  simp only [weight]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

private theorem uniform_from_moments {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℕ) (c : ℕ)
    (hs : (∑ i ∈ s,f i)=s.card*c) (hq : (∑ i ∈ s,(f i)^2)=s.card*c^2) :
    ∀ i∈s, f i=c := by
  have h1 : (∑ i ∈ s,(f i : ℤ))=(s.card : ℤ)*c := by exact_mod_cast hs
  have h2 : (∑ i ∈ s,(f i : ℤ)^2)=(s.card : ℤ)*(c:ℤ)^2 := by exact_mod_cast hq
  have he : (∑ i ∈ s,((f i : ℤ)-c)^2)=0 := by
    calc _ = ∑ i ∈ s, ((f i:ℤ)^2 - (f i:ℤ)*(2*c) + (c:ℤ)^2) := by
              apply sum_congr rfl
              intro i _
              ring
         _ = 0 := by rw [sum_add_distrib,sum_sub_distrib,←sum_mul,h1,h2,sum_const,nsmul_eq_mul]; ring
  intro i hi
  have hh := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈s) => sq_nonneg ((f i : ℤ)-c))).mp he i hi
  exact_mod_cast sub_eq_zero.mp (sq_eq_zero_iff.mp hh)

private theorem transfer_constant {v m q : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (a b : Fin m → Fin v) (hq : 0<q) (c : ℕ)
    (ha : ∀ x, x∉univ.map t → weight a x=c)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (E : Equiv.Perm (Equiv.Perm (Fin q)))
    (hE : ∀ p, obs G t b (seen (E p) 1)=obs G t a (seen p 1)) :
    ∀ x, x∉univ.map t → weight b x=c := by
  classical
  let I := (univ : Finset (Fin v)) \ (univ.map t)
  have sum_ (F : ℕ → ℕ) (total : (∑ x,F (weight a x))=∑ x,F (weight b x)) :
      (∑ x ∈ I,F (weight b x))=I.card * F c := by
    have at_terms : (∑ x ∈ univ.map t,F (weight a x))=∑ x ∈ univ.map t,F (weight b x) := by
      simpa only [sum_map] using term_moment G ht t a b hq E hE F
    have aeq := sum_sdiff (f := fun x => F (weight a x)) (subset_univ (univ.map t))
    have beq := sum_sdiff (f := fun x => F (weight b x)) (subset_univ (univ.map t))
    have bc : (∑ x ∈ I,F (weight a x))=I.card*F c := by
      rw [sum_congr rfl (fun x hx => congrArg F (ha x (mem_sdiff.mp hx).2)),sum_const,nsmul_eq_mul]
      rfl
    change (∑ x ∈ I,_) + _ = _ at aeq beq
    omega
  have h1 := sum_ id (by simp [total_weight])
  have h2 := sum_ (fun n => n^2) (site_second_moment G ht a b hlaw)
  exact fun x hx => uniform_from_moments I (weight b) c h1 h2 x (mem_sdiff.mpr ⟨mem_univ _,hx⟩)

private theorem mixed_hull {v m q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hl : ∀ i,G.degree (t i)=1)
    (a : Fin m → Fin v) (c : ℕ) (ha : ∀ x,x∉univ.map t → weight a x=c) (S : Finset (Fin q)) :
    (obs G t a S).2=((obs G t a S).1-S.card)*c+∑ i ∈ S,weight a (t i) := by
  classical
  let H := tree_metric_hull G (S.image t)
  have hsub : S.map t ⊆ H := by
    rw [map_eq_image]
    exact tree_metric_hull_extensive _ _
  have hnon (x) (hx : x∈H \ S.map t) : x∉univ.map t := by
    rintro h
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    have hh := (tree_metric_hull_terminal_iff ht _ (hl i)).mp (mem_sdiff.mp hx).1
    exact (mem_sdiff.mp hx).2 (by simpa [map_eq_image] using hh)
  have hcount : (obs G t a S).2 = ∑ x ∈ H,weight a x := by
    symm; unfold weight; exact sum_card_fiberwise_eq_card_filter _ _ _
  rw [hcount,←sum_sdiff hsub,sum_map]
  rw [sum_congr rfl (fun x hx => ha x (hnon x hx)),sum_const,nsmul_eq_mul,card_sdiff_of_subset hsub,card_map]
  rfl

end TerminalOrderOrbit

open Finset SimpleGraph RecognizedSeed TerminalOrderOrbit in
theorem fixed_core_uniform_interior_orbit_word_reconstruction {v m q : ℕ}
    (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (hq : 0<q) (hterm : ∀ x, G.degree x=1 ↔ ∃ i,t i=x)
    (p : Equiv.Perm (Fin q))
    (hword : ∀ r : Equiv.Perm (Fin q),
      (∀ k, 1≤k → k≤q →
        (tree_metric_hull G ((seen r k).image t)).card=(tree_metric_hull G ((seen p k).image t)).card) →
      ∃ e : G ≃g G, ∀ i,e (t (p i))=t (r i))
    (a b : Fin m → Fin v) (ha : ∀ i,∃ l,a l=t i) (hb : ∀ i,∃ l,b l=t i)
    (c : ℕ) (hcommon : ∀ x,x∉univ.map t → weight a x=c)
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) :
    ∃ e : G ≃g G, ∃ f : Equiv.Perm (Fin m), ∀ l,b (f l)=e (a l) := by
  classical
  obtain ⟨E,hE⟩ := RecognizedSeed.flag_coupling G t a b
    (fixed_core_terminal_mass_flag_law hv G ht t hterm a b ha hb hlaw)
  have hcommonB := transfer_constant G ht t a b hq c hcommon hlaw E (fun p => hE p 1 (by omega) hq)
  let r := E p
  have hsize k h1 hq' := congrArg Prod.fst (hE p k h1 hq')
  obtain ⟨e,he⟩ := hword r hsize
  have hd (i : Fin q) := (hterm (t i)).mpr ⟨i,rfl⟩
  have heq (k : ℕ) (hk : k≤q) :
      (∑ i ∈ seen r k,weight b (t i))=∑ i ∈ seen p k,weight a (t i) := by
    by_cases h0 : k=0
    · subst k; simp [seen]
    have hh := congrArg Prod.snd (hE p k (by omega) hk)
    have hcards : (seen r k).card=(seen p k).card := by simp only [seen,card_map]
    rw [mixed_hull G ht t hd b c hcommonB,mixed_hull G ht t hd a c hcommon,
      hcards,hsize k (by omega) hk] at hh
    exact Nat.add_left_cancel hh
  have site (i : Fin q) : weight b (t (r i))=weight a (t (p i)) := by
    have h1 := heq (i.val+1) (by omega)
    have h0 := heq i.val (by omega)
    rw [(seen_step r i).1,(seen_step p i).1,sum_insert (seen_step r i).2,
      sum_insert (seen_step p i).2,h0] at h1
    exact Nat.add_right_cancel h1
  have weight_eq (x : Fin v) : weight a x=weight b (e x) := by
    by_cases hx : x∈univ.map t
    · obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      obtain ⟨i,rfl⟩ := p.surjective j
      rw [he,site]
    · have hy : e x ∉ univ.map t := by
        rintro h
        obtain ⟨j,_,hj⟩ := mem_map.mp h
        obtain ⟨i,rfl⟩ := r.surjective j
        have hequal := e.injective ((he i).trans hj)
        exact hx (mem_map.mpr ⟨_,mem_univ _,hequal⟩)
      exact (hcommon x hx).trans (hcommonB _ hy).symm
  have hh (x : Fin v) :
      (univ.filter fun l => e (a l)=x).card=(univ.filter fun l => b l=x).card := by
    obtain ⟨y,rfl⟩ := e.surjective x
    simpa only [e.injective.eq_iff,TerminalOrderOrbit.weight] using weight_eq y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun l => e (a l)) b hh
  exact ⟨e,f,hf⟩
