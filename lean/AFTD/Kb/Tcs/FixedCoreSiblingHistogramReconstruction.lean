import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreAllNestedTerminalTests
import AFTD.Kb.Tcs.FixedCoreUniformInteriorOrbitWordReconstruction
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreRecognizedSeedExtensionLaw
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.G

/-!
# fixed_core_sibling_histogram_reconstruction

Topic: graphs   Node: e6382ec4aafa

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

For a known finite core tree with every terminal adjacent to a nonterminal parent, assume two finite rank conditions on its unweighted nested terminal subsets. Early and late hull incidence rows linearly isolate each nonterminal site, and singleton-first rows linearly isolate each group of terminals sharing a parent. Then all terminal-covering leaf assignments are determined by the original length-order record up to automorphism and leaf relabelling.
-/

open Finset SimpleGraph RecognizedSeed TerminalNestedLaw CutObservable
namespace SiblingSites

abbrev Test := (ℕ × ℕ) → (ℕ × ℕ) → ℚ
noncomputable def hull {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (S : Finset (Fin q)) :=
    tree_metric_hull G (S.image t)
noncomputable def sample {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (F : Test)
    (z : Finset (Fin q) × Finset (Fin q)) := F (ranks z) ((hull G t z.1).card,(hull G t z.2).card)
noncomputable def row {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (F E : Test) (x : Fin v) :=
    ∑ z ∈ chains q,((if x∈hull G t z.1 then sample G t F z else 0)+
      (if x∈hull G t z.2 then sample G t E z else 0))
noncomputable def first {v q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (F : Test) (i : Fin q) :=
    ∑ z ∈ chains q,if z.1={i} then sample G t F z else 0

noncomputable abbrev mcount {v m : ℕ} (a : Fin m → Fin v) (x : Fin v) := TerminalOrderOrbit.weight a x

private theorem sum_mass {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v) (S : Finset (Fin q)) :
    (∑ x ∈ hull G t S,mcount a x)=(obs G t a S).2 :=
  sum_card_fiberwise_eq_card_filter _ _ _

private theorem dot {v m q} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v) (a : Fin m → Fin v)
    (F E : Test) : (∑ x : Fin v,row G t F E x*(mcount a x : ℚ))=
    ∑ z ∈ chains q,(sample G t F z*((obs G t a z.1).2 : ℚ)+sample G t E z*((obs G t a z.2).2 : ℚ)) := by
  classical
  simp only [row,sum_mul,add_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  have one (U : Finset (Fin q)) (k : ℚ) :
      (∑ x : Fin v,(if x∈hull G t U then k else 0)*(mcount a x : ℚ))=k*((obs G t a U).2 : ℚ) := by
    simp only [ite_mul,zero_mul,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum,←Nat.cast_sum,sum_mass]
  rw [sum_add_distrib,one,one]

private theorem zero {v q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (i : Fin q) : hull G t {i}={t i} := by
  simp only [hull,image_singleton]
  ext y
  rw [tree_metric_hull_mem]
  simp only [mem_singleton,exists_eq_left,SimpleGraph.dist_self]
  exact ⟨fun h => (ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (t i) y=0)).symm,fun h => by subst y; simp⟩

private theorem first_dot {v m q} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (t : Fin q ↪ Fin v)
    (a : Fin m → Fin v) (F : Test) (n : ℕ) :
    (∑ i : Fin q,(if mcount a (t i)=n then first G t F i else 0))=
    ∑ z ∈ chains q,if z.1.card=1 ∧ (obs G t a z.1).2=n then sample G t F z else 0 := by
  classical
  have pull (i : Fin q) : (if mcount a (t i)=n then first G t F i else 0) =
      ∑ z ∈ chains q,if z.1={i} ∧ mcount a (t i)=n then sample G t F z else 0 := by
    by_cases h : mcount a (t i)=n <;> simp [first,h]
  rw [sum_congr rfl (fun i _ => pull i),sum_comm]
  apply sum_congr rfl
  intro z _
  by_cases size : z.1.card=1
  · obtain ⟨j,hj⟩ := card_eq_one.mp size
    have mass : (obs G t a z.1).2=mcount a (t j) := by rw [←sum_mass G t a,hj,zero G ht t]; simp
    rw [mass]
    by_cases eq : mcount a (t j)=n <;> simp [hj,size,eq,Finset.singleton_inj,ite_and]
  · have ne (i : Fin q) : z.1≠{i} := fun h => size (h ▸ card_singleton i)
    simp [ne,size]

theorem recover {v m q} (hv : 2≤v) (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z) (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w)
    (parent : Fin q → Fin v)
    (interior : ∀ x,G.degree x≠1 → ∃ F E : Test,∀ y,row G t F E y=if y=x then 1 else 0)
    (terminal : ∀ p,∃ F : Test,∀ i,first G t F i=if parent i=p then 1 else 0) :
    (∀ x,G.degree x≠1 → mcount a x=mcount b x) ∧
    (∀ p n,(univ.filter (fun i => parent i=p ∧ mcount a (t i)=n)).card=
      (univ.filter (fun i => parent i=p ∧ mcount b (t i)=n)).card) := by
  classical
  have law := fixed_core_all_nested_terminal_tests hv G ht t henum a b ha hb hlaw (R := ℚ)
  constructor
  · intro x hx
    obtain ⟨F,E,he⟩ := interior x hx
    have h := law (fun r z => F r (z.1.1,z.2.1)*(z.1.2 : ℚ)+E r (z.1.1,z.2.1)*(z.2.2 : ℚ))
    have hh := (dot G t a F E).trans (h.trans (dot G t b F E).symm)
    simp only [he,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at hh
    exact_mod_cast hh
  · intro p n
    obtain ⟨F,he⟩ := terminal p
    have h := law (fun r z => if r.1=1 ∧ z.1.2=n then F r (z.1.1,z.2.1) else 0)
    change (∑ z ∈ chains q,if z.1.card=1 ∧ (obs G t a z.1).2=n then sample G t F z else 0)= _ at h
    have hh := (first_dot G ht t a F n).trans (h.trans (first_dot G ht t b F n).symm)
    have form (u : Fin m → Fin v) : (∑ i : Fin q,if mcount u (t i)=n then first G t F i else 0)=
        ((univ.filter (fun i => parent i=p ∧ mcount u (t i)=n)).card : ℚ) := by
      rw [card_eq_sum_ones,Nat.cast_sum,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases a : parent i=p <;> by_cases b : mcount u (t i)=n <;> simp [he,a,b]
    rw [form,form] at hh
    exact_mod_cast hh

end SiblingSites

namespace SiblingSites

theorem relabel {v m q} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (t : Fin q ↪ Fin v)
    (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x) (parent : Fin q → Fin v)
    (adj : ∀ i,G.Adj (t i) (parent i)) (nonleaf : ∀ i,G.degree (parent i)≠1) (a b : Fin m → Fin v)
    (inte : ∀ x,G.degree x≠1 → mcount a x=mcount b x)
    (tips : ∀ p n,(univ.filter (fun i => parent i=p ∧ mcount a (t i)=n)).card=
      (univ.filter (fun i => parent i=p ∧ mcount b (t i)=n)).card) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  classical
  obtain ⟨E,hE⟩ := terminal_flag_histogram_relabel (fun i => (parent i,mcount a (t i))) (fun i => (parent i,mcount b (t i))) (fun z => by
    obtain ⟨p,n⟩ := z
    simpa only [Prod.mk.injEq] using tips p n)
  let F (x : Fin v) := if h : ∃ i,t i=x then t (E h.choose) else x
  have at_tip (i) : F (t i)=t (E i) := by
    have hit : ∃ j,t j=t i := ⟨i,rfl⟩
    simp only [F,dif_pos hit,t.injective hit.choose_spec]
  have fixed (x) (h : G.degree x≠1) : F x=x := dif_neg (mt (henum x).mpr h)
  have sur (x : Fin v) : ∃ y,F y=x := by
    by_cases h : G.degree x=1
    · obtain ⟨i,rfl⟩ := (henum x).mp h
      exact ⟨t (E.symm i),by rw [at_tip,E.apply_symm_apply]⟩
    · exact ⟨x,fixed x h⟩
  let e := Equiv.ofBijective F ((Finite.surjective_iff_bijective).mp sur)
  have unique (i : Fin q) (y : Fin v) : G.Adj (t i) y ↔ y=parent i := by
    have h := degree_eq_one_iff_existsUnique_adj.mp ((henum (t i)).mpr ⟨i,rfl⟩)
    exact ⟨fun hy => h.unique hy (adj i),fun h => h ▸ adj i⟩
  have left (i : Fin q) (y : Fin v) : G.Adj (F (t i)) (F y) ↔ G.Adj (t i) y := by
    have pe : parent (E i)=parent i := congrArg Prod.fst (hE i)
    rw [at_tip,unique,unique,pe]
    exact (show F y=F (parent i) ↔ y=parent i from e.injective.eq_iff) |> (fun z => by rwa [fixed (parent i) (nonleaf i)] at z)
  let iso : G ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      change G.Adj (F x) (F y) ↔ G.Adj x y
      by_cases a : G.degree x=1
      · obtain ⟨i,rfl⟩ := (henum _).mp a
        exact left i y
      · by_cases b : G.degree y=1
        · obtain ⟨i,rfl⟩ := (henum _).mp b
          simpa only [G.adj_comm (F x),G.adj_comm x] using left i x
        · rw [fixed x a,fixed y b] }
  have weights (x : Fin v) : mcount a x=mcount b (iso x) := by
    change mcount a x=mcount b (F x)
    by_cases a' : G.degree x=1
    · obtain ⟨i,rfl⟩ := (henum _).mp a'
      rw [at_tip]
      exact (congrArg Prod.snd (hE i)).symm
    · rw [fixed x a']
      exact inte x a'
  have hist (x : Fin v) : (univ.filter fun i => iso (a i)=x).card=(univ.filter fun i => b i=x).card := by
    obtain ⟨y,rfl⟩ := iso.surjective x
    simpa only [iso.injective.eq_iff,mcount,TerminalOrderOrbit.weight] using weights y
  obtain ⟨f,hf⟩ := terminal_flag_histogram_relabel (fun i => iso (a i)) b hist
  exact ⟨iso,f,hf⟩

end SiblingSites

open Finset SimpleGraph RecognizedSeed TerminalNestedLaw CutObservable SiblingSites in
theorem fixed_core_sibling_histogram_reconstruction {v m q : ℕ} (hv : 2≤v)
    (G : SimpleGraph (Fin v)) [DecidableRel G.Adj] (ht : G.IsTree)
    (t : Fin q ↪ Fin v) (henum : ∀ x,G.degree x=1 ↔ ∃ i,t i=x)
    (parent : Fin q → Fin v) (adj : ∀ i,G.Adj (t i) (parent i)) (nonleaf : ∀ i,G.degree (parent i)≠1)
    (interior : ∀ x,G.degree x≠1 → ∃ F E : Test,∀ y,row G t F E y=if y=x then 1 else 0)
    (terminal : ∀ p,∃ F : Test,∀ i,first G t F i=if parent i=p then 1 else 0)
    (a b : Fin m → Fin v) (ha : ∀ z,∃ i,a i=t z) (hb : ∀ z,∃ i,b i=t z)
    (hlaw : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) :
    ∃ e : G ≃g G,∃ f : Equiv.Perm (Fin m),∀ i,b (f i)=e (a i) := by
  obtain ⟨inte,tip⟩ := recover hv G ht t henum a b ha hb hlaw parent interior terminal
  exact relabel G t henum parent adj nonleaf a b inte tip
