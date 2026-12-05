import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreIidPolynomialObservability
import AFTD.Kb.Tcs.FixedCoreHullRecordCoupling
import AFTD.Kb.Tcs.TreeMetricHullOfAllTerminals
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull

/-!
# fixed_core_spanning_polynomial_observability

Topic: graphs   Node: 8e54032301ed

Provenance: helper lemma. Finite extraction of the terminal mass flags in arXiv:2612.02091v1, Corollary 4.6.

For a finite tree with q enumerated terminals, form the polynomial of degree k for each specified prefix-size record of q+k vertex draws spanning the core. Each distinct vertex word contributes the monomial of its multiplicities after removing one copy of each terminal. For two original leaf placements giving the same complete length law, the rational evaluations of these polynomials on their integer attachment masses agree; each terminal must have positive mass in the first placement.
-/

open Finset SimpleGraph

theorem coreDrawHull_full_iff {v q r : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q) (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x)
    (g : Fin r → Fin v) : (coreDrawHull G g r).card = v ↔ ∀ i, ∃ j, g j = t i := by
  classical
  have hu : (coreDrawHull G g r).card = v ↔ coreDrawHull G g r = univ := by
    simpa using (card_eq_iff_eq_univ (s := coreDrawHull G g r))
  rw [hu]
  constructor
  · intro h i
    have hm : t i ∈ coreDrawHull G g r := h ▸ mem_univ _
    obtain ⟨j,_,hj⟩ := (coreDrawPrefix_mem ..).mp
      ((tree_metric_hull_terminal_iff ht _ ((hd _).mpr ⟨i,rfl⟩)).mp hm)
    exact ⟨j,hj⟩
  · intro hh
    have cover (i : Fin q) : t i ∈ coreDrawPrefix g r := by
      obtain ⟨j,hj⟩ := hh i
      exact (coreDrawPrefix_mem ..).mpr ⟨j,j.isLt,hj⟩
    exact tree_metric_hull_of_all_terminals ht ⟨_,cover ⟨0,hq⟩⟩
      (fun x hx => by obtain ⟨i,rfl⟩ := (hd x).mp hx; exact cover i)

theorem exact_terminal_word_iff {I V : Type*} [Finite I] (t : I ↪ V) (g : I → V) :
    (∀ i, ∃ j, g j=t i) ↔ ∃ p : Equiv.Perm I, g=fun j => t (p j) := by
  classical
  constructor
  · intro h
    choose f hf using h
    have hinj : Function.Injective f := fun i j he => t.injective
      ((hf i).symm.trans ((congrArg g he).trans (hf j)))
    let E := Equiv.ofBijective f ⟨hinj,Finite.injective_iff_surjective.mp hinj⟩
    refine ⟨E.symm,funext fun j => ?_⟩
    have h' := hf (E.symm j)
    change g (E (E.symm j)) = _ at h'
    simpa using h'
  · rintro ⟨p,rfl⟩ i
    exact ⟨p.symm i,by simp⟩

theorem iid_spanning_minimum_weight {v q : ℕ} (G : SimpleGraph (Fin v)) [DecidableRel G.Adj]
    (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q) (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x)
    (x : Fin v → ℕ) :
    (∑ g : Fin q → Fin v, (if (iidCoreSignature G g (Fin.last q))=v then 1 else 0) * ∏ i, x (g i)) =
      Fintype.card (Equiv.Perm (Fin q)) * ∏ i, x (t i) := by
  classical
  let f := fun (p : Equiv.Perm (Fin q)) j => t (p j)
  have hinj : Function.Injective f := fun p p' h => Equiv.ext (fun i => t.injective (congrFun h i))
  have hset : univ.filter (fun g : Fin q → Fin v => (coreDrawHull G g q).card=v) = univ.image f := by
    ext g
    simp only [mem_filter,mem_univ,true_and,mem_image]
    rw [coreDrawHull_full_iff G ht t hq hd,exact_terminal_word_iff t]
    exact exists_congr fun p => eq_comm
  change (∑ g : Fin q → Fin v, (if (coreDrawHull G g q).card=v then 1 else 0) * _) = _
  simp only [ite_mul,one_mul,zero_mul,←sum_filter]
  rw [hset,sum_image (fun _ _ _ _ h => hinj h)]
  have hp (p : Equiv.Perm (Fin q)) : (∏ i, x (f p i)) = ∏ i, x (t i) :=
    Equiv.prod_comp p (fun i => x (t i))
  simp_rw [hp]
  simp

theorem fixed_core_terminal_weight_product_observable {v m q : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q)
    (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v)
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) :
    (∏ i, coreLocationWeight a (t i)) = ∏ i, coreLocationWeight b (t i) := by
  have he := fixed_core_iid_polynomial_observability (r := q) G ht a b hlaw
    (fun s => if s (Fin.last q)=v then 1 else 0)
  rw [iid_spanning_minimum_weight G ht t hq hd,iid_spanning_minimum_weight G ht t hq hd] at he
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos he

def terminalExtraMultiplicity {v q r : ℕ} (t : Fin q ↪ Fin v) (g : Fin r → Fin v) (x : Fin v) : ℕ :=
  (univ.filter (fun i => g i=x)).card - if x ∈ univ.image t then 1 else 0

theorem terminal_extra_word_factor {v q r : ℕ} (t : Fin q ↪ Fin v) (g : Fin r → Fin v)
    (hg : ∀ i, ∃ j,g j=t i) (x : Fin v → ℕ) :
    (∏ j, x (g j)) = (∏ i, x (t i)) * ∏ u, x u ^ terminalExtraMultiplicity t g u := by
  classical
  have hd (u : Fin v) : (if u ∈ univ.image t then 1 else 0) ≤ (univ.filter fun j => g j=u).card := by
    split_ifs with h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      obtain ⟨j,hj⟩ := hg i
      exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    · exact Nat.zero_le _
  have hp (u : Fin v) : x u ^ (univ.filter (fun j => g j=u)).card =
      (if u ∈ univ.image t then x u else 1) * x u ^ terminalExtraMultiplicity t g u := by
    have hsum := Nat.add_sub_of_le (hd u)
    unfold terminalExtraMultiplicity
    by_cases h : u ∈ univ.image t
    · simp only [if_pos h] at *
      rw [←pow_succ']; congr 1; omega
    · simp [h]
  have all : (∏ j, x (g j)) = ∏ u, x u ^ (univ.filter (fun j => g j=u)).card := by
    simpa [Fintype.card_subtype] using (Fintype.prod_fiberwise' g x).symm
  rw [all]
  simp_rw [hp]
  rw [prod_mul_distrib]
  congr 1
  rw [←prod_filter]
  have hh : univ.filter (fun u => u ∈ univ.image t) = univ.image t := by ext; simp
  rw [hh,prod_image (fun _ _ _ _ h => t.injective h)]

noncomputable def coreSpanningPolynomial {v q : ℕ} (G : SimpleGraph (Fin v)) (t : Fin q ↪ Fin v)
    (k : ℕ) (w : Fin (q+k+1) → ℕ) : MvPolynomial (Fin v) ℚ := by
  classical
  exact ∑ g ∈ (univ : Finset (Fin (q+k) → Fin v)).filter
    (fun g => (∀ i, ∃ j,g j=t i) ∧ iidCoreSignature G g=w),
      ∏ x, MvPolynomial.X x ^ terminalExtraMultiplicity t g x

open Finset SimpleGraph in
theorem fixed_core_spanning_polynomial_observability {v m q : ℕ} (G : SimpleGraph (Fin v))
    [DecidableRel G.Adj] (ht : G.IsTree) (t : Fin q ↪ Fin v) (hq : 0 < q)
    (hd : ∀ x, G.degree x=1 ↔ ∃ i,t i=x) (a b : Fin m → Fin v) (ha : ∀ i, ∃ j, a j=t i)
    (hlaw : ∀ w, fixed_core_record_count G a w = fixed_core_record_count G b w) (k : ℕ)
    (w : Fin (q+k+1) → ℕ) :
    MvPolynomial.eval (fun i => (coreLocationWeight a i : ℚ)) (coreSpanningPolynomial G t k w) =
      MvPolynomial.eval (fun i => (coreLocationWeight b i : ℚ)) (coreSpanningPolynomial G t k w) := by
  classical
  let T := fun (s : Fin (q+k+1) → ℕ) => if s (Fin.last (q+k))=v ∧ s=w then 1 else 0
  let S := univ.filter (fun g : Fin (q+k) → Fin v => (∀ i, ∃ j,g j=t i) ∧ iidCoreSignature G g=w)
  have hmap (x : Fin v → ℕ) : (∑ g : Fin (q+k) → Fin v, T (iidCoreSignature G g) * ∏ j, x (g j)) =
      (∏ i, x (t i)) * ∑ g ∈ S, ∏ u, x u ^ terminalExtraMultiplicity t g u := by
    rw [mul_sum]
    unfold T
    simp only [ite_mul,one_mul,zero_mul,←sum_filter]
    have hs : univ.filter (fun g : Fin (q+k) → Fin v => iidCoreSignature G g (Fin.last (q+k))=v ∧
        iidCoreSignature G g=w) = S := by
      ext g
      simp only [S,mem_filter,mem_univ,true_and]
      exact and_congr_left fun _ => coreDrawHull_full_iff G ht t hq hd g
    rw [hs]
    exact sum_congr rfl fun g hg => terminal_extra_word_factor t g (mem_filter.mp hg).2.1 x
  have hprod := fixed_core_terminal_weight_product_observable G ht t hq hd a b hlaw
  have hp : 0 < ∏ i, coreLocationWeight a (t i) := by
    apply prod_pos
    intro i _
    obtain ⟨j,hj⟩ := ha i
    exact card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have he := fixed_core_iid_polynomial_observability G ht a b hlaw T
  rw [hmap,hmap,←hprod] at he
  have hcancel := Nat.eq_of_mul_eq_mul_left hp he
  unfold coreSpanningPolynomial
  simp only [map_sum,map_prod,map_pow,MvPolynomial.eval_X]
  exact_mod_cast hcancel
