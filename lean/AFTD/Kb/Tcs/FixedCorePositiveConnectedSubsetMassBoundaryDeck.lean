import AFTD.Prelude
import AFTD.Kb.Tcs.FixedCoreNestedPercolationComponentJointLaw
import AFTD.Kb.Tcs.TreeTwoPointHullCard
import AFTD.Kb.Tcs.FixedCoreLeafSpanMetricHull
import AFTD.Kb.Tcs.FixedCoreRecordCount
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.Monomial
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# fixed_core_positive_connected_subset_mass_boundary_deck

Topic: graphs   Node: 798e3376923a

Provenance: helper lemma. Fixed-core reconstruction for unit trees, arXiv:2612.02091v1, Conjecture 4.4 and its terminal observation law.

On an arbitrary finite unit tree with a positive attachment count at every site, two placements with identical original full record laws have the same number of connected vertex subsets for every prescribed cardinality, outer boundary cardinality and positive total attachment count.
-/

open Finset SimpleGraph
namespace CorePercolation
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def boundary (G : SimpleGraph V) (C : Finset V) : Finset V := by
  classical
  exact univ.filter (fun y => y∉C ∧ ∃ x∈C,G.Adj x y)

theorem mem_boundary (G : SimpleGraph V) (C : Finset V) (y : V) :
    y∈boundary G C ↔ y∉C ∧ ∃ x∈C,G.Adj x y := by classical simp [boundary]

theorem component_mem (G : SimpleGraph V) (r x : V) (K : Finset V) :
    x∈component G r K ↔ coreMetricInterval G r x⊆K := by simp [component]

theorem component_sub (G : SimpleGraph V) (r : V) (K : Finset V) : component G r K⊆K :=
  fun x hx => (component_mem ..).mp hx ((core_interval_mem ..).mpr (by simp))

theorem component_mono (G : SimpleGraph V) (r : V) {A B : Finset V} (h : A⊆B) :
    component G r A⊆component G r B := fun _ hx => (component_mem ..).mpr (((component_mem ..).mp hx).trans h)

theorem component_connected (G : SimpleGraph V) (ht : G.IsTree) (r : V) (K : Finset V) (hr : r∈K) :
    (G.induce (component G r K : Set V)).Connected := by
  have middle {x y : V} (h : y∈coreMetricInterval G r x) : coreMetricInterval G r y⊆coreMetricInterval G r x := by
    intro z hz
    apply (core_interval_mem ..).mpr
    have a := (core_interval_mem ..).mp h
    have b := (core_interval_mem ..).mp hz
    have c := ht.connected.dist_triangle (u:=r) (v:=z) (w:=x)
    have d := ht.connected.dist_triangle (u:=z) (v:=y) (w:=x)
    omega
  have root : r∈component G r K := by
    apply (component_mem ..).mpr; intro y hy
    have v := (core_interval_mem ..).mp hy
    rw [dist_self] at v
    have e := ht.connected.dist_eq_zero_iff.mp (by omega : G.dist r y=0)
    rwa [←e]
  apply G.induce_connected_of_patches r root
  intro x hx
  obtain ⟨p,hp⟩ := ht.connected.exists_isPath r x
  refine ⟨{y | y∈p.support},?_,p.start_mem_support,p.end_mem_support,p.connected_induce_support _ _⟩
  intro y hy
  exact (component_mem ..).mpr ((middle ((core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hy))).trans ((component_mem ..).mp hx))

theorem component_eq_iff (G : SimpleGraph V) (ht : G.IsTree) (r : V) (K C : Finset V)
    (cc : (G.induce (C : Set V)).Connected) (hr : r∈C) :
    component G r K=C ↔ C⊆K ∧ Disjoint (boundary G C) K := by
  classical
  constructor
  · intro eq
    have inK : C⊆K := eq ▸ component_sub G r K
    refine ⟨inK,Finset.disjoint_left.mpr ?_⟩
    intro y hy hyK
    obtain ⟨out,x,hx,adj⟩ := (mem_boundary ..).mp hy
    have hU := G.induce_union_connected cc.preconnected (G.induce_pair_connected_of_adj adj).preconnected
      (show ((C : Set V)∩{x,y}).Nonempty from ⟨x,hx,by simp⟩)
    have subU : (C : Set V)∪{x,y}⊆(K : Set V) := by
      intro z hz; rcases hz with hz|hz
      · exact inK hz
      · rcases hz with rfl|rfl
        · exact inK hx
        · exact hyK
    apply out
    rw [←eq,component_mem]
    intro z hz
    exact subU (tree_connected_interval ht hU (Or.inl hr) (Or.inr (by simp)) ((core_interval_mem ..).mp hz))
  · rintro ⟨sub,dj⟩
    apply Subset.antisymm
    · intro y hy
      by_contra out
      obtain ⟨p,hp⟩ := ht.connected.exists_isPath r y
      obtain ⟨d,hd,hx,hz⟩ := p.exists_boundary_dart (C : Set V) hr out
      have hit := p.dart_snd_mem_support_of_mem_darts hd
      have inside := (component_mem ..).mp hy ((core_interval_mem ..).mpr ((tree_metric_path_support ht hp).mp hit))
      exact Finset.disjoint_left.mp dj ((mem_boundary ..).mpr ⟨hz,d.fst,hx,d.adj⟩) inside
    · intro y hy
      exact (component_mem ..).mpr (fun z hz => sub (tree_connected_interval ht cc hr hy ((core_interval_mem ..).mp hz)))

end CorePercolation

open Finset
namespace CorePercolation
theorem frozen_sum {V : Type*} [Fintype V] [DecidableEq V] (S T : Finset V) (disj : Disjoint S T) (a b c : ℕ) :
    (∑ h : V → Fin 3,if S⊆early h ∧ Disjoint T (late h) then massColor a b c h else 0)=
    a^S.card*c^T.card*(a+b+c)^(Fintype.card V-S.card-T.card) := by
  classical
  let ok (v : V) (j : Fin 3):=(v∈S → j=0) ∧ (v∈T → j=2)
  let val (v : V) (j : Fin 3):=if ok v j then colorWeight a b c j else 0
  have allowed (h : V → Fin 3) : S⊆early h ∧ Disjoint T (late h) ↔ ∀ v,ok v (h v) := by
    simp [ok,early,late,Finset.subset_iff,Finset.disjoint_left,forall_and]
  have exp (h : V → Fin 3) : (if S⊆early h ∧ Disjoint T (late h) then massColor a b c h else 0)=∏ v,val v (h v) := by
    by_cases yes : ∀ v,ok v (h v)
    · simp only [if_pos ((allowed h).mpr yes),massColor,val,yes,if_true]
    · rw [if_neg (mt (allowed h).mp yes)]
      obtain ⟨v,hv⟩ := Classical.not_forall.mp yes
      exact (prod_eq_zero (mem_univ v) (show val v (h v)=0 from if_neg hv)).symm
  rw [sum_congr rfl (fun h _ => exp h),←Fintype.prod_sum]
  have local_ (v) : (∑ j,val v j)=(if v∈S then a else if v∈T then c else a+b+c) := by
    by_cases vs : v∈S
    · have nt : v∉T := Finset.disjoint_left.mp disj vs
      simp [val,ok,vs,nt,Fin.sum_univ_succ,colorWeight]
    · by_cases vt : v∈T <;> simp [val,ok,vs,vt,Fin.sum_univ_succ,colorWeight,add_assoc]
  simp_rw [local_]
  rw [prod_ite,prod_ite]
  have h0 : univ.filter (fun v : V => v∈S)=S := by ext; simp
  have h1 : (univ.filter (fun v : V => v∉S)).filter (fun v => v∈T)=T := by
    ext v; simp only [mem_filter,mem_univ,true_and]; exact and_iff_right_of_imp (fun ht => Finset.disjoint_right.mp disj ht)
  have h2 : (univ.filter (fun v : V => v∉S)).filter (fun v => v∉T)=(S∪T)ᶜ := by ext; simp
  simp only [h0,h1,h2,prod_const,card_compl,card_union_of_disjoint disj,Nat.sub_sub,mul_assoc]
end CorePercolation

open Finset Polynomial
namespace ForestCoefficients
private theorem agree_from (P Q : ℤ[X]) (b : ℕ) (h : ∀ n : ℕ,b≤n → P.eval (n : ℤ)=Q.eval (n : ℤ)) : P=Q := by
  apply P.eq_of_infinite_eval_eq Q
  have inj : Function.Injective (fun n : ℕ => ((b+n : ℕ) : ℤ)) := by
    intro n m e
    exact Nat.add_left_cancel (Nat.cast_injective e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro x ⟨n,rfl⟩
  exact h _ (by omega)

private theorem coefficients {I J : Type*} [Fintype I] [Fintype J] (u : I → ℕ) (v : J → ℕ)
    (a : I → ℕ) (b : J → ℕ) (eq : ∀ t : ℕ,∑ i,a i*t^(u i)=∑ j,b j*t^(v j)) (k : ℕ) :
    (∑ i,if u i=k then a i else 0)=(∑ j,if v j=k then b j else 0) := by
  classical
  let P := ∑ i,monomial (u i) (a i : ℤ)
  let Q := ∑ j,monomial (v j) (b j : ℤ)
  have same : P=Q := by
    apply agree_from P Q 0
    intro n _
    simp only [P,Q,eval_finsetSum,eval_monomial]
    exact_mod_cast eq n
  have H := congrArg (fun f : ℤ[X] => f.coeff k) same
  simp only [P,Q,finsetSum_coeff,coeff_monomial] at H
  exact_mod_cast H

theorem cells {I J : Type*} [Fintype I] [Fintype J] (u v w a : I → ℕ) (f g h b : J → ℕ)
    (obs : ∀ x y z : ℕ, ∑ i,a i*x^(u i)*z^(v i)*(x+y+z)^(w i)=
      ∑ j,b j*x^(f j)*z^(g j)*(x+y+z)^(h j)) (k l : ℕ) :
    (∑ i,if u i=k ∧ v i=l then a i else 0)=(∑ j,if f j=k ∧ g j=l then b j else 0) := by
  classical
  have both (x z : ℕ) : ∑ i,a i*x^(u i)*z^(v i)=∑ j,b j*x^(f j)*z^(g j) := by
    let P := ∑ i,monomial (w i) ((a i*x^(u i)*z^(v i) : ℕ) : ℤ)
    let Q := ∑ j,monomial (h j) ((b j*x^(f j)*z^(g j) : ℕ) : ℤ)
    have eq : P=Q := by
      apply agree_from P Q (x+z)
      intro n hn
      have count := obs x (n-(x+z)) z
      rw [show x+(n-(x+z))+z=n by omega] at count
      simp only [P,Q,eval_finsetSum,eval_monomial]
      exact_mod_cast count
    have val := congrArg (fun F : ℤ[X] => F.eval 1) eq
    simp only [P,Q,eval_finsetSum,eval_monomial,one_pow,mul_one] at val
    exact_mod_cast val
  have one (x : ℕ) := coefficients v g (fun i => a i*x^(u i)) (fun j => b j*x^(f j)) (both x) l
  have two := coefficients u f (fun i => if v i=l then a i else 0) (fun j => if g j=l then b j else 0)
    (fun x => by simpa only [ite_mul,zero_mul] using one x) k
  simpa only [ite_and] using two
end ForestCoefficients

open Finset SimpleGraph
namespace CorePercolation
variable {v m : ℕ}

def charge (a : Fin m → Fin v) (C : Finset (Fin v)) : ℕ := (univ.filter (fun i => a i∈C)).card

private theorem equal_of_charge (a : Fin m → Fin v) (full : Function.Surjective a) {C D : Finset (Fin v)}
    (le : C⊆D) (eq : charge a C=charge a D) : C=D := by
  have sub : univ.filter (fun i => a i∈C)⊆univ.filter (fun i => a i∈D) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,le (mem_filter.mp hi).2⟩
  have same := eq_of_subset_of_card_le sub eq.ge
  apply Subset.antisymm le
  intro y hy
  obtain ⟨i,rfl⟩ := full y
  have inside : i∈univ.filter (fun i => a i∈D) := mem_filter.mpr ⟨mem_univ _,hy⟩
  rw [←same] at inside
  exact (mem_filter.mp inside).2

private theorem events (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a : Fin m → Fin v) (full : Function.Surjective a)
    (r : Fin m) (h : Fin v → Fin 3) (c : ℕ) (C : Finset (Fin v)) :
    (a r∈C ∧ (G.induce (C : Set (Fin v))).Connected ∧ charge a C=c ∧ C⊆early h ∧ Disjoint (boundary G C) (late h)) ↔
    (a r∈early h ∧ contents G a (a r) (early h)=c ∧ contents G a (a r) (late h)=c) ∧ C=component G (a r) (early h) := by
  classical
  have sub : early h⊆late h := by intro y hy;exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hy).2]; decide⟩
  constructor
  · rintro ⟨hr,hc,hm,he,hd⟩
    have e := (component_eq_iff G ht (a r) (early h) C hc hr).mpr ⟨he,hd.mono_right sub⟩
    have d := (component_eq_iff G ht (a r) (late h) C hc hr).mpr ⟨he.trans sub,hd⟩
    exact ⟨⟨he hr,show charge a (component G (a r) (early h))=c by rwa [e],
      show charge a (component G (a r) (late h))=c by rwa [d]⟩,e.symm⟩
  · rintro ⟨⟨hr,e,d⟩,rfl⟩
    have eq := equal_of_charge a full (component_mono G (a r) sub) (e.trans d.symm)
    have hc := component_connected G ht (a r) (early h) hr
    have root : a r∈component G (a r) (early h) := by
      apply (component_mem ..).mpr; intro y hy
      have z := (core_interval_mem ..).mp hy
      rw [dist_self] at z
      have same := ht.connected.dist_eq_zero_iff.mp (by omega : G.dist (a r) y=0)
      rwa [←same]
    exact ⟨root,hc,e,component_sub ..,((component_eq_iff G ht _ _ _ hc root).mp eq.symm).2⟩

open Classical in
theorem expansion (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a : Fin m → Fin v) (full : Function.Surjective a)
    (p s z c : ℕ) :
    (∑ h : Fin v → Fin 3,massColor p s z h*(∑ r : Fin m,if a r∈early h ∧ contents G a (a r) (early h)=c ∧
      contents G a (a r) (late h)=c then 1 else 0))=
    ∑ C : Finset (Fin v),(if (G.induce (C : Set (Fin v))).Connected ∧ charge a C=c then charge a C else 0)*
      p^C.card*z^(boundary G C).card*(p+s+z)^(v-C.card-(boundary G C).card) := by
  classical
  let ok (h : Fin v → Fin 3) (r : Fin m) := a r∈early h ∧ contents G a (a r) (early h)=c ∧ contents G a (a r) (late h)=c
  let geom (C : Finset (Fin v)) := (G.induce (C : Set (Fin v))).Connected ∧ charge a C=c
  let mask (C : Finset (Fin v)) (h : Fin v → Fin 3) := C⊆early h ∧ Disjoint (boundary G C) (late h)
  let E (h : Fin v → Fin 3) (r : Fin m) (C : Finset (Fin v)) := if a r∈C ∧ geom C ∧ mask C h then massColor p s z h else 0
  have row (h : Fin v → Fin 3) (r : Fin m) : massColor p s z h*(if ok h r then 1 else 0)=∑ C,E h r C := by
    have iff_ (C : Finset (Fin v)) : (a r∈C ∧ geom C ∧ mask C h) ↔ ok h r ∧ C=component G (a r) (early h) := by
      simpa only [geom,mask,ok,and_assoc] using events G ht a full r h c C
    simp only [E,iff_]
    by_cases yes : ok h r <;> simp [yes]
  have count (C : Finset (Fin v)) :
      (∑ h,∑ r,E h r C)=(if geom C then charge a C else 0)*p^C.card*z^(boundary G C).card*
        (p+s+z)^(v-C.card-(boundary G C).card) := by
    by_cases good : geom C
    · have term (h) : (∑ r,E h r C)=(if mask C h then massColor p s z h else 0)*charge a C := by
        by_cases yes : mask C h
        · simp only [E,good,yes,and_true,if_true,charge,card_filter,mul_sum,mul_ite,mul_one,mul_zero]
        · simp [E,yes]
      have dj : Disjoint C (boundary G C) := Finset.disjoint_left.mpr (fun _ h1 h2 => ((mem_boundary ..).mp h2).1 h1)
      simp_rw [term]; rw [←sum_mul]
      have val := frozen_sum C (boundary G C) dj p s z
      change (∑ h,if mask C h then massColor p s z h else 0)=_ at val
      rw [val,if_pos good,Fintype.card_fin]; ring
    · simp [E,good]
  change (∑ h,massColor p s z h*(∑ r,if ok h r then 1 else 0))=_
  simp_rw [mul_sum,row]
  calc _ = ∑ C,∑ h,∑ r,E h r C := by
          simp_rw [show ∀ h,(∑ r,∑ C,E h r C)=∑ C,∑ r,E h r C from fun h => sum_comm]; rw [sum_comm]
       _ = _ := sum_congr rfl (fun C _ => count C)
end CorePercolation

open Finset SimpleGraph
namespace CorePercolation

noncomputable def connectedDeck {v m : ℕ} (G : SimpleGraph (Fin v)) (a : Fin m → Fin v) (k l c : ℕ) : ℕ := by
  classical
  exact (univ.filter (fun C : Finset (Fin v) => C.card=k ∧ (boundary G C).card=l ∧
    (G.induce (C : Set (Fin v))).Connected ∧ charge a C=c)).card
end CorePercolation

open Finset SimpleGraph CorePercolation in
theorem fixed_core_positive_connected_subset_mass_boundary_deck {v m : ℕ} (G : SimpleGraph (Fin v)) (ht : G.IsTree) (a b : Fin m → Fin v)
    (ha : Function.Surjective a) (hb : Function.Surjective b)
    (law : ∀ w,fixed_core_record_count G a w=fixed_core_record_count G b w) (k l c : ℕ) (pos : 0<c) :
    connectedDeck G a k l c=connectedDeck G b k l c := by
  classical
  let wt (w : Fin m → Fin v) (C : Finset (Fin v)) := if (G.induce (C : Set (Fin v))).Connected ∧ charge w C=c then charge w C else 0
  let u (C : Finset (Fin v)) := C.card
  let s (C : Finset (Fin v)) := (boundary G C).card
  let t (C : Finset (Fin v)) := v-u C-s C
  have rows := ForestCoefficients.cells u s t (wt a) u s t (wt b)
    (fun x y z => (expansion G ht a ha x y z c).symm.trans
      ((fixed_core_nested_percolation_component_joint_law G ht a b law x y z c c).trans (expansion G ht b hb x y z c))) k l
  have tr (w : Fin m → Fin v) :
      (∑ C : Finset (Fin v),if u C=k ∧ s C=l then wt w C else 0)=c*connectedDeck G w k l c := by
    simp only [connectedDeck,card_filter,mul_sum]
    apply sum_congr rfl
    intro C _
    by_cases h1 : C.card=k <;> by_cases h2 : (boundary G C).card=l <;>
      by_cases h3 : (G.induce (C : Set (Fin v))).Connected <;> by_cases h4 : charge w C=c <;>
      simp [u,s,wt,h1,h2,h3,h4]
  exact Nat.eq_of_mul_eq_mul_left pos ((tr a).symm.trans (rows.trans (tr b)))
