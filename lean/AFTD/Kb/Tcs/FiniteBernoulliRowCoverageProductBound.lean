import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteMarkingSingleLeafAverage
import AFTD.Kb.Tcs.LeafMarkingDisjointFactor

/-!
# finite_bernoulli_row_coverage_product_bound

Topic: combinatorics   Node: e4e987708185

Provenance: helper lemma. ArXiv:2612.00371v1, Conjecture 8.2. Arbitrary-deficit minimal-transversal weight.

If each point of a finite ground set is marked independently with probability q, the probability all rows are hit is at least the product of the individual row-hit probabilities. An empty row and the boundary probabilities q=0,1 are allowed.
-/

namespace TransversalBernoulli
open Finset
open scoped Classical
variable {V : Type*} [DecidableEq V]
noncomputable def avg (q : ℝ) (K : Finset V) (g : Finset V → ℝ) :=
  ∑ Q ∈ K.powerset, q^Q.card * (1-q)^(K.card-Q.card) * g Q
theorem factor (q : ℝ) (K H : Finset V) (g : Finset V → ℝ) (dj : Disjoint K H) :
    avg q (K ∪ H) g = avg q K (fun Q => avg q H (fun R => g (Q ∪ R))) := by
  classical
  unfold avg
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun P _ => (P ∩ K, P ∩ H))
      (fun QR _ => QR.1 ∪ QR.2) ?_ ?_ ?_ ?_ ?_
  · intro P hP
    simp only [Finset.mem_product, Finset.mem_powerset]
    exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
  · intro QR hQR
    simp only [Finset.mem_product, Finset.mem_powerset] at hQR
    simp only [Finset.mem_powerset]
    exact Finset.union_subset_union hQR.1 hQR.2
  · intro P hP
    have hsub := Finset.mem_powerset.mp hP
    ext x
    simp only [Finset.mem_union, Finset.mem_inter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases Finset.mem_union.mp (hsub hx) with hxK | hxH
      · exact Or.inl ⟨hx, hxK⟩
      · exact Or.inr ⟨hx, hxH⟩
  · intro QR hQR
    obtain ⟨hQ, hR⟩ := Finset.mem_product.mp hQR
    have hQ := Finset.mem_powerset.mp hQ
    have hR := Finset.mem_powerset.mp hR
    apply Prod.ext <;> ext x <;> simp only [Finset.mem_union, Finset.mem_inter]
    · constructor
      · rintro ⟨hx | hx, hxK⟩
        · exact hx
        · exact False.elim ((Finset.disjoint_left.mp dj) hxK (hR hx))
      · intro hx
        exact ⟨Or.inl hx, hQ hx⟩
    · constructor
      · rintro ⟨hx | hx, hxH⟩
        · exact False.elim ((Finset.disjoint_left.mp dj) (hQ hx) hxH)
        · exact hx
      · intro hx
        exact ⟨Or.inr hx, hR hx⟩
  · intro P hP
    have hsub := Finset.mem_powerset.mp hP
    have hparts : (P ∩ K) ∪ (P ∩ H) = P := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      · intro hx
        rcases Finset.mem_union.mp (hsub hx) with hxK | hxH
        · exact Or.inl ⟨hx, hxK⟩
        · exact Or.inr ⟨hx, hxH⟩
    have hparts_dis : Disjoint (P ∩ K) (P ∩ H) :=
      dj.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard : P.card = (P ∩ K).card + (P ∩ H).card := by
      conv_lhs => rw [← hparts, Finset.card_union_of_disjoint hparts_dis]
    have hQ : (P ∩ K).card ≤ K.card := Finset.card_le_card Finset.inter_subset_right
    have hR : (P ∩ H).card ≤ H.card := Finset.card_le_card Finset.inter_subset_right
    have hmissing : (K ∪ H).card - P.card =
        (K.card - (P ∩ K).card) + (H.card - (P ∩ H).card) := by
      rw [Finset.card_union_of_disjoint dj, hcard]
      omega
    rw [hparts, hmissing, hcard, pow_add, pow_add]
    ring

theorem congr_on (q : ℝ) (K : Finset V) {f g : Finset V → ℝ} (eq : ∀ Q ⊆ K, f Q=g Q) :
    avg q K f=avg q K g := by
  unfold avg; apply sum_congr rfl; intro Q h; rw [eq Q (mem_powerset.mp h)]
theorem mono (q : ℝ) (q0 : 0≤q) (q1 : q≤1) (K : Finset V) {f g : Finset V → ℝ}
    (le_ : ∀ Q ⊆ K,f Q≤g Q) : avg q K f ≤ avg q K g := by
  unfold avg; apply sum_le_sum; intro Q h
  exact mul_le_mul_of_nonneg_left (le_ Q (mem_powerset.mp h)) (mul_nonneg (pow_nonneg q0 _) (pow_nonneg (sub_nonneg.mpr q1) _))
variable [Fintype V]
theorem const (q : ℝ) (K : Finset V) (c : ℝ) : avg q K (fun _ => c)=c := by
  have h := TransversalLeaf.atom_sum (1-q) K
  simp only [TransversalLeaf.atom,sub_sub_cancel] at h
  unfold avg; rw [←sum_mul,h,one_mul]
theorem scalar (q : ℝ) (K : Finset V) (c : ℝ) (f : Finset V → ℝ) :
    avg q K (fun Q => f Q*c) = avg q K f * c := by
  unfold avg; rw [sum_mul]; apply sum_congr rfl; intro Q _; ring
theorem add_sum {I : Type*} (q : ℝ) (K : Finset V) (J : Finset I) (f : I → Finset V → ℝ) :
    avg q K (fun Q => ∑ i∈J,f i Q) = ∑ i∈J,avg q K (f i) := by
  unfold avg; simp_rw [mul_sum]; exact sum_comm
theorem complement (q : ℝ) (K : Finset V) (f : Finset V → ℝ) :
    avg q K (fun Q => 1 - f Q) = 1-avg q K f := by
  calc _ = avg q K (fun _ => 1) - avg q K f := by simp [avg,mul_sub,sum_sub_distrib]
       _ = _ := by rw [const]
theorem add_bit (q : ℝ) (K : Finset V) (x : V) (hx : x∉K) (f : Finset V → ℝ) :
    avg q (insert x K) f = (1-q)*avg q K f + q*avg q K (fun Q => f (insert x Q)) := by
  rw [←singleton_union, factor q {x} K f (by simpa using hx)]
  have sp : ({x} : Finset V).powerset = {∅,{x}} := by
    ext S; simp only [mem_powerset,subset_singleton_iff,mem_insert,mem_singleton]
  conv_lhs => unfold avg; rw [sp]
  simp [singleton_union,avg]
theorem containment (q : ℝ) (K S : Finset V) (h : S⊆K) :
    avg q K (fun Q => if S⊆Q then 1 else 0) = q^S.card := by
  classical
  induction K using Finset.induction_on generalizing S with
  | empty =>
    have z := subset_empty.mp h; subst S; simp [avg]
  | @insert x K hx ih =>
    rw [add_bit q K x hx]
    by_cases xs : x∈S
    · have e0 : avg q K (fun Q => if S ⊆ Q then (1:ℝ) else 0)=0 := by
        calc _ = avg q K (fun _ => 0) := by
                apply congr_on; intro Q qk
                simp [show ¬ S ⊆ Q from fun sq => hx (qk (sq xs))]
             _ = 0 := const ..
      have e1 : avg q K (fun Q => if S ⊆ insert x Q then (1:ℝ) else 0) = q^(S.erase x).card := by
        rw [←ih (S.erase x) (by intro y hy; exact (mem_insert.mp (h (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1)]
        apply congr_on; intro Q _
        have eq : S ⊆ insert x Q ↔ S.erase x ⊆ Q := by
          constructor
          · intro si y hy; exact (mem_insert.mp (si (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
          · intro er y hy; by_cases eq : y=x
            · simp [eq]
            · exact mem_insert_of_mem (er (mem_erase.mpr ⟨eq,hy⟩))
        simp only [eq]
      rw [e0,e1,←card_erase_add_one xs,pow_succ]; ring
    · have sk : S ⊆ K := by
        intro y hy; exact (mem_insert.mp (h hy)).resolve_left (fun e => xs (e ▸ hy))
      have eq : ∀ Q : Finset V, S ⊆ insert x Q ↔ S ⊆ Q := by
        intro Q; constructor
        · intro hi y hy; exact (mem_insert.mp (hi hy)).resolve_left (fun e => xs (e ▸ hy))
        · exact fun hi => hi.trans (subset_insert x Q)
      simp only [eq,ih S sk]; ring
theorem avoid (q : ℝ) (K E : Finset V) :
    avg q K (fun Q => if Disjoint Q E then 1 else 0) = (1-q)^(K ∩ E).card := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [avg]
  | @insert x K hx ih =>
    rw [add_bit q K x hx,ih]
    by_cases xe : x∈E
    · have eq : (insert x K) ∩ E = insert x (K ∩ E) := by ext y; by_cases h : y=x <;> simp [h,xe]
      simp only [disjoint_insert_left,xe,not_true_eq_false,false_and,if_false,const,eq,
        card_insert_of_notMem (fun h => hx (mem_inter.mp h).1),pow_succ]
      ring
    · have eq : (insert x K) ∩ E = K ∩ E := by ext y; by_cases e : y=x <;> simp [e,xe]
      simp only [disjoint_insert_left,xe,not_false_eq_true,true_and,ih,eq]; ring
theorem hit (q : ℝ) (K E : Finset V) :
    avg q K (fun Q => if ¬ Disjoint Q E then 1 else 0) = 1-(1-q)^(K ∩ E).card := by
  classical
  rw [←avoid,←complement]
  apply congr_on; intro Q _; by_cases e : Disjoint Q E <;> simp [e]

theorem positive_association {q : ℝ} (q0 : 0≤q) (q1 : q≤1)
    (f g : Finset V → ℝ) (f0 : 0≤f) (g0 : 0≤g) (fm : Monotone f) (gm : Monotone g) :
    avg q univ f * avg q univ g ≤ avg q univ (fun Q => f Q*g Q) := by
  classical
  let K : Finset V := univ
  let μ (Q : Finset V) := q^Q.card*(1-q)^(K.card-Q.card)
  have modl (A B : Finset V) : μ A * μ B = μ (A ∩ B) * μ (A ∪ B) := by
    have card := card_union_add_card_inter A B
    have cA : A.card≤K.card := card_le_card (subset_univ _)
    have cB : B.card≤K.card := card_le_card (subset_univ _)
    have cI : (A∩B).card≤K.card := card_le_card (subset_univ _)
    have cU : (A∪B).card≤K.card := card_le_card (subset_univ _)
    calc _ = q^(A.card+B.card)*(1-q)^((K.card-A.card)+(K.card-B.card)) := by
                 dsimp only [μ]; rw [pow_add,pow_add]; ring
         _ = q^((A∩B).card+(A∪B).card)*(1-q)^((K.card-(A∩B).card)+(K.card-(A∪B).card)) := by
                 congr 2 <;> omega
         _ = _ := by dsimp only [μ]; rw [pow_add,pow_add]; ring
  have total : (∑ Q, μ Q)=1 := by simpa [avg,μ,K] using const q (univ : Finset V) 1
  have hz : 0≤μ := fun Q => mul_nonneg (pow_nonneg q0 _) (pow_nonneg (sub_nonneg.mpr q1) _)
  have result := fkg f g μ hz f0 g0 fm gm (fun A B => (modl A B).le)
  rw [total,one_mul] at result
  simpa [avg,μ,K] using result

def hits (R : Finset (Finset V)) (Q : Finset V) := ∀ E∈R, ¬Disjoint Q E
noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0
theorem hits_lower {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (R : Finset (Finset V)) :
    ∏ E∈R,(1-(1-q)^E.card) ≤ avg q univ (fun Q => flag (hits R Q)) := by
  classical
  have mt (E : Finset V) : Monotone (fun Q => flag (¬ Disjoint Q E)) := by
    intro A B ab
    by_cases e : Disjoint B E
    · simp [flag,e,e.mono_left ab]
    · by_cases t : Disjoint A E <;> simp [flag,e,t]
  have mt' (C : Finset (Finset V)) : Monotone (fun Q => flag (hits C Q)) := by
    intro A B ab
    by_cases e : hits C A
    · have eb : hits C B := fun E h d => e E h (d.mono_left ab)
      simp [flag,e,eb]
    · by_cases eb : hits C B <;> simp [flag,e,eb]
  induction R using Finset.induction_on with
  | empty => simp [hits,flag,const]
  | @insert E R he ih =>
    rw [prod_insert he]
    have bound := positive_association q0 q1 (fun Q => flag (¬Disjoint Q E)) (fun Q => flag (hits R Q))
      (by intro Q; simp [flag]; split <;> norm_num) (by intro Q; simp [flag]; split <;> norm_num) (mt E) (mt' R)
    have marg : avg q univ (fun Q => flag (¬Disjoint Q E)) = 1-(1-q)^E.card  := by
      calc _ = avg q univ (fun Q => if ¬ Disjoint Q E then 1 else 0) := by
                 apply congr_on; intro Q _; by_cases h : Disjoint Q E <;> simp [flag,h]
           _ = _ := by rw [hit,univ_inter]
    rw [marg] at bound
    have m0 : 0≤1-(1-q)^E.card := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr q1) (by linarith))
    refine (mul_le_mul_of_nonneg_left ih m0).trans (bound.trans_eq ?_)
    apply congr_on; intro Q _
    have eq : hits (insert E R) Q ↔ ¬ Disjoint Q E ∧ hits R Q := by simp [hits]
    by_cases h : Disjoint Q E <;> by_cases r : hits R Q <;> simp [flag,eq,h,r]
end TransversalBernoulli

open TransversalBernoulli Finset in
open scoped Classical in
theorem finite_bernoulli_row_coverage_product_bound {V : Type*} [Fintype V] [DecidableEq V] {q : ℝ} (q0 : 0≤q) (q1 : q≤1) (R : Finset (Finset V)) :
    ∏ E∈R,(1-(1-q)^E.card) ≤ avg q univ (fun Q => flag (hits R Q)) := by
  exact TransversalBernoulli.hits_lower q0 q1 R
