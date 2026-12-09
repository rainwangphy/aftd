import AFTD.Prelude
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.Op1056AntepenultimateFailureTwoLiftsObstruction
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.Op1056PackingLargerThanCover
import AFTD.Kb.Tcs.Op1056PenultimateCounterexampleSmallBox
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates
import AFTD.Kb.Tcs.Op1056PrefixAgreementCodeObstruction
import AFTD.Kb.Tcs.Op1056PrimePowerPrefixThroughRecursiveTail
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.Tcs.Op1056RepeatedMinimumObstruction
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.Op1056TernaryMultiplicityAtMostFive
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.Op1056BalancedBinaryTernaryPacking
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.Weight
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op_1056_wcp_cartesian_product_complete_graphs_recursive_bound

Topic: graphs   Node: f071714cbcd0

Provenance: formalization of a published result. Source: arXiv:2611.03956, Conjecture 5.6

Let t ≥ 5 and let 2 ≤ a 0 ≤ a 1 ≤ ... ≤ a (t-1) be a sequence of positive integers. If the Cartesian product graph K_{a 0} □ ... □ K_{a (t-1)} has the well-covered powers property, then the recursive alphabet-size inequality a j ≥ 1 + ∑_{i < j} (a i - 1) holds for all j : Fin t with 2 ≤ j.
-/

namespace WCPRecursiveAlphabetProof

namespace WCPLongFinite
open WCPLiftCoverage (budget kills minima low_count few_count)
open WCPTwoLiftFinite (ordinaryPrimes weightPrimes subfields rowHeads mass ceiling minimumBudget)

def rows (n d : ℕ) : List (List ℕ) :=
  match n,d with
  | 2,3 => [[2,3],[3,3]]
  | 3,2 => [[2,2,2]]
  | _,_ => rowHeads n d

def tags (free : Bool) (c k : ℕ) : ℕ :=
  if free=true ∧ k=0 then 1 else min c (k+2)

def labels (xs : List ℕ) (p k : ℕ) : ℕ :=
  if h:(xs.length+k)%p < xs.length then xs[(xs.length+k)%p]*p^((xs.length+k)/p)
  else p^((xs.length+k)/p+1)

def worst (n d p k : ℕ) : ℕ :=
  if (n+k)%p < n then d*p^((n+k)/p) else p^((n+k)/p+1)

def eight (xs : List ℕ) (d p : ℕ) (free : Bool) : Bool :=
  (List.range 8).all (fun k => decide
    (tags free (budget xs/d+1) k*labels xs p k ≤ 2^k*(budget xs+d-1)+1))

def worstEight (n d p B : ℕ) : Bool :=
  (List.range 8).all (fun k => decide
    ((k+2)*worst n d p k ≤ 2^k*(B+d-1)+1))

def leaf (xs : List ℕ) (d : ℕ) : Bool :=
  let n:=xs.length
  let B:=budget xs
  let q:=B+d
  let A:=xs.getLast?.getD 0
  let all:=d::xs
  let b:=all.count 2
  let c:=all.count 3
  decide (B < d ∨ 4 < b ∨ 5 < c ∨ 3*((2*b+c+5)/6) < b+c) ||
    all.any (kills all) ||
    ordinaryPrimes.any (fun p => decide (max A (n+3) ≤ p ∧ (p ≤ d ∨ 2*p ≤ q ∧ eight xs d p false=true))) ||
    weightPrimes.any (fun p => decide (d < p ∧ n+3 ≤ p ∧ mass d xs < p ∧ p ≤ q ∧
        (B/d+1)*p ≤ 2*q-1 ∧ eight xs d p true=true)) ||
    subfields.any (fun f => let U:=f.2.1; let Q:=f.2.2
      decide (A ≤ U ∧ U ≤ d ∧ n+2 ≤ Q ∧ (n+3 ≤ Q ∨ 3 ≤ d) ∧ Q ≤ q)) ||
    (rows n d).contains xs

def ceiling (n : ℕ) : ℕ :=
  ([17,19,23,29,31,37,41].find? (fun p => decide (max 16 (n+8) ≤ p))).getD 0


def primeCut (d M n B : ℕ) : Bool :=
  ordinaryPrimes.any (fun p => decide (max M (n+3) ≤ p ∧
    (p ≤ d ∨ 2*p ≤ B+d ∧ worstEight n M p B=true)))

def walk (d : ℕ) (A : ℕ) (acc : List ℕ) (U money c2 c3 : ℕ) : ℕ → Bool
  | 0 => leaf acc d
  | r+1 =>
    let left:=r+1
    if budget acc+left*(U-1) < d then true
    else if primeCut d (max U (acc.foldr max 0)) (left+acc.length) (budget acc+minimumBudget left c2 c3) then true
    else if money < left ∨ money < 2*left-(4-c2) ∨ money < 3*left-2*(4-c2)-(5-c3) then true
    else (List.range (min U (money-r+1)+1)).all (fun v =>
      if v < 2 ∨ (v=2 ∧ 4-c2 < left) ∨ (v=3 ∧ 9-c2-c3 < left) ∨
          (v=3 ∧ 5 ≤ c3) then true
      else walk d A (v::acc) v (money-(v-1)) (c2+(if v=2 then 1 else 0)) (c3+(if v=3 then 1 else 0)) r)


def sector (n d : ℕ) : Bool :=
  walk d d [] d (2*ceiling n-d-1) (if d=2 then 1 else 0) (if d=3 then 1 else 0) n

def dimension (n : ℕ) : Bool :=
  (List.range' 2 (max 16 (n+8)-2)).all (sector n)

end WCPLongFinite

namespace WCPLongFinite
open WCPLiftCoverage (budget kills minima low_count few_count)
open WCPTwoLiftFinite (ordinaryPrimes weightPrimes subfields rowHeads mass ceiling minimumBudget last_le budget_upper bound_complete)

theorem price_le {xs : List ℕ} (p k d : ℕ) (bounded : ∀ v∈xs,v ≤ d) :
    labels xs p k ≤ worst xs.length d p k := by
  unfold labels worst
  split
  next h =>
    exact Nat.mul_le_mul_right _ (bounded _ (List.getElem_mem h))
  next _ => exact le_rfl

theorem eight_of_worst {xs : List ℕ} {d p B M : ℕ} (bound : ∀ v∈xs,v ≤ M)
    (cap : M ≤ d) (price : B ≤ budget xs) (ok : worstEight xs.length M p B=true) : eight xs d p false=true := by
  apply List.all_eq_true.mpr
  intro k hk
  have h:=of_decide_eq_true (List.all_eq_true.mp ok k hk)
  apply decide_eq_true
  have T : tags false (budget xs/d+1) k ≤ k+2 := by simp [tags]
  have left:=Nat.mul_le_mul T (price_le p k M bound)
  have right:=Nat.mul_le_mul_left (2^k) (Nat.sub_le_sub_right (Nat.add_le_add price cap) 1)
  omega

theorem fold_max_le (xs : List ℕ) (d : ℕ) (h : ∀ v∈xs,v ≤ d) : xs.foldr max 0 ≤ d := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons v xs ih => exact max_le (h _ (List.mem_cons_self ..)) (ih (fun w hw => h _ (List.mem_cons_of_mem _ hw)))

set_option maxHeartbeats 1200000 in
theorem walk_sound (d A : ℕ) (todo : List ℕ) (acc : List ℕ) (U money c2 c3 : ℕ)
    (digitCap : U ≤ d) (order : todo.Pairwise (· ≥ ·)) (low : ∀ v∈todo,2 ≤ v) (high : ∀ v∈todo,v ≤ U)
    (room : budget todo ≤ money) (twos : c2+todo.count 2 ≤ 4) (threes : c3+todo.count 3 ≤ 5)
    (bounded : ∀ v∈todo.reverse++acc,v ≤ d)
    (all : walk d A acc U money c2 c3 todo.length=true) : leaf (todo.reverse++acc) d=true := by
  induction todo generalizing acc U money c2 c3 with
  | nil => simpa [walk] using all
  | cons v xs ih =>
    have vv : 2 ≤ v:=low v (List.mem_cons_self ..)
    have vu : v ≤ U:=high v (List.mem_cons_self ..)
    have lx : ∀ y∈xs,2 ≤ y:=fun y hy => low y (List.mem_cons_of_mem _ hy)
    have before := List.pairwise_cons.mp order
    have lim := minima (v::xs) low
    have rest:=minima xs lx
    simp only [List.length_cons] at lim
    have bc : v-1+budget xs  ≤  money:=room
    have m : ¬(money < xs.length+1 ∨ money < 2*(xs.length+1)-(4-c2) ∨
      money < 3*(xs.length+1)-2*(4-c2)-(5-c3)) := by omega
    have fullB : budget ((v::xs).reverse++acc)=budget (v::xs)+budget acc := by simp [budget] <;> omega
    by_cases miss : budget acc+(xs.length+1)*(U-1) < d
    · have upper:=budget_upper (v::xs) U high
      simp only [List.length_cons] at upper
      have tooSmall : budget ((v::xs).reverse++acc) < d := by omega
      simp only [leaf,Bool.or_eq_true,decide_eq_true_eq]
      tauto
    by_cases cut : primeCut d (max U (acc.foldr max 0)) (xs.length+1+acc.length)
        (budget acc+minimumBudget (xs.length+1) c2 c3)=true
    · obtain ⟨p,hp,h⟩ := List.any_eq_true.mp cut
      simp only [decide_eq_true_eq] at h
      have lb : minimumBudget (xs.length+1) c2 c3 ≤ budget (v::xs) := by
        unfold minimumBudget
        omega
      let full := (v::xs).reverse++acc
      change budget full=_ at fullB
      have fullN : full.length=xs.length+1+acc.length := by simp [full] <;> omega
      have H : ordinaryPrimes.any (fun p => decide
          (max (full.getLast?.getD 0) (full.length+3) ≤ p ∧
             (p ≤ d ∨ 2*p ≤ budget full+d ∧ eight full d p false=true)))=true := by
        apply List.any_eq_true.mpr
        refine ⟨p,hp,decide_eq_true ?_⟩
        have actual:=bound_complete (v::xs) acc U high
        have cap : full.getLast?.getD 0 ≤ max U (acc.foldr max 0):=last_le actual
        have size : max (full.getLast?.getD 0) (full.length+3) ≤ p := by omega
        refine ⟨size,?_⟩
        rcases h.2 with direct|⟨ordinary,price⟩
        · exact Or.inl direct
        · refine Or.inr ⟨by omega,?_⟩
          have mx : max U (acc.foldr max 0) ≤ d := max_le digitCap
            (fold_max_le _ _ (fun w hw => bounded w (List.mem_append_right _ hw)))
          apply eight_of_worst (xs:=full) actual mx (show budget acc+minimumBudget (xs.length+1) c2 c3 ≤ budget full from by omega)
          rw [fullN]
          exact price
      change leaf full d=true
      simp only [leaf,H,Bool.or_true,Bool.true_or]
    simp only [List.length_cons,walk,if_neg miss,if_neg cut,if_neg m,List.all_eq_true] at all
    have vr : v < min U (money-xs.length+1)+1 := by omega
    have take:=all v (List.mem_range.mpr vr)
    have tail2 : v=2 → xs.count 2=xs.length := fun e =>
      low_count xs lx (fun y hy => (before.1 y hy).trans e.le)
    have tail3 : v=3 → xs.count 2+xs.count 3=xs.length := fun e =>
      few_count xs lx (fun y hy => (before.1 y hy).trans e.le)
    have t2:=twos; have t3:=threes
    simp only [List.count_cons] at t2 t3
    have step : ¬(v < 2 ∨ (v=2 ∧ 4-c2 < xs.length+1) ∨ (v=3 ∧ 9-c2-c3 < xs.length+1) ∨
        v=3 ∧ 5 ≤ c3) := by
      by_cases v2 : v=2 <;> by_cases v3 : v=3 <;> simp_all <;> omega
    rw [if_neg step] at take
    have cap2 : c2+(if v=2 then 1 else 0)+xs.count 2 ≤ 4 := by by_cases g:v=2 <;> simp [g] at t2 ⊢ <;> omega
    have cap3 : c3+(if v=3 then 1 else 0)+xs.count 3 ≤ 5 := by by_cases g:v=3 <;> simp [g] at t3 ⊢ <;> omega
    have h:=ih (v::acc) v (money-(v-1)) _ _ (vu.trans digitCap) before.2 lx before.1 (by omega) cap2 cap3 (by simpa [List.reverse_cons,List.append_assoc] using bounded) take
    simpa [List.reverse_cons,List.append_assoc] using h

end WCPLongFinite

namespace WCPProjectiveBase
open Polynomial

noncomputable def dataAt {K : Type*} [Field K] (P : K[X]) (v : K) (order : ℕ) (k : Fin (order+1)) : K :=
  (P.comp (X+C v)).coeff k.val

theorem data_zero {K : Type*} [Field K] (P : K[X]) (v : K) (m : ℕ) :
    dataAt P v m 0=P.eval v := by
  change (P.comp (X+C v)).coeff 0=_
  rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]
  simp

theorem rank {K ι : Type*} [Field K] (v : ι → K) (m : ι → ℕ)
    (inj : Function.Injective (fun i => (v i,m i))) (p q : K[X]) (pq : p ≠ q)
    (J : Finset ι) (agree : ∀ i∈J,dataAt p (v i) (m i)=dataAt q (v i) (m i)) :
    J.card ≤ (p-q).natDegree := by
  classical
  let D:=p-q
  have nz : D ≠ 0 := sub_ne_zero.mpr pq
  have mult (i : J) : m i.val < D.roots.count (v i.val) := by
    have he:=agree i.val i.property
    rw [Polynomial.count_roots]
    apply (Polynomial.le_rootMultiplicity_iff nz).mpr
    apply Polynomial.X_sub_C_pow_dvd_iff.mpr
    apply Polynomial.X_pow_dvd_iff.mpr
    intro k hk
    have hh := congrFun he (⟨k,hk⟩ : Fin (m i.val+1))
    change ((p-q).comp _).coeff _=0
    rw [Polynomial.sub_comp,Polynomial.coeff_sub]
    exact sub_eq_zero.mpr hh
  let R:=D.roots.toFinset
  let S:=(Σ z : R,Fin (D.roots.count z.val))
  have mem (i : J) : v i.val∈R := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt (mult i)))
  let g (i : J) : S := ⟨⟨v i.val,mem i⟩,⟨m i.val,mult i⟩⟩
  have gi : Function.Injective g := by
    intro i j eq
    apply Subtype.ext
    exact inj (Prod.ext (congrArg (fun z : S => z.1.val) eq) (congrArg (fun z : S => z.2.val) eq))
  have card : Fintype.card S=D.roots.card := by
    change Fintype.card (Σ z : R, Fin (D.roots.count z.val))=_
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [R.sum_coe_sort (fun z => D.roots.count z)]
    exact D.roots.toFinset_sum_count_eq
  have lc := Fintype.card_le_of_injective g gi
  rw [card,Fintype.card_coe] at lc
  exact lc.trans (Polynomial.card_roots' D)

noncomputable def embedFin (S : Type*) [Fintype S] {b : ℕ} (h : b ≤ Fintype.card S) : Fin b ↪ S :=
  (Fin.castLEEmb h).trans (Fintype.equivFin S).symm.toEmbedding

noncomputable def packFin (S : Type*) [Fintype S] {b : ℕ} (h : Fintype.card S ≤ b) : S ↪ Fin b :=
  (Fintype.equivFin S).toEmbedding.trans (Fin.castLEEmb h)

end WCPProjectiveBase

open Polynomial WCPProjectiveBase in
theorem op1056_projective_jet_agreement_bound {K ι : Type*} [Field K] [DecidableEq K]
    (n : ℕ) (hn : 0 < n) (v : ι → K) (m : ι → ℕ)
    (inj : Function.Injective (fun i => (v i,m i)))
    (p q : K[X]) (pq : p ≠ q) (dp : p.natDegree < n) (dq : q.natDegree < n)
    (J : Finset ι) (agree : ∀ i∈J,dataAt p (v i) (m i)=dataAt q (v i) (m i)) :
    J.card+(if p.coeff (n-1)=q.coeff (n-1) then 1 else 0) < n := by
  have roots:=rank v m inj p q pq J agree
  have deg := (natDegree_sub_le p q).trans_lt (max_lt dp dq)
  split_ifs with top
  · have nz : p-q ≠ 0 := sub_ne_zero.mpr pq
    have z : (p-q).coeff (n-1)=0 := by simp [coeff_sub,top]
    have neq : (p-q).natDegree ≠ n-1 := by
      intro eq
      rw [←eq,coeff_natDegree,leadingCoeff_eq_zero] at z
      exact nz z
    omega
  · omega

namespace WCPProjectiveJet
open Polynomial Finset

noncomputable def poly {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) : K[X] :=
  ∑ i,C (x i)*∏ j∈(univ.erase i),(X-C (w j))

theorem monics {K : Type*} [Field K] {n : ℕ} (w : Fin n → K) (i : Fin n) :
    (∏ j∈(univ.erase i),(X-C (w j))).natDegree=n-1 := by
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

theorem degree {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) (hn : 0 < n) :
    (poly w x).natDegree < n := by
  refine lt_of_le_of_lt (show (poly w x).natDegree ≤ n-1 from ?_) (by omega)
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (monics w i).le

theorem top {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) :
    (poly w x).coeff (n-1)=∑ i,x i := by
  classical
  simp only [poly,finsetSum_coeff,coeff_C_mul]
  apply sum_congr rfl
  intro i _
  rw [←monics w i,(monic_prod_X_sub_C w _).coeff_natDegree,mul_one]

theorem data {K : Type*} [Field K] {n : ℕ} (w : Fin n ↪ K) (x y : Fin n → K) (i : Fin n) :
    (poly w x).eval (w i)=(poly w y).eval (w i) ↔ x i=y i := by
  classical
  let U:=∏ j∈(univ.erase i),(w i-w j)
  have good : U ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (w.injective.ne (ne_of_mem_erase hj).symm))
  have val (x : Fin n → K) : (poly w x).eval (w i)=x i*U := by
    simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    apply sum_eq_single i
    · intro k _ ne
      have zero : (∏ j∈(univ.erase k),(w i-w j))=0 :=
        prod_eq_zero (i:=i) (f:=fun j : Fin n => w i-w j) (mem_erase.mpr ⟨ne.symm,mem_univ i⟩) (sub_self (w i))
      simp [zero]
    · simp
  rw [val,val,mul_left_inj' good]

end WCPProjectiveJet

namespace WCPProjectiveJet
open Polynomial WCPProjectiveBase Finset
abbrev Word {n : ℕ} (a : Fin n → ℕ) := (i : Fin n) → Fin (a i)

theorem template_with_data {n s : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] (digit : ∀ i,Fin (a i) ↪ K)
    (w : Fin n ↪ K) (z : Fin s → K) (m bound : Fin s → ℕ)
    (inj : Function.Injective (Sum.elim (fun i => (w i,0)) (fun k => (z k,m k))))
    (room : ∀ k,Fintype.card K^(m k+1) ≤ bound k ∨ ∃ i,w i=z k ∧ a i*Fintype.card K^(m k) ≤ bound k) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < bound k) ∧
      (∀ (k : Fin s) (x y : Word a),g k x=g k y →
        dataAt (poly w (fun i => digit i (x i))) (z k) (m k)=
          dataAt (poly w (fun i => digit i (y i))) (z k) (m k)) ∧ ∀ x y,x ≠ y →
      (univ.filter (fun i => x i=y i)).card+(univ.filter (fun k => g k x=g k y)).card+
      (if (∑ i,digit i (x i))=(∑ i,digit i (y i)) then 1 else 0) < n := by
  classical
  let d (x : Word a) (i : Fin n) := digit i (x i)
  let P (x : Word a) := poly w (d x)
  have coord (x y : Word a) (i : Fin n) : (P x).eval (w i)=(P y).eval (w i) ↔ x i=y i :=
    (data w _ _ _).trans (digit i).injective.eq_iff
  have Pinj : Function.Injective P := by
    intro x y eq; funext i
    exact (coord x y i).mp (congrArg (fun f : K[X] => f.eval (w i)) eq)
  have pack (k : Fin s) : ∃ G : Word a → Fin (bound k),∀ x y,G x=G y →
      dataAt (P x) (z k) (m k)=dataAt (P y) (z k) (m k) := by
    rcases room k with all|⟨i,eq,cap⟩
    · let enc:=packFin (Fin (m k+1) → K) (by simpa using all)
      exact ⟨fun x => enc (dataAt (P x) (z k) (m k)),fun _ _ h => enc.injective h⟩
    · let enc:=packFin (Fin (a i) × (Fin (m k) → K)) (by simpa using cap)
      let h (x : Word a) : Fin (a i) × (Fin (m k) → K) := (x i, fun r => dataAt (P x) (z k) (m k) r.succ)
      refine ⟨fun x => enc (h x),?_⟩
      intro x y he
      have same:=enc.injective he
      funext r; refine Fin.cases ?_ (fun l => congrFun (congrArg Prod.snd same) l) r
      rw [data_zero,data_zero,←eq]
      exact (coord _ _ _).mpr (congrArg Prod.fst same)
  choose G separates using pack
  let g (k : Fin s) (x : Word a):=(G k x).val
  refine ⟨g,fun k x => (G k x).isLt,fun k x y h => separates k x y (Fin.ext h),?_⟩
  intro x y ne
  let A:=univ.filter (fun i => x i=y i)
  let T:=univ.filter (fun k => g k x=g k y)
  let v : Fin n ⊕ Fin s → K := Sum.elim w z
  let order : Fin n ⊕ Fin s → ℕ := Sum.elim (fun _ => 0) m
  have pair : (fun i => (v i,order i))=Sum.elim (fun i => (w i,0)) (fun k => (z k,m k)) := by
    funext i; cases i <;> rfl
  have agree (i : Fin n ⊕ Fin s) (hi : i∈A.disjSum T) :
      dataAt (P x) (v i) (order i)=dataAt (P y) (v i) (order i) := by
    cases i with
    | inl i =>
      have h:=(mem_filter.mp (inl_mem_disjSum.mp hi)).2
      have eq:=(coord _ _ _).mpr h
      funext r
      have rr : r=0 := Fin.ext (by change r.val=0; have lt : r.val < 1 := r.isLt; omega)
      rw [rr,data_zero,data_zero]
      exact eq
    | inr k => exact separates k x y (Fin.ext (mem_filter.mp (inr_mem_disjSum.mp hi)).2)
  have C:=op1056_projective_jet_agreement_bound n hn v order (by rw [pair]; exact inj) (P x) (P y)
    (fun eq => ne (Pinj eq)) (degree w _ hn) (degree w _ hn) (A.disjSum T) agree
  rw [card_disjSum] at C
  simpa only [A,T,P,top,d] using C

theorem template {n s : ℕ} (hn : 0 < n) (a : Fin n → ℕ)
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] (digit : ∀ i,Fin (a i) ↪ K)
    (w : Fin n ↪ K) (z : Fin s → K) (m bound : Fin s → ℕ)
    (inj : Function.Injective (Sum.elim (fun i => (w i,0)) (fun k => (z k,m k))))
    (room : ∀ k,Fintype.card K^(m k+1) ≤ bound k ∨ ∃ i,w i=z k ∧ a i*Fintype.card K^(m k) ≤ bound k) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < bound k) ∧ ∀ x y,x ≠ y →
      (univ.filter (fun i => x i=y i)).card+(univ.filter (fun k => g k x=g k y)).card+
      (if (∑ i,digit i (x i))=(∑ i,digit i (y i)) then 1 else 0) < n := by
  obtain ⟨g,cap,_,sep⟩:=template_with_data hn a digit w z m bound inj room
  exact ⟨g,cap,sep⟩

end WCPProjectiveJet

theorem op1056_arbitrary_checksum_agreement_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (code : let b := fun k : Fin j.val => a (k.castLE j.isLt.le)
      ∃ chk : ((i : Fin j.val) → Fin (b i)) → ℕ,(∀ x,chk x < a j) ∧
      ∃ g : Fin (t-j.val-1) → ((i : Fin j.val) → Fin (b i)) → ℕ,
      (∀ k x (i : Fin t), k.val=i.val-j.val-1 → j < i → g k x < a i) ∧ ∀ x y,x ≠ y →
      (Finset.univ.filter (fun i => x i=y i)).card+(Finset.univ.filter (fun k => g k x=g k y)).card+
      (if chk x=chk y then 1 else 0) < j.val) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let s := t-j.val-1
  let pre (k : Fin j.val) : Fin t := ⟨k.val,k.isLt.trans j.isLt⟩
  let b (k : Fin j.val) := a (pre k)
  let I := Finset.Iio j
  let P := (i : I) → Fin (a i.val)
  let W := (k : Fin j.val) → Fin (b k)
  let asWord (x : P) (k : Fin j.val) : Fin (b k) := x ⟨pre k,Finset.mem_Iio.mpr k.isLt⟩
  have inj : Function.Injective asWord := by
    intro x y h; funext i
    exact congrFun h ⟨i.val.val,(show i.val < j from Finset.mem_Iio.mp i.property)⟩
  obtain ⟨chk,hchk,g,hg,hsep⟩ := code
  let pos (i : Fin t) : Fin j.val ⊕ Option (Fin s) :=
    if h : i.val < j.val then .inl ⟨i.val,h⟩ else
    if eq : i=j then .inr none else .inr (some ⟨i.val-j.val-1,by
      dsimp only [s]; have ne : i.val ≠ j.val := fun e => eq (Fin.ext e)
      have := i.isLt; omega⟩)
  let slot : Fin j.val ⊕ Option (Fin s) → ℕ
    | .inl k => k.val
    | .inr none => j.val
    | .inr (some k) => j.val+1+k.val
  have back (i : Fin t) : slot (pos i)=i.val := by
    dsimp only [pos]; split_ifs with h eq
    · rfl
    · subst i; rfl
    · change j.val+1+(i.val-j.val-1)=i.val
      have ne : i.val ≠ j.val := fun e => eq (Fin.ext e); omega
  let raw (w : W) : Fin j.val ⊕ Option (Fin s) → ℕ
    | .inl k => (w k).val
    | .inr none => chk w
    | .inr (some k) => g k w
  have bound (w : W) (i : Fin t) : raw w (pos i) < a i := by
    dsimp only [pos]; split_ifs with h eq
    · exact (w ⟨i.val,h⟩).isLt
    · subst i; exact hchk w
    · have ji : j < i := lt_of_le_of_ne (show j ≤ i from Nat.le_of_not_gt h) (Ne.symm eq)
      let k : Fin s := ⟨i.val-j.val-1,by dsimp only [s]; have := i.isLt; have h : j.val < i.val := ji; omega⟩
      exact hg k w i rfl ji
  let F (x : P) (i : Fin t) : Fin (a i) := ⟨raw (asWord x) (pos i),bound _ i⟩
  have identity (x : P) (i : I) : F x i.val=x i := by
    have h : i.val.val < j.val := (show i.val < j from Finset.mem_Iio.mp i.property)
    apply Fin.ext; dsimp only [F,pos]; rw [dif_pos h]
  have cardI : I.card=j.val := by simp [I]
  rw [←cardI]
  apply op1056_systematic_blocked_fibre t a ha I j (by simp [I])
    (fun i h => mono (le_of_not_gt (by simpa [I] using h))) fail F identity
  intro x y ne
  let w := asWord x
  let v := asWord y
  let A := Finset.univ.filter (fun i => F x i=F y i)
  let B := Finset.univ.filter (fun i => raw w i=raw v i)
  have cardBound : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn pos
    · intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,congrArg Fin.val (Finset.mem_filter.mp hi).2⟩
    · intro i _ k _ h; exact Fin.ext ((back i).symm.trans ((congrArg slot h).trans (back k)))
  have sep := hsep w v (fun e => ne (inj e))
  have ct : B.card=(Finset.univ.filter (fun k => w k=v k)).card+
      (Finset.univ.filter (fun k => g k w=g k v)).card+(if chk w=chk v then 1 else 0) := by
    rw [← WCPUnitTemplate.marked_card j.val s (fun k => w k=v k) (fun k => g k w=g k v) (chk w=chk v)]
    apply congrArg Finset.card
    ext i
    rcases i with k | (_ | k) <;> simp [B,raw,WCPUnitTemplate.marked,Fin.val_inj]
  have tot := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => F x i=F y i)
  change A.card+hammingDist (F x) (F y)=Finset.univ.card at tot
  simp only [Finset.card_univ,Fintype.card_fin] at tot
  change _+_+(if chk w=chk v then 1 else 0) < j.val at sep
  omega

namespace WCPProjectiveJet

def rawCap {n : ℕ} (a : Fin n → ℕ) (Q k : ℕ) : ℕ :=
  if h : (n+k)%Q < n then a ⟨(n+k)%Q,h⟩*Q^((n+k)/Q) else Q^((n+k)/Q+1)

theorem prescribed_period {n s : ℕ} (hn : 0 < n) (a : Fin n → ℕ) {K : Type*}
    [Field K] [Fintype K] [DecidableEq K] (digit : ∀ i,Fin (a i) ↪ K) (len : n ≤ Fintype.card K)
    (e : K ≃ Fin (Fintype.card K)) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < rawCap a (Fintype.card K) k.val) ∧
      (∀ (k : Fin s) (x y : Word a), g k x=g k y →
        WCPProjectiveBase.dataAt (poly (fun i : Fin n => e.symm (i.castLE len)) (fun i => digit i (x i)))
          (e.symm ⟨(n+k.val)%Fintype.card K,Nat.mod_lt _ Fintype.card_pos⟩) ((n+k.val)/Fintype.card K)=
        WCPProjectiveBase.dataAt (poly (fun i : Fin n => e.symm (i.castLE len)) (fun i => digit i (y i)))
          (e.symm ⟨(n+k.val)%Fintype.card K,Nat.mod_lt _ Fintype.card_pos⟩) ((n+k.val)/Fintype.card K)) ∧
      ∀ x y,x ≠ y → (Finset.univ.filter (fun i => x i=y i)).card+
      (Finset.univ.filter (fun k => g k x=g k y)).card+
      (if (∑ i,digit i (x i))=(∑ i,digit i (y i)) then 1 else 0) < n := by
  classical
  let Q:=Fintype.card K
  have qp : 0 < Q := hn.trans_le len
  let w : Fin n ↪ K := (Fin.castLEEmb len).trans e.symm.toEmbedding
  let z (k : Fin s) := e.symm ⟨(n+k.val)%Q,Nat.mod_lt _ qp⟩
  let m (k : Fin s) := (n+k.val)/Q
  let slot : Fin n ⊕ Fin s → ℕ := Sum.elim Fin.val (fun k => n+k.val)
  let coord : Fin n ⊕ Fin s → K × ℕ := Sum.elim (fun i => (w i,0)) (fun k => (z k,m k))
  have slots : Function.Injective slot := by
    intro x y eq
    rcases x with i|k <;> rcases y with j|l
    · exact congrArg Sum.inl (Fin.ext eq)
    · have := i.isLt; change i.val=n+l.val at eq; omega
    · have := j.isLt; change n+k.val=j.val at eq; omega
    · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel eq))
  have reconstruction (x : Fin n ⊕ Fin s) : (e (coord x).1).val+Q*(coord x).2=slot x := by
    cases x with
    | inl i => simp [coord,w,slot]
    | inr k => simpa [coord,z,m,slot] using Nat.mod_add_div (n+k.val) Q
  have inj : Function.Injective coord := by
    intro x y eq; apply slots; rw [←reconstruction x,←reconstruction y,eq]
  apply template_with_data hn a digit w z m (fun k => rawCap a Q k.val) inj
  intro k
  by_cases hit : (n+k.val)%Q < n
  · let i : Fin n := ⟨(n+k.val)%Q,hit⟩
    refine Or.inr ⟨i,?_,?_⟩
    · apply e.injective; apply Fin.ext; simp [w,z,i]
    · simp [rawCap,hit,i,m,Q]
  · exact Or.inl (by simp [rawCap,hit,m,Q])

theorem period {n s : ℕ} (hn : 0 < n) (a : Fin n → ℕ) {K : Type*}
    [Field K] [Fintype K] [DecidableEq K] (digit : ∀ i,Fin (a i) ↪ K) (len : n ≤ Fintype.card K) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < rawCap a (Fintype.card K) k.val) ∧
      ∀ x y,x ≠ y → (Finset.univ.filter (fun i => x i=y i)).card+
      (Finset.univ.filter (fun k => g k x=g k y)).card+
      (if (∑ i,digit i (x i))=(∑ i,digit i (y i)) then 1 else 0) < n := by
  obtain ⟨g,cap,_,sep⟩:=prescribed_period (s:=s) hn a digit len (Fintype.equivFin K)
  exact ⟨g,cap,sep⟩

end WCPProjectiveJet

open WCPProjectiveJet in
theorem op1056_projective_subgroup_tail_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (K : Type*) [Field K] [Fintype K] (U : AddSubgroup K) [Fintype U]
    (len : j.val ≤ Fintype.card K) (info : ∀ i,i < j → a i ≤ Fintype.card U) (first : Fintype.card U ≤ a j)
    (fits : ∀ i,j < i → rawCap (fun k : Fin j.val => a (k.castLE j.isLt.le)) (Fintype.card K) (i.val-j.val-1) ≤ a i) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let b (i : Fin j.val):=a (i.castLE j.isLt.le)
  let digit (i : Fin j.val) : Fin (b i) ↪ U := WCPProjectiveBase.embedFin U (info _ i.isLt)
  let f (i : Fin j.val) : Fin (b i) ↪ K := (digit i).trans (Function.Embedding.subtype _)
  let total (x : Word b) : U := ∑ i,digit i (x i)
  let enc:=Fintype.equivFin U
  let chk (x : Word b):=(enc (total x)).val
  obtain ⟨g,within,separate⟩:=period (s:=t-j.val-1) (by omega : 0 < j.val) b f len
  apply op1056_arbitrary_checksum_agreement_obstruction t a j lo mono fail
  refine ⟨chk,fun x => (enc (total x)).isLt.trans_le first,g,?_,?_⟩
  · intro k x i e after
    exact (within k x).trans_le (by rw [e]; exact fits i after)
  · intro x y ne
    have eq : chk x=chk y ↔ (∑ i,f i (x i))=∑ i,f i (y i) := by
      have cast (w : Word b) : (∑ i,f i (w i))=(total w:K) := by simp [f,total]
      rw [cast,cast]; change (enc (total x)).val=(enc (total y)).val ↔ _
      rw [Fin.val_inj,Equiv.apply_eq_iff_eq,Subtype.coe_inj]
    simpa only [eq] using separate x y ne

namespace WCPProjectiveJet
open Finset Polynomial

/-- Put the information digits at the reciprocals of their checksum weights
and the first finite check at zero. The remaining field points can be ordered
arbitrarily. Evaluation at infinity continues to give the unweighted sum. -/
theorem reciprocal_numbering {K : Type*} [Field K] [Fintype K] {n : ℕ}
    (w : Fin n ↪ K) (nz : ∀ i, w i ≠ 0) (room : n < Fintype.card K) :
    ∃ e : K ≃ Fin (Fintype.card K),
      (∀ i : Fin n,e.symm (i.castLE room.le)=(w i)⁻¹) ∧
      e.symm ⟨n,room⟩=0 := by
  classical
  let d (i : Fin (Fintype.card K)) : K := if h:i.val < n then (w ⟨i.val,h⟩)⁻¹ else 0
  let S:=(univ : Finset (Fin (Fintype.card K))).filter (fun i => i.val ≤ n)
  have inj : Set.InjOn d S := by
    intro i hi j hj eq
    have il: i.val ≤ n := (mem_filter.mp hi).2
    have jl: j.val ≤ n := (mem_filter.mp hj).2
    by_cases u : i.val < n <;> by_cases v : j.val < n
    · simp only [d,dif_pos u,dif_pos v,inv_inj] at eq
      exact Fin.ext (congrArg (fun t : Fin n => t.val) (w.injective eq))
    · exact False.elim ((inv_ne_zero (nz ⟨i.val,u⟩)) (by simpa [d,u,v] using eq))
    · exact False.elim ((inv_ne_zero (nz ⟨j.val,v⟩)) (by simpa [d,u,v] using eq.symm))
    · exact Fin.ext (by omega)
  obtain ⟨g,extend⟩:=Finset.exists_equiv_extend_of_card_eq (t:=(univ : Finset K))
    (α:=Fin (Fintype.card K)) (by simp) (s:=S) (f:=d) (subset_univ _) inj
  let un : (↥(univ : Finset K)) ≃ K :=
    ⟨Subtype.val,(fun z => ⟨z,mem_univ _⟩),(fun _ => rfl),(fun _ => rfl)⟩
  refine ⟨(g.trans un).symm,?_,?_⟩
  · intro i
    have h:=extend (i.castLE room.le) (mem_filter.mpr ⟨mem_univ _,i.isLt.le⟩)
    change ((g (i.castLE room.le)).val : K)=(w i)⁻¹
    simpa only [d,Fin.val_castLE,dif_pos i.isLt,Fin.eta] using h
  · have h:=extend ⟨n,room⟩ (mem_filter.mpr ⟨mem_univ _,le_rfl⟩)
    simpa [un,d] using h

theorem eval_reciprocal_zero {K : Type*} [Field K] {n : ℕ} (w : Fin n → K)
    (nz : ∀ i, w i ≠ 0) (x : Fin n → K) :
    (poly (fun i => (w i)⁻¹) x).eval 0 =
      (-(∑ i,w i*x i)) * ∏ i, (-(w i)⁻¹) := by
  classical
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,zero_sub]
  rw [←sum_neg_distrib,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [←mul_prod_erase univ (fun j => -(w j)⁻¹) (mem_univ i),←mul_assoc]
  congr 1
  field_simp [nz i]

end WCPProjectiveJet

namespace WCPProjectiveJet
open Finset Polynomial WCPAsymmetricCarry

/-- The first finite check can be read as the prescribed weighted sum, even
after later checks have revisited the information coordinates. -/
theorem reciprocal_periodic_checks {n s p : ℕ} (pr : p.Prime) (hn : 0 < n) (np : n < p)
    (a : Fin n → ℕ) (fits : ∀ i,a i ≤ p) (w : Fin n ↪ ZMod p) (nz : ∀ i,w i ≠ 0) :
    ∃ f : Fin s → Word a → ℕ,
      (∀ k x,f k x < rawCap a p k.val) ∧
      (∀ (k : Fin s) (x y : Word a),k.val=0 → f k x=f k y →
        (∑ i,w i*(x i).val)=(∑ i,w i*(y i).val)) ∧
      ∀ x y,x ≠ y → (univ.filter (fun i => x i=y i)).card+
        (univ.filter (fun k => f k x=f k y)).card+
        (if total x%p=total y%p then 1 else 0) < n := by
  classical
  letI : Fact p.Prime:=⟨pr⟩
  let K:=ZMod p
  have card : Fintype.card K=p := ZMod.card p
  have room : n < Fintype.card K := by rw [card]; exact np
  let dig (i : Fin n) : Fin (a i) ↪ K :=
    ⟨fun u => (u.val : ZMod p),by
      intro u v eq
      have H:=congrArg ZMod.val eq
      exact Fin.ext (by simpa only [ZMod.val_natCast_of_lt (u.isLt.trans_le (fits i)),
        ZMod.val_natCast_of_lt (v.isLt.trans_le (fits i))] using H)⟩
  obtain ⟨e,info,zero⟩:=reciprocal_numbering w nz room
  obtain ⟨f,bound,values,separation⟩:=prescribed_period (s:=s) hn a dig room.le e
  refine ⟨f,fun k x => card ▸ bound k x,?_,?_⟩
  · intro k x y first same
    obtain eq:=congrFun (values k x y same) 0
    rw [WCPProjectiveBase.data_zero,WCPProjectiveBase.data_zero] at eq
    have pos : e.symm ⟨(n+k.val)%Fintype.card K,Nat.mod_lt _ Fintype.card_pos⟩=0 := by
      convert zero using 2
      exact Fin.ext (by simp [first,Nat.mod_eq_of_lt room])
    have ww : (fun i : Fin n => e.symm (i.castLE room.le))=fun i => (w i)⁻¹ := funext info
    rw [pos,ww,eval_reciprocal_zero w nz,eval_reciprocal_zero w nz] at eq
    have factor : (∏ i,-(w i)⁻¹) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun i _ => neg_ne_zero.mpr (inv_ne_zero (nz i)))
    exact neg_injective ((mul_left_inj' factor).mp eq)
  · intro x y ne
    have cast (x : Word a) : (∑ i,dig i (x i))=(total x:ZMod p) := by
      change (∑ i,((x i).val:ZMod p))=↑(∑ i,(x i).val)
      push_cast
      rfl
    have same : ((∑ i,dig i (x i))=∑ i,dig i (y i)) ↔ total x%p=total y%p := by
      rw [cast,cast,ZMod.natCast_eq_natCast_iff']
    have H:=separation x y ne
    rw [if_congr same rfl rfl] at H
    exact H

end WCPProjectiveJet

namespace WCPCappedTags
open Finset WCPAsymmetricCarry

def tagCount (free : Bool) (c k : ℕ) := if free=true ∧ k=0 then 1 else min c (k+2)

/-- Keep just the quotient modulo the largest possible number of agreeing
coordinates. When the sum itself is bounded there may be fewer possible tags. -/
theorem pack {n s : ℕ} (d p c : ℕ) (hd : 0 < d) (a : Fin n → ℕ) (ha : ∀ i,a i ≤ d)
    (cap : (∑ i,(a i-1)) < c*d) (free : Bool) (bound : Fin s → ℕ)
    (f : Fin s → Word a → ℕ) (within : ∀ k x,f k x < bound k)
    (wrap : free=true → ∀ (x y : Word a) (k : Fin s),k.val=0 → f k x=f k y →
      hammingDist x y ≤ 2 → total x%d=total y%d → total x=total y)
    (template : ∀ x y,x ≠ y → (univ.filter (fun i => x i=y i)).card+
      (univ.filter (fun k => f k x=f k y)).card+(if total x%p=total y%p then 1 else 0) < n) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < tagCount free c k.val*bound k) ∧
      ∀ x y,x ≠ y → (univ.filter (fun i => x i=y i)).card+
        (univ.filter (fun k => g k x=g k y)).card+(if total x%d=total y%d then 1 else 0) < n := by
  classical
  let tt (k : Fin s) (x : Word a):=(total x/d)%(k.val+2)
  let tag (k : Fin s) (x : Word a):=if free=true ∧ k.val=0 then 0 else tt k x
  let g (k : Fin s) (x : Word a):=f k x+bound k*tag k x
  have small (x : Word a) : total x/d < c := (Nat.div_lt_iff_lt_mul hd).mpr (by
    apply lt_of_le_of_lt _ cap
    exact sum_le_sum (fun i _ => show (x i).val ≤ a i-1 from by have := (x i).isLt; omega))
  have tagFit (k : Fin s) (x : Word a) : tag k x < tagCount free c k.val := by
    unfold tag tagCount
    split
    · decide
    · exact lt_min ((Nat.mod_le _ _).trans_lt (small x)) (Nat.mod_lt _ (by omega))
  have separated (k : Fin s) (x y : Word a) : g k x=g k y ↔
      f k x=f k y ∧ tag k x=tag k y := by
    constructor
    · intro h
      have lo:=congrArg (fun u : ℕ => u%(bound k)) h
      have same : f k x=f k y := by
        simpa only [g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (within k x),Nat.mod_eq_of_lt (within k y)] using lo
      change f k x+bound k*tag k x=f k y+bound k*tag k y at h
      rw [same] at h
      exact ⟨same,Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt (within k x)) (Nat.add_left_cancel h)⟩
    · rintro ⟨h,l⟩; simp only [g,h,l]
  refine ⟨g,?_,?_⟩
  · intro k x
    calc g k x < bound k+bound k*tag k x := Nat.add_lt_add_right (within k x) _
         _ = (tag k x+1)*bound k := by ring
         _ ≤ tagCount free c k.val*bound k := Nat.mul_le_mul_right _ (tagFit k x)
  · cases free with
    | false =>
      have h:=op1056_carry_compression_preserves_separation d p hd a ha f template
      intro x y ne
      have eq : (univ.filter (fun k => g k x=g k y))=
          univ.filter (fun k => f k x=f k y ∧ tt k x=tt k y) := by
        ext k; simp only [mem_filter,mem_univ,true_and,separated,tag,Bool.false_eq_true,false_and,if_false]
      rw [eq]
      exact h x y ne
    | true =>
      have h:=op1056_first_successor_without_carry_tag d p hd a ha f tt
        (fun _ _ _ _ eq => eq) (wrap rfl) template
      have eq (k : Fin s) (x y : Word a) : tag k x=tag k y ↔ k.val=0 ∨ tt k x=tt k y := by
        by_cases z:k.val=0 <;> simp [tag,z]
      simpa only [separated,eq] using h

theorem tag_turn (free : Bool) (c Q k : ℕ) (pos : 0 < c) (first : free=true → c ≤ Q+2) :
    tagCount free c (k+Q) ≤ (Q+2)*tagCount free c k := by
  by_cases atZero : free=true ∧ k=0
  · have upper:=first atZero.1
    simp only [tagCount,if_pos atZero,mul_one]
    split <;> omega
  · have one : 1 ≤ min c (k+2) := by omega
    have add : (k+Q+2) ≤ (Q+2)*(k+2) := by nlinarith
    have mult : c ≤ (Q+2)*c := by nlinarith
    simp only [tagCount,if_neg atZero]
    split
    · nlinarith
    · by_cases low : c ≤ k+2
      · rw [min_eq_left low]
        exact (min_le_left _ _).trans mult
      · rw [min_eq_right (by omega : k+2 ≤ c)]
        exact (min_le_right _ _).trans add

end WCPCappedTags

namespace WCPPeriodicBudget

private theorem exponential (k : ℕ) (hk : 8 ≤ k) : (2*k+2)*(k+2) ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ]
    nlinarith

/-- Capacity at any repeated locator. The lower bound on the unused
information digits is only needed when the first turn is still near its start. -/
theorem wrap (p k s D : ℕ) (k8 : 8 ≤ k) (s2 : 2 ≤ s) (sp : s ≤ p) (pD : p ≤ D+1)
    (mass : (p-k)*(s-1) ≤ D) : (k+2)*(s*p) ≤ 2^k*D := by
  have growth:=exponential k k8
  by_cases near : 2*k ≤ p
  · have pp : p ≤ 2*(p-k) := by omega
    have ss : s ≤ 2*(s-1) := by omega
    have small : s*p ≤ 4*D := calc
      _ ≤ 2*(s-1)*(2*(p-k)) := Nat.mul_le_mul ss pp
      _ = 4*((p-k)*(s-1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left 4 mass
    have coef : 4*(k+2) ≤ 2^k := (Nat.mul_le_mul_right (k+2) (by omega : 4 ≤ 2*k+2)).trans growth
    calc (k+2)*(s*p) ≤ (k+2)*(4*D) := Nat.mul_le_mul_left _ small
         _ = (4*(k+2))*D := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ coef
  · have dk : p-1 ≤ D := by omega
    have pp : p-1+1=p := by omega
    have small : s*p ≤ (2*k+2)*D := calc
      _ ≤ p*p := Nat.mul_le_mul_right _ sp
      _ ≤ (p+2)*(p-1) := by nlinarith [pp]
      _ ≤ _ := Nat.mul_le_mul (by omega) dk
    calc (k+2)*(s*p) ≤ (k+2)*((2*k+2)*D) := Nat.mul_le_mul_left _ small
         _ = ((2*k+2)*(k+2))*D := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ growth

theorem turn (p : ℕ) (hp : 6 ≤ p) : p*(p+1) ≤ 2^p := by
  induction p, hp using Nat.le_induction with
  | base => decide
  | succ p h ih => rw [pow_succ]; nlinarith

theorem all_turns {p D : ℕ} (hp : 6 ≤ p) (raw : ℕ → ℕ) (step : ∀ k,raw (k+p) ≤ p*raw k)
    (tag : ℕ → ℕ) (tagStep : ∀ k, tag (k+p) ≤ (p+1)*tag k)
    (initial : ∀ k,k < p → tag k*raw k ≤ 2^k*D) : ∀ k,tag k*raw k ≤ 2^k*D := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases early : k < p
    · exact initial _ early
    let u:=k-p
    have back : u+p=k := by dsimp [u]; omega
    have prev := ih u (by dsimp [u]; omega)
    rw [←back]
    calc tag (u+p)*raw (u+p) ≤ ((p+1)*tag u)*(p*raw u) := Nat.mul_le_mul (tagStep u) (step u)
         _ = (p*(p+1))*(tag u*raw u) := by ring
         _ ≤ 2^p*(2^u*D) := Nat.mul_le_mul (turn p hp) prev
         _ = 2^(u+p)*D := by rw [pow_add]; ring

end WCPPeriodicBudget

namespace WCPPeriodicBudget
open Finset

def labels {n : ℕ} (a : Fin n → ℕ) (Q k : ℕ) : ℕ :=
  if h : (n+k)%Q < n then a ⟨(n+k)%Q,h⟩*Q^((n+k)/Q) else Q^((n+k)/Q+1)

theorem factor_margin (Q : ℕ) (hq : 7 ≤ Q) : 2*(Q*(Q+2)) ≤ 2^Q := by
  induction Q,hq using Nat.le_induction with
  | base => decide
  | succ q h ih => rw [pow_succ]; nlinarith

theorem from_first_eight {n Q D : ℕ} (a : Fin n → ℕ) (mono : Monotone a)
    (lo : ∀ i,2 ≤ a i) (digits : ∀ i,a i ≤ Q) (sum : (∑ i,(a i-1)) ≤ D)
    (nQ : n ≤ Q) (Q7 : 7 ≤ Q) (room : Q ≤ D+1) (tag : ℕ → ℕ)
    (cap : ∀ k,tag k ≤ k+2) (turnTag : ∀ k,tag (k+Q) ≤ (Q+2)*tag k)
    (initial : ∀ k,k < 8 → tag k*labels a Q k ≤ 2^k*D+1) :
    ∀ k,tag k*labels a Q k ≤ 2^k*D+1 := by
  have qp : 0 < Q := by omega
  have turnLabels (k : ℕ) : labels a Q (k+Q)=Q*labels a Q k := by
    unfold labels
    rw [show n+(k+Q)=n+k+Q by omega,Nat.add_div_right _ qp,Nat.add_mod_right]
    split <;> simp only [pow_succ] <;> ring
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases early : k < 8
    · exact initial k early
    by_cases first : k < Q
    · by_cases plain : n+k < Q
      · have rr : (n+k)%Q=n+k := Nat.mod_eq_of_lt plain
        have base : labels a Q k=Q := by simp [labels,rr,Nat.div_eq_of_lt plain,show ¬n+k < n by omega]
        have growth (k : ℕ) (hk : 8 ≤ k) : 2*(k+2) ≤ 2^k := by
          induction k,hk using Nat.le_induction with
          | base => decide
          | succ k h ih => rw [pow_succ]; omega
        rw [base]
        calc tag k*Q ≤ (k+2)*(2*D) := Nat.mul_le_mul (cap k) (by omega)
             _ = (2*(k+2))*D := by ring
             _ ≤ 2^k*D := Nat.mul_le_mul_right _ (growth k (by omega))
             _ ≤ _ := by omega
      · let r:=n+k-Q
        have nr : r < n := by dsimp [r]; omega
        have rq : r < Q := nr.trans_le nQ
        have back : n+k=r+Q := by dsimp [r]; omega
        have rr : (n+k)%Q=r := by rw [back,Nat.add_mod_right,Nat.mod_eq_of_lt rq]
        have order : (n+k)/Q=1 := by rw [back,Nat.add_div_right _ qp,Nat.div_eq_of_lt rq]
        let i : Fin n:=⟨r,nr⟩
        have base : labels a Q k=a i*Q := by simp [labels,rr,nr,i,order]
        have count : (Ici i).card=Q-k := by rw [Fin.card_Ici]; change n-r=Q-k; omega
        have mass : (Q-k)*(a i-1) ≤ D := calc
          _ = ∑ _∈Ici i,(a i-1) := by simp [count]
          _ ≤ ∑ j∈Ici i,(a j-1) := sum_le_sum (fun j hj => Nat.sub_le_sub_right (mono (mem_Ici.mp hj)) _)
          _ ≤ ∑ j,(a j-1) := sum_le_sum_of_subset (subset_univ _)
          _ ≤ D := sum
        rw [base]
        exact (le_trans (Nat.mul_le_mul_right _ (cap k)) (wrap Q k (a i) D (by omega) (lo i) (digits i) room mass)).trans (by omega)
    · let u:=k-Q
      have old:=ih u (by dsimp [u]; omega)
      have back : u+Q=k := by dsimp [u]; omega
      have z : 1 ≤ 2^u*D := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by decide)) (by omega))
      rw [←back,turnLabels]
      have rate:=factor_margin Q Q7
      calc tag (u+Q)*(Q*labels a Q u) ≤ ((Q+2)*tag u)*(Q*labels a Q u) := Nat.mul_le_mul_right _ (turnTag u)
           _ = (Q*(Q+2))*(tag u*labels a Q u) := by ring
           _ ≤ (Q*(Q+2))*(2*(2^u*D)) := Nat.mul_le_mul_left _ (by omega)
           _ = (2*(Q*(Q+2)))*(2^u*D) := by ring
           _ ≤ 2^Q*(2^u*D) := Nat.mul_le_mul_right _ rate
           _ = 2^(u+Q)*D := by rw [pow_add]; ring
           _ ≤ _ := by omega

end WCPPeriodicBudget

namespace WCPLongField
open Finset WCPAsymmetricCarry WCPCappedTags WCPProjectiveJet WCPPeriodicBudget

/-- A finite field with a suitable set of weights and eight budget checks
gives codes through every recursively legal successor. -/
theorem field_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (hj : 2 ≤ j.val)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1)) (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (p c : ℕ) (pr : p.Prime) (p7 : 7 ≤ p) (nroom : j.val < p)
    (digit : ∀ i,i < j → a i ≤ p) (bound : (∑ i∈Iio j,(a i-1)) < c*a j)
    (pay : p ≤ (∑ i∈Iio j,(a i-1))+(a j-1)+1) (free : Bool)
    (cmax : free=true → c ≤ p+2)
    (w : Fin j.val ↪ ZMod p) (nz : ∀ i,w i ≠ 0)
    (sep : free=true → ∀ i k : Fin j.val,i≠k → ∀ u v : ℕ,
      0 < u → u < a (i.castLE j.isLt.le) → 0 < v → v < a (k.castLE j.isLt.le) →
      u+v=a j → w i*u+w k*v≠0)
    (initial : ∀ k : ℕ,k < 8 →
      tagCount free c k*labels (fun i : Fin j.val => a (i.castLE j.isLt.le)) p k ≤
        2^k*((∑ i∈Iio j,(a i-1))+(a j-1))+1) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let b (i : Fin j.val):=a (i.castLE j.isLt.le)
  let D:=(∑ i∈Iio j,(a i-1))+(a j-1)
  have loB (i : Fin j.val) : 2 ≤ b i := lo _
  have hiB (i : Fin j.val) : b i ≤ a j := mono (show i.castLE j.isLt.le ≤ j from i.isLt.le)
  have fitB (i : Fin j.val) : b i ≤ p := digit _ (show i.castLE j.isLt.le < j from i.isLt)
  have sumB : (∑ i,(b i-1))=∑ i∈Iio j,(a i-1) := by
    apply sum_bij (fun i _ => i.castLE j.isLt.le)
    · intro i _; exact mem_Iio.mpr (show i.castLE j.isLt.le < j from i.isLt)
    · intro i _ k _ h; exact Fin.ext (congrArg (fun i : Fin t => i.val) h)
    · intro k hk; exact ⟨⟨k.val,show k < j from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
    · intro _ _; rfl
  let s:=t-j.val-1
  obtain ⟨f,within,first,template⟩:=reciprocal_periodic_checks (s:=s) pr (by omega) nroom b fitB w nz
  have dj:=lo j
  obtain ⟨g,price,distance⟩:=pack (s:=s) (a j) p c (by omega) b hiB (by rwa [sumB]) free
      (fun k => rawCap b p k.val) f within
      (fun eq x y k zero e h ar => weighted_recover b (by omega) hiB w (sep eq) x y h ar (first k x y zero e)) template
  have cpos : 0 < c := by
    apply Nat.pos_of_ne_zero
    intro zero
    simpa [zero] using bound
  have full:=from_first_eight b (fun _ _ h => mono h) loB fitB
    (show (∑ i,(b i-1)) ≤ D from by dsimp [D]; rw [sumB]; omega)
    nroom.le p7 pay (tagCount free c)
    (fun k => by unfold tagCount; split <;> omega) (fun k => tag_turn free c p k cpos cmax) initial
  apply op1056_prefix_agreement_code_obstruction t a j lo mono fail
  refine ⟨g,?_,distance⟩
  intro k x i offset after
  have h:=price k x
  change g k x < tagCount free c k.val*labels b p k.val at h
  have H:=op1056_recursive_tail_growth t a j tail i after
  change 2^(i.val-j.val-1)*D+1 ≤ a i at H
  rw [←offset] at H
  exact h.trans_le ((full k.val).trans H)

end WCPLongField

namespace WCPLongField
open Finset WCPAsymmetricCarry WCPCappedTags WCPProjectiveJet WCPPeriodicBudget

theorem choose_weights {n p d : ℕ} (pr : p.Prime) (np : n < p) (a : Fin n → ℕ)
    (lo : ∀ i,2 ≤ a i) (hi : ∀ i,a i ≤ d) (free : Bool)
    (pick : free=true → d ≤ p ∧ ∀ i : Fin n,
      (Ioi i).card+(∑ k∈Ioi i,((a i-1)+(a k-1)+1-d))+1 < p) :
    ∃ w : Fin n ↪ ZMod p,(∀ i,w i ≠ 0) ∧ (free=true → ∀ i k : Fin n,i≠k → ∀ u v : ℕ,
      0 < u → u < a i → 0 < v → v < a k → u+v=d → w i*u+w k*v≠0) := by
  classical
  letI : Fact p.Prime:=⟨pr⟩
  by_cases yes : free=true
  · obtain ⟨dp,budget⟩:=pick yes
    obtain ⟨w,nz,reg⟩:=WCPWrapped.assign (fun i => a i-1) pr
      (fun i => by have :=lo i; have :=hi i; omega) dp budget
    refine ⟨w,nz,?_⟩
    intro _ i k ne u v ul uh vl vh uv
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact reg _ _ lt _ _ ul (by omega) vl (by omega) uv
    · rw [add_comm]
      exact reg _ _ gt _ _ vl (by omega) ul (by omega) (by omega)
  · let S:=(univ : Finset (ZMod p)).erase 0
    have size : n ≤ Fintype.card S := by simp [S,ZMod.card]; omega
    let m:=WCPProjectiveBase.embedFin S size
    exact ⟨m.trans (Function.Embedding.subtype _),fun i => (mem_erase.mp (m i).property).1,
      fun impossible => (yes impossible).elim⟩

theorem numeric_periodic_field (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (hj : 2 ≤ j.val)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1)) (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (p c : ℕ) (pr : p.Prime) (p7 : 7≤p) (nroom : j.val < p)
    (digit : ∀ i,i < j → a i ≤ p) (bound : (∑ i∈Iio j,(a i-1)) < c*a j)
    (pay : p ≤ (∑ i∈Iio j,(a i-1))+(a j-1)+1) (free : Bool)
    (cmax : free=true → c ≤ p+2)
    (pick : free=true → a j ≤ p ∧ (let b:=fun k : Fin j.val => a (k.castLE j.isLt.le)-1
      ∀ i : Fin j.val,(Ioi i).card+(∑ k∈Ioi i,(b i+b k+1-a j))+1 < p))
    (initial : ∀ k : ℕ,k < 8 →
      tagCount free c k*labels (fun i : Fin j.val => a (i.castLE j.isLt.le)) p k ≤
        2^k*((∑ i∈Iio j,(a i-1))+(a j-1))+1) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  let b (i : Fin j.val):=a (i.castLE j.isLt.le)
  obtain ⟨w,nz,pair⟩:=choose_weights pr nroom b (fun _ => lo _)
    (fun i => mono (show i.castLE j.isLt.le ≤ j from i.isLt.le)) free pick
  exact field_obstruction t a j hj lo mono fail tail p c pr p7 nroom digit bound pay free cmax w nz pair initial

theorem eight_flat {n : ℕ} (a : Fin n → ℕ) (p c D : ℕ) (free : Bool)
    (spare : n+8 ≤ p) (ordinary : free=false → 2*p ≤ D+1)
    (weighted : free=true → p ≤ D+1 ∧ c*p ≤ 2*D+1) :
    ∀ k : ℕ,k < 8 → tagCount free c k*labels a p k ≤ 2^k*D+1 := by
  intro k early
  have lt : n+k < p := by omega
  have flat : labels a p k=p := by
    simp [labels,Nat.mod_eq_of_lt lt,Nat.div_eq_of_lt lt,show ¬n+k < n by omega]
  rw [flat]
  cases free with
  | false =>
    have room:=ordinary rfl
    have mult:=Nat.mul_le_mul_right p (min_le_right c (k+2))
    simp only [tagCount,Bool.false_eq_true,false_and,if_false]
    interval_cases k <;> norm_num at * <;> omega
  | true =>
    obtain ⟨one,two⟩:=weighted rfl
    by_cases zero : k=0
    · simp [zero,tagCount,one]
    · have growing : 2 ≤ 2^k := (by decide : 2 ≤ 2^1).trans
        (Nat.pow_le_pow_right (by decide) (by omega))
      have pay:=Nat.mul_le_mul_right D growing
      have mult:=Nat.mul_le_mul_right p (min_le_left c (k+2))
      simp only [tagCount,zero,and_false,if_false]
      omega

end WCPLongField

namespace WCPLongField
open Finset WCPCappedTags WCPPeriodicBudget

theorem ordinary_with_spares (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (hj : 2 ≤ j.val)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1)) (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (p : ℕ) (pr : p.Prime) (size : j.val+8 ≤ p) (digits : ∀ i,i < j → a i ≤ p)
    (cost : 2*p ≤ (∑ i∈Iio j,(a i-1))+(a j-1)+1) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  let B:=∑ i∈Iio j,(a i-1)
  let d:=a j
  let c:=B/d+1
  have pos : 0 < d := (by decide : 0 < 2).trans_le (lo j)
  have bound : B < c*d := by simpa only [c,Nat.mul_comm] using Nat.lt_mul_div_succ B pos
  apply numeric_periodic_field t a j hj lo mono fail tail p c pr (by omega) (by omega) digits bound
    (by omega) false (by simp) (by simp)
  apply eight_flat _ _ _ _ false size (fun _ => cost)
  simp

theorem large_failed_all_successors (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (hj : 2 ≤ j.val)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1)) (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (large : max (j.val+8) 16 ≤ a j) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let b (k : Fin j.val):=a (k.castLE j.isLt.le)
  have S : (∑ k,(b k-1))=∑ i∈Iio j,(a i-1) := by
    apply sum_bij (fun k _ => k.castLE j.isLt.le)
    · intro k _; exact mem_Iio.mpr (show k.castLE j.isLt.le < j from k.isLt)
    · intro k _ i _ eq; exact Fin.ext (congrArg (fun i : Fin t => i.val) eq)
    · intro i hi; exact ⟨⟨i.val,show i < j from mem_Iio.mp hi⟩,mem_univ _,rfl⟩
    · intro _ _; rfl
  have low (i : Fin j.val) : 2 ≤ b i:=lo _
  have top (i : Fin j.val) : b i ≤ a j := mono (show i.castLE j.isLt.le ≤ j from i.isLt.le)
  have order : Monotone b := fun _ _ h => mono h
  obtain ⟨p,pr,dp,upper,how⟩:=op1056_doubled_interval_prime_tail_budget j.val (a j) (fun i => b i-1)
    (fun _ _ h => Nat.sub_le_sub_right (order h) 1) (fun i => by have :=low i; omega)
    (fun i => by have :=low i; have :=top i; omega) large (by rwa [S])
  have spare : j.val+8 ≤ p := ((le_max_left _ _).trans large).trans dp
  have dpos:=lo j
  have digits (i : Fin t) (hi : i < j) := (mono hi.le).trans dp
  rcases how with equal|ordinary|⟨weights,c,cl,cu,small,cost⟩
  · letI : Fact p.Prime:=⟨pr⟩
    apply op1056_prime_power_prefix_through_recursive_tail t a j lo mono hj fail tail (ZMod p)
    · rw [ZMod.card]; omega
    · intro i hi; rw [ZMod.card]; exact digits i hi
    · rw [ZMod.card,equal]
  · apply ordinary_with_spares t a j hj lo mono fail tail p pr spare digits
    rw [S] at ordinary
    omega
  · have first : p ≤ (∑ i∈Iio j,(a i-1))+(a j-1)+1 := by omega
    have later : c*p ≤ 2*((∑ i∈Iio j,(a i-1))+(a j-1))+1 := by rw [S] at cost; omega
    apply numeric_periodic_field t a j hj lo mono fail tail p c pr (by omega) (by omega) digits
      (by rwa [S] at small) first true (by omega) (fun _ => ⟨dp,weights⟩)
    exact eight_flat _ _ _ _ true spare (by simp) (fun _ => ⟨first,later⟩)

theorem finite_counterexample_shape (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (hj : 2 ≤ j.val)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1)) (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    j.val ≤ 30 ∧ a j < max 16 (j.val+8) ∧
      ∀ p : ℕ,p.Prime → max 16 (j.val+8) ≤ p → (∑ i∈Iic j,(a i-1))+1 < 2*p := by
  have pow:=wc (t-j.val) (by have := j.isLt; omega)
  have small : a j < max 16 (j.val+8) := by
    by_contra! big
    exact large_failed_all_successors t a j hj lo mono fail tail (by simpa [max_comm] using big) pow
  have tight (p : ℕ) (pr : p.Prime) (sp : max 16 (j.val+8) ≤ p) :
      (∑ i∈Iic j,(a i-1))+1 < 2*p := by
    by_contra! room
    have eq : Iic j=insert j (Iio j) := by
      ext i; simp only [mem_Iic,mem_insert,mem_Iio]; exact le_iff_eq_or_lt
    rw [eq,sum_insert (by simp)] at room
    exact ordinary_with_spares t a j hj lo mono fail tail p pr ((le_max_right _ _).trans sp)
      (fun i hi => ((mono hi.le).trans small.le).trans sp) (by omega) pow
  exact ⟨op1056_eight_spare_locators_bound_thirty t a j lo wc tight,small,tight⟩

end WCPLongField

namespace WCPLongFinite
open Finset
open WCPTwoLiftFinite (ceiling)
open WCPLiftCoverage (budget)

theorem ceiling_spec : ∀ n : Fin 31,(ceiling n.val).Prime ∧ max 16 (n.val+8) ≤ ceiling n.val := by
  decide +kernel

theorem of_proved_dimension (n d : ℕ) (xs : List ℕ)
    (h : dimension n=true) (sz : xs.length=n) (mono : xs.Pairwise (· ≤ ·))
    (low : ∀ x∈xs,2 ≤ x) (high : ∀ x∈xs,x ≤ d) (dlo : 2 ≤ d) (dhi : d < max 16 (n+8))
    (room : budget xs + d < 2*ceiling n)
    (twos : (if d=2 then 1 else 0)+xs.count 2 ≤ 4)
    (threes : (if d=3 then 1 else 0)+xs.count 3 ≤ 5) : leaf xs d=true := by
  simp only [dimension,List.all_eq_true] at h
  have hd:=h d (by rw [List.mem_range'_1]; omega)
  unfold sector at hd
  have len : xs.reverse.length=n := by simpa using sz
  have check : walk d d [] d (2*ceiling n-d-1) (if d=2 then 1 else 0)
      (if d=3 then 1 else 0) xs.reverse.length=true := by simpa only [len] using hd
  have sorted : xs.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr mono
  have eq : budget xs.reverse=budget xs := by simp [budget]
  have out:=walk_sound d d xs.reverse [] d _ _ _ le_rfl sorted
    (fun x hx => low x (List.mem_reverse.mp hx)) (fun x hx => high x (List.mem_reverse.mp hx))
    (by omega) (by simpa using twos) (by simpa using threes) (by simpa using high) check
  simpa using out


abbrev pre {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (i : Fin j.val) := a (i.castLE j.isLt.le)
abbrev fullHead {t : ℕ} (a : Fin t → ℕ) (j : Fin t) := a j :: List.ofFn (pre a j)

theorem budget_pre {t : ℕ} (a : Fin t → ℕ) (j : Fin t) :
    budget (List.ofFn (pre a j))=∑ i∈Iio j,(a i-1) := by
  rw [WCPLiftCoverage.shape_budget]
  apply sum_bij (fun i _ => i.castLE j.isLt.le)
  · intro i _; exact mem_Iio.mpr (show i.castLE j.isLt.le < j from i.isLt)
  · intro i _ k _ h; exact Fin.ext (congrArg (fun k : Fin t => k.val) h)
  · intro k hk; exact ⟨⟨k.val,show k < j from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
  · intro _ _; rfl

theorem prefix_count {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (p : ℕ → Bool) :
    (fullHead a j).countP p=((Iic j).filter (fun i => p (a i)=true)).card := by
  classical
  have head : (List.ofFn (pre a j)).countP p=((Iio j).filter (fun i => p (a i)=true)).card := by
    rw [WCPLiftCoverage.countp_ofFn]
    apply card_bij (fun i _ => i.castLE j.isLt.le)
    · intro i hi
      exact mem_filter.mpr ⟨mem_Iio.mpr (show i.castLE j.isLt.le < j from i.isLt),(mem_filter.mp hi).2⟩
    · intro i _ l _ h; exact Fin.ext (congrArg (fun k : Fin t => k.val) h)
    · intro k hk
      have h : k.val < j.val:=show k < j from mem_Iio.mp (mem_filter.mp hk).1
      exact ⟨⟨k.val,h⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2⟩,rfl⟩
  have eq : Iic j=insert j (Iio j) := by
    ext i; simp only [mem_Iic,mem_insert,mem_Iio]; exact le_iff_eq_or_lt
  rw [eq]
  cases h : p (a j) <;> simp only [fullHead,List.countP_cons,h,head,filter_insert,if_false,if_true,Bool.false_eq_true,ite_false,ite_true] <;> simp [h,add_comm,show j ∉ (Iio j).filter (fun i => p (a i)=true) by simp]

theorem count_head {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (p : ℕ → Bool)
    (later : ∀ i,j < i → p (a i)=false) :
    (fullHead a j).countP p=(univ.filter (fun i => p (a i)=true)).card := by
  rw [prefix_count]
  congr 1
  ext i
  simp only [mem_filter,mem_Iic,mem_univ,true_and,and_iff_right_iff_imp]
  intro h
  by_contra! after
  rw [later i after] at h
  contradiction

theorem later_large {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2 ≤ a i)
    (fail : a (j) ≤ ∑ i∈Iio (j),(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Iio k,(a i-1) ≤ a k) :
    ∀ i,j < i → max (a (j)) 3 < a i := by
  intro i hi
  let D:=(∑ k∈Iio j,(a k-1))+(a j-1)
  have growth:=op1056_recursive_tail_growth _ a j tail i hi
  change 2^(i.val-j.val-1)*D+1 ≤ a i at growth
  have hp : 1 ≤ 2^(i.val-j.val-1) := Nat.two_pow_pos _
  have mul:=Nat.mul_le_mul_right D hp
  rw [one_mul] at mul
  have low:=lo j
  change a j ≤ ∑ k∈Iio j,(a k-1) at fail
  have largeD : a j+1 ≤ D := by dsimp only [D]; omega
  omega

theorem binary_ternary {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2 ≤ a i)
    (large : ∀ i,j < i → max (a (j)) 3 < a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    ¬3*((2*(fullHead a j).count 2+(fullHead a j).count 3+5)/6) <
      (fullHead a j).count 2+(fullHead a j).count 3 := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  have cb : (fullHead a j).count 2=B.card := by
    simpa [List.count,B] using count_head a j (fun x => x==2) (fun i hi => by
      have h:=large i hi; simp only [beq_eq_false_iff_ne]; omega)
  have ct : (fullHead a j).count 3=T.card := by
    simpa [List.count,T] using count_head a j (fun x => x==3) (fun i hi => by
      have h:=large i hi; simp only [beq_eq_false_iff_ne]; omega)
  have eq : B∪T=L := by
    ext i; simp only [B,T,L,mem_union,mem_filter,mem_univ,true_and]; have := lo i; omega
  have dis : Disjoint B T := Finset.disjoint_left.mpr (fun i hb ht => by
    have a2 : a i=2 := (mem_filter.mp hb).2; have a3 : a i=3 := (mem_filter.mp ht).2; omega)
  have cnt : L.card=B.card+T.card := by rw [←eq,card_union_of_disjoint dis]
  rw [cb,ct]
  intro h
  let m:=(2*B.card+T.card+5)/6
  apply op1056_balanced_binary_ternary_packing _ m a lo (by dsimp [m]; omega)
    (by change 2*B.card+T.card ≤ 6*m; dsimp [m]; omega) _ wc
  change 3*m < L.card
  dsimp [m]; omega

theorem repeated {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (large : ∀ i,j < i → max (a (j)) 3 < a i)
    (q : ℕ) (mem : q∈fullHead a j) (yes : WCPLiftCoverage.kills (fullHead a j) q) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let d:=a (j)
  let xs:=fullHead a j
  have hq : 2 ≤ q ∧ q ≤ d := by
    rcases List.mem_cons.mp mem with eq|other
    · subst q; exact ⟨lo _,le_rfl⟩
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp other
      exact ⟨lo _,mono (show i.castLE j.isLt.le ≤ j from i.isLt.le)⟩
  have beyond (i) (hi : j < i) : q < a i := hq.2.trans_lt ((le_max_left _ _).trans_lt (large i hi))
  have below : (xs.filter (· < q)).length=(univ.filter (fun i => a i < q)).card := by
    simpa [xs,List.countP_eq_length_filter] using count_head a j (fun x => decide (x < q))
      (fun i hi => by simp [(beyond i hi).not_gt])
  have same : xs.count q=(univ.filter (fun i => a i=q)).card := by
    simpa [xs,List.count] using count_head a j (fun x => x==q)
      (fun i hi => by simp [(beyond i hi).ne'])
  let k:=xs.count q
  let L:=(xs.filter (· < q)).length
  let T:=q*(q+1)/2
  let m:=(k+T-1)/T
  change decide ((L=0 ∧ q < k ∧ (q ≠ 2 ∨ k ≠ 4)) ∨ (0 < m ∧ q*(m+L) < k ∧ k ≤ T*m))=true at yes
  rcases of_decide_eq_true yes with ⟨low,many,exc⟩|⟨mp,many,room⟩
  · apply op1056_repeated_minimum_obstruction t q a hq.1 _ (same ▸ many) (same ▸ exc)
    intro i
    by_contra! bad
    have mem : i∈univ.filter (fun j => a j < q) := mem_filter.mpr ⟨mem_univ _,bad⟩
    have pos:=card_pos.mpr ⟨i,mem⟩
    change (xs.filter (· < q)).length=0 at low
    omega
  · apply op1056_mixed_repetition_budget_obstruction t q m a hq.1 (fun i => (lo i).trans' (by decide)) mp
    · simpa only [←below,←same] using many
    · rw [←same,Nat.choose_two_right]
      simpa [T,Nat.mul_comm,Nat.add_one_sub_one] using room


theorem graph_leaf {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2 ≤ a i) (mo : Monotone a)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (n30 : j.val ≤ 30) (dhi : a j < max 16 (j.val+8))
    (tight : ∀ p : ℕ,p.Prime → max 16 (j.val+8) ≤ p → (∑ i∈Iic j,(a i-1))+1 < 2*p)
    (numeral : dimension j.val=true) : leaf (List.ofFn (pre a j)) (a j)=true := by
  classical
  have q:=ceiling_spec ⟨j.val,by omega⟩
  have budgetRoom:=tight (ceiling j.val) q.1 q.2
  have eq : Iic j=insert j (Iio j) := by
    ext i; simp only [mem_Iic,mem_insert,mem_Iio]; exact le_iff_eq_or_lt
  rw [eq,sum_insert (by simp)] at budgetRoom
  have count (v : ℕ) : (if a j=v then 1 else 0)+(List.ofFn (pre a j)).count v ≤
      (univ.filter (fun i => a i=v)).card := by
    have h:=prefix_count a j (fun x => x==v)
    have sub : (Iic j).filter (fun i => a i=v) ⊆ univ.filter (fun i => a i=v) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    have le:=card_le_card sub
    simpa [fullHead,List.count,List.countP_cons,add_comm] using h.le.trans (by simpa using le)
  apply of_proved_dimension j.val (a j) (List.ofFn (pre a j)) numeral List.length_ofFn
      (List.pairwise_ofFn.mpr (fun _ _ h => mo h.le))
      (fun v mem => by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem; exact lo _)
      (fun v mem => by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem; exact mo (show i.castLE j.isLt.le ≤ j from i.isLt.le))
      (lo _) dhi
  · rw [budget_pre]; have :=lo j; omega
  · apply (count 2).trans
    by_contra! h
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
  · exact (count 3).trans (op1056_ternary_multiplicity_at_most_five t a lo wc)

end WCPLongFinite

namespace WCPLongFinite
open Finset
open WCPTwoLiftFinite (ordinaryPrimes weightPrimes subfields mass)

theorem last_bound {t : ℕ} (a : Fin t → ℕ) (mo : Monotone a) (j i : Fin t) (hi : i < j) :
    a i ≤ (List.ofFn (pre a j)).getLast?.getD 0 := by
  have mem : a i∈List.ofFn (pre a j) := List.mem_ofFn.mpr ⟨⟨i.val,hi⟩,rfl⟩
  have ord : (List.ofFn (pre a j)).Pairwise (· ≤ ·) := List.pairwise_ofFn.mpr (fun _ _ h => mo h.le)
  rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_mem mem)]
  exact ord.rel_getLast mem

theorem eight_ofFn {n : ℕ} (b : Fin n → ℕ) (d p : ℕ) (free : Bool)
    (ok : eight (List.ofFn b) d p free=true) (k : ℕ) (early : k < 8) :
    WCPCappedTags.tagCount free (WCPLiftCoverage.budget (List.ofFn b)/d+1) k *
      WCPPeriodicBudget.labels b p k ≤ 2^k*(WCPLiftCoverage.budget (List.ofFn b)+d-1)+1 := by
  have h:=of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr early))
  simpa [tags,WCPCappedTags.tagCount,labels,WCPPeriodicBudget.labels] using h

theorem carry_count {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2≤a i) (mono : Monotone a) :
    (∑ i∈Iio j,(a i-1))/a j ≤ j.val := by
  have upper : (∑ i∈Iio j,(a i-1)) ≤ j.val*a j := calc
    _ ≤ ∑ _i∈Iio j,a j := sum_le_sum (fun i hi => (Nat.sub_le _ _).trans (mono (mem_Iio.mp hi).le))
    _ = _ := by simp
  have pos : 0 < a j := (by decide : 0 < 2).trans_le (lo j)
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_mul]
  omega

theorem field_cases {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (jn : 2≤j.val)
    (lo : ∀ i,2≤a i) (mono : Monotone a) (fail : a j ≤ ∑ i∈Iio j,(a i-1))
    (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (test : let xs:=List.ofFn (pre a j); let d:=a j; let B:=WCPLiftCoverage.budget xs
      let A:=xs.getLast?.getD 0; let q:=B+d
      (∃ p∈ordinaryPrimes,max A (j.val+3) ≤ p ∧ (p ≤ d ∨ 2*p ≤ q ∧ eight xs d p false=true)) ∨
      (∃ p∈weightPrimes,d < p ∧ j.val+3 ≤ p ∧ mass d xs < p ∧ p ≤ q ∧
        (B/d+1)*p ≤ 2*q-1 ∧ eight xs d p true=true) ∨
      (∃ s∈subfields,A ≤ s.2.1 ∧ s.2.1 ≤ d ∧ j.val+2 ≤ s.2.2 ∧
        (j.val+3 ≤ s.2.2 ∨ 3 ≤ d) ∧ s.2.2 ≤ q)) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  intro wc
  let b:=pre a j
  let xs:=List.ofFn b
  let B:=WCPLiftCoverage.budget xs
  let d:=a j
  let c:=B/d+1
  have Bs : B=∑ i∈Iio j,(a i-1) := budget_pre a j
  have dd : 2≤d:=lo j
  have power:=wc (t-j.val) (by have :=j.isLt; omega)
  have cap : B < c*d := by simpa only [c,Nat.mul_comm] using Nat.lt_mul_div_succ B (show 0 < d by omega)
  have tagMax : c ≤ j.val+1 := by have z:=carry_count a j lo mono; dsimp [c,d]; rw [Bs]; omega
  have flat (p : ℕ) (free : Bool) (h : eight xs d p free=true) (k : ℕ) (hk : k < 8) :
      WCPCappedTags.tagCount free c k*WCPPeriodicBudget.labels b p k ≤ 2^k*(B+(d-1))+1 := by
    have eq : B+d-1=B+(d-1) := by omega
    simpa only [b,xs,B,c,←eq] using eight_ofFn b d p free h k hk
  have seven (p : ℕ) (hp : p∈ordinaryPrimes) : 7≤p := by
    simp only [ordinaryPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  have wseven (p : ℕ) (hp : p∈weightPrimes) : 7≤p := by
    simp only [weightPrimes,List.mem_cons,List.not_mem_nil,or_false] at hp
    omega
  rcases test with ⟨p,hp,sz,small|⟨room,eightOK⟩⟩|⟨p,hp,above,sz,mg,room,twice,eightOK⟩|⟨s,hm,info,first,len,edge,room⟩
  · letI : Fact p.Prime:=⟨WCPTwoLiftFinite.ordinary_prime _ hp⟩
    apply op1056_prime_power_prefix_through_recursive_tail t a j lo mono jn fail tail (ZMod p) _ _ _ power
    · rw [ZMod.card]; have h: j.val+3≤p := (le_max_right _ _).trans sz; omega
    · intro i hi; rw [ZMod.card]; exact (last_bound a mono j i hi).trans ((le_max_left _ _).trans sz)
    · rwa [ZMod.card]
  · have length : j.val+3 ≤ p := (le_max_right _ _).trans sz
    apply WCPLongField.numeric_periodic_field t a j jn lo mono fail tail p c
      (WCPTwoLiftFinite.ordinary_prime _ hp) (seven _ hp) (by omega)
      (fun i hi => (last_bound a mono j i hi).trans ((le_max_left _ _).trans sz)) (Bs ▸ cap)
      _ false (by simp) (by simp) _ power
    · change 2*p≤B+d at room
      change p≤_+(d-1)+1
      omega
    · exact Bs ▸ flat p false eightOK
  · have weights (i : Fin j.val) : (Ioi i).card+(∑ k∈Ioi i,((b i-1)+(b k-1)+1-d))+1 < p := by
      have h:=WCPTwoLiftFinite.mass_bound d b i
      have E (k : Fin j.val) : (b i-1)+(b k-1)+1-d=b i+b k-1-d := by
        have h₁ : 2≤b i :=lo _; have h₂ : 2≤b k:=lo _; omega
      simp_rw [E]
      change mass d (List.ofFn b) < p at mg
      calc _ = (Ioi i).card+1+(∑ k∈Ioi i,(b i+b k-1-d)) := by ac_rfl
           _ < _ := h.trans_lt mg
    apply WCPLongField.numeric_periodic_field t a j jn lo mono fail tail p c
      (WCPTwoLiftFinite.weight_prime _ hp) (wseven _ hp) (by omega)
      (fun i hi => (mono hi.le).trans above.le) (Bs ▸ cap) _ true (by omega)
      (fun _ => ⟨above.le,weights⟩) _ power
    · change p≤B+d at room
      change p≤_+(d-1)+1
      omega
    · exact Bs ▸ flat p true eightOK
  · obtain ⟨e,v,pr,ve,ep,U,Q⟩:=WCPTwoLiftFinite.realize_sub s hm
    apply op1056_prime_power_subgroup_recursive_obstruction _ a j jn lo mono fail tail
      s.1 e v pr ve ep _ _ _ _ _ power
    · rwa [Q]
    · rwa [Q]
    · rw [Q,←Bs]; exact room
    · intro i hi; rw [U]; exact (last_bound a mono j i hi).trans info
    · rwa [U]

end WCPLongFinite

namespace WCPFiniteRows.Small
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def c233 : Certificate := ⟨#[2,3,3],1,#[#[0,0,1],#[0,1,2],#[0,2,0],#[1,0,0],#[1,2,1]],#[#[0,0,2],#[0,1,1],#[0,2,0],#[1,0,0],#[1,1,2],#[1,2,1]]⟩
theorem c233_valid : valid c233 := by
  decide +kernel

def c333 : Certificate := ⟨#[3,3,3],1,#[#[0,0,0],#[0,1,2],#[1,2,1],#[2,0,2],#[2,1,0]],#[#[0,0,1],#[0,1,0],#[0,2,2],#[1,0,0],#[1,1,2],#[1,2,1]]⟩
theorem c333_valid : valid c333 := by
  decide +kernel

def c2222 : Certificate := ⟨#[2,2,2,2],1,#[#[0,0,0,1],#[0,0,1,0],#[1,1,0,0],#[1,1,1,1]],#[#[0,0,0,1],#[0,0,1,0],#[0,1,0,0],#[0,1,1,1],#[1,0,0,0]]⟩
theorem c2222_valid : valid c2222 := by
  decide +kernel

end WCPFiniteRows.Small

namespace WCPLongFinite
open WCPFiniteRows Finset

def records : List Certificate := Small.c233 :: Small.c333 :: Small.c2222 :: Box.records

theorem all_valid (c : Certificate) (h : c∈records) : valid c := by
  rcases List.mem_cons.mp h with rfl|h
  · exact Small.c233_valid
  rcases List.mem_cons.mp h with rfl|h
  · exact Small.c333_valid
  rcases List.mem_cons.mp h with rfl|h
  · exact Small.c2222_valid
  exact Box.all_valid c h

def row_join (n d : ℕ) := (rows n d).all fun xs => records.any fun c =>
  c.sizes.toList == xs++[d] && decide (c.pack.size ≤ WCPLiftCoverage.budget xs+d)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem row_join_ok : ∀ n : Fin 31,∀ d : Fin 39,row_join n.val d.val=true := by decide +kernel

theorem long_rows {t : ℕ} (a : Fin t → ℕ) (j : Fin t) (lo : ∀ i,2≤a i)
    (n30 : j.val ≤ 30) (dhi : a j < max 16 (j.val+8))
    (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (mem : List.ofFn (pre a j)∈rows j.val (a j)) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  have dh : a j < 39 := by omega
  have table:=row_join_ok ⟨j.val,by omega⟩ ⟨a j,dh⟩
  change row_join j.val (a j)=true at table
  obtain ⟨c,chosen,ok⟩:=List.any_eq_true.mp (List.all_eq_true.mp table _ mem)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨shape,room⟩:=ok
  let b (i : Fin (j.val+1)):=a (i.castLE j.isLt)
  have seq : c.sizes.toList=List.ofFn b := by
    rw [List.ofFn_succ' b]
    rw [List.concat_eq_append]
    exact shape
  have size : c.sizes.size=j.val+1 := by simpa using congrArg List.length seq
  have fit : c.sizes.size ≤ t := by have :=j.isLt; omega
  apply WCPFiniteRows.sound c (all_valid _ chosen) fit a
  · funext i
    let k : Fin (j.val+1):=⟨i.val,by have :=i.isLt; omega⟩
    have h:=congrArg (fun xs : List ℕ => xs[i.val]!) seq
    have v : c.sizes.toList[i.val]! = digits c i := by
      have idx : i.val < c.sizes.toList.length := by simpa only [Array.length_toList] using i.isLt
      rw [getElem!_pos c.sizes.toList i.val idx]
      rfl
    have w : (List.ofFn b)[i.val]! = b k := WCPLiftCoverage.get_shape _ k
    rw [v,w] at h
    exact h.symm
  · intro i hi
    have after : j < i := (show j.val < i.val by omega)
    have grow:=op1056_recursive_tail_growth t a j tail i after
    let D:=(∑ k∈Iio j,(a k-1))+(a j-1)
    change 2^(i.val-j.val-1)*D+1 ≤ a i at grow
    have hp:=Nat.mul_le_mul_right D (Nat.one_le_two_pow (n:=i.val-j.val-1))
    rw [one_mul] at hp
    rw [budget_pre] at room
    dsimp [D] at *
    have :=lo j
    omega

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim02 : dimension 2=true := by decide +kernel

theorem dim03 : dimension 3=true := by decide +kernel

theorem dim04 : dimension 4=true := by decide +kernel

theorem dim05 : dimension 5=true := by decide +kernel

theorem dim06 : dimension 6=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim07 : dimension 7=true := by decide +kernel

theorem dim08 : dimension 8=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim09 : dimension 9=true := by decide +kernel

theorem dim10 : dimension 10=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim11 : dimension 11=true := by decide +kernel

theorem dim12 : dimension 12=true := by decide +kernel

theorem dim13 : dimension 13=true := by decide +kernel

theorem dim14 : dimension 14=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim15 : dimension 15=true := by decide +kernel

theorem dim16 : dimension 16=true := by decide +kernel

theorem dim17 : dimension 17=true := by decide +kernel

theorem dim18 : dimension 18=true := by decide +kernel

theorem dim19 : dimension 19=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dim20 : dimension 20=true := by decide +kernel

theorem dim21 : dimension 21=true := by decide +kernel

theorem dim22 : dimension 22=true := by decide +kernel

theorem dim23 : dimension 23=true := by decide +kernel

theorem dim24 : dimension 24=true := by decide +kernel

theorem dim25 : dimension 25=true := by decide +kernel

theorem dim26 : dimension 26=true := by decide +kernel

theorem dim27 : dimension 27=true := by decide +kernel

theorem dim28 : dimension 28=true := by decide +kernel

theorem dim29 : dimension 29=true := by decide +kernel

theorem dim30 : dimension 30=true := by decide +kernel

end WCPLongFinite

namespace WCPLongFinite
open Finset

theorem all_dimensions (n : ℕ) (lo : 2≤n) (hi : n≤30) : dimension n=true := by
  interval_cases n
  · exact dim02
  · exact dim03
  · exact dim04
  · exact dim05
  · exact dim06
  · exact dim07
  · exact dim08
  · exact dim09
  · exact dim10
  · exact dim11
  · exact dim12
  · exact dim13
  · exact dim14
  · exact dim15
  · exact dim16
  · exact dim17
  · exact dim18
  · exact dim19
  · exact dim20
  · exact dim21
  · exact dim22
  · exact dim23
  · exact dim24
  · exact dim25
  · exact dim26
  · exact dim27
  · exact dim28
  · exact dim29
  · exact dim30

theorem last_failure (t : ℕ) (a : Fin t → ℕ) (j : Fin t) (size : 2≤j.val)
    (lo : ∀ i,2≤a i) (mono : Monotone a) (fail : a j ≤ ∑ i∈Iio j,(a i-1))
    (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  intro wc
  obtain ⟨n30,dhi,tight⟩:=WCPLongField.finite_counterexample_shape t a j size lo mono fail tail wc
  have yes:=graph_leaf a j lo mono wc n30 dhi tight (all_dimensions _ size n30)
  let xs:=List.ofFn (pre a j)
  let d:=a j
  let H:=fullHead a j
  have beyond:=later_large a j lo fail tail
  have count (v : ℕ) : H.count v ≤ (univ.filter (fun i => a i=v)).card := by
    have cnt:=prefix_count a j (fun x => x==v)
    have sub : (Iic j).filter (fun i => a i=v) ⊆ univ.filter (fun i => a i=v) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    simpa [H,List.count] using cnt.le.trans (by simpa using card_le_card sub)
  have bcap : H.count 2 ≤ 4 := by
    apply (count 2).trans
    by_contra! many
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
  have ccap : H.count 3 ≤ 5 := (count 3).trans (op1056_ternary_multiplicity_at_most_five _ a lo wc)
  have enough : ¬ WCPLiftCoverage.budget xs < d := by
    change ¬WCPLiftCoverage.budget (List.ofFn (pre a j)) < a j
    rw [budget_pre]; exact fail.not_gt
  simp only [leaf,List.length_ofFn,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,or_assoc] at yes
  rcases yes with low|two|three|pack|rep|ord|weight|subfield|row
  · exact enough low
  · exact bcap.not_gt two
  · exact ccap.not_gt three
  · exact binary_ternary a j lo beyond wc pack
  · obtain ⟨q,mem,kills⟩:=rep
    exact repeated a j lo mono beyond q mem kills wc
  · exact field_cases a j size lo mono fail tail (Or.inl ord) wc
  · exact field_cases a j size lo mono fail tail (Or.inr (Or.inl weight)) wc
  · exact field_cases a j size lo mono fail tail (Or.inr (Or.inr subfield)) wc
  · exact long_rows a j lo n30 dhi tail row wc

end WCPLongFinite

theorem complete_converse
    (t : ℕ) (ht : 5 ≤ t) (a : Fin t → ℕ) (h_ge : ∀ i,2 ≤ a i) (h_mono : Monotone a)
    (hwcp : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (j : Fin t) (hj : 2 ≤ j.val) : 1+∑ i∈Finset.Iio j,(a i-1) ≤ a j := by
  classical
  by_contra! fail
  let bad:=Finset.univ.filter (fun k : Fin t => 2≤k.val ∧ a k ≤ ∑ i∈Finset.Iio k,(a i-1))
  have mem : j∈bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj,by omega⟩
  have ne : bad.Nonempty:=⟨j,mem⟩
  let k:=bad.max' ne
  obtain ⟨kn,badK⟩:=(Finset.mem_filter.mp (Finset.max'_mem bad ne)).2
  have after (i : Fin t) (ki : k < i) : 1+∑ v∈Finset.Iio i,(a v-1) ≤ a i := by
    by_contra! no
    have inc : i∈bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,kn.trans ki.le,by omega⟩
    exact ki.not_ge (Finset.le_max' _ _ inc)
  exact WCPLongFinite.last_failure t a k kn h_ge h_mono badK after hwcp

end WCPRecursiveAlphabetProof

/-- Conjecture 5.6 (arXiv:2611.03956): WCP for Cartesian products of t ≥ 5 complete graphs implies the recursive alphabet-size inequalities. -/
theorem op_1056_wcp_cartesian_product_complete_graphs_recursive_bound
    (t : ℕ) (ht : 5 ≤ t) (a : Fin t → ℕ) (h_ge : ∀ i, 2 ≤ a i) (h_mono : Monotone a)
    (hwcp : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (j : Fin t) (hj : 2 ≤ (j : ℕ)) :
    1 + ∑ i ∈ Finset.Iio j, (a i - 1) ≤ a j := by
  exact WCPRecursiveAlphabetProof.complete_converse t ht a h_ge h_mono hwcp j hj
