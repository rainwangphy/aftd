import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op1056_normalized_subgroup_jet_template

Topic: combinatorics   Node: ccf09c12ab32

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2. Normalize interpolation at the failed coordinate to the additive checksum. Each agreement certifies a distinct root-multiplicity slot for the polynomial difference. At a repeated information locator its constant coefficient is encoded by the original digit.

Let j be a failed index at least two in a nondecreasing product of alphabets of size at least two. Assign each coordinate a different pair consisting of a finite-field locator and a nonnegative order, with order zero through j. The information alphabets embed in an additive subgroup U whose size fits alphabet j. For every later coordinate of order m, suppose its alphabet accommodates all Q^(m+1) jets or the original size of one information coordinate at its locator times Q^m. Then power t-j is not well-covered.
-/

namespace WCPNormalizedJet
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

end WCPNormalizedJet

open Polynomial WCPNormalizedJet in
theorem op1056_normalized_subgroup_jet_template (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (K : Type*) [Field K] [Fintype K] (U : AddSubgroup K) [Fintype U]
    (v : Fin t → K) (m : Fin t → ℕ) (inj : Function.Injective (fun i => (v i,m i)))
    (zer : ∀ i,i ≤ j → m i=0) (embed : ∀ i,i < j → a i ≤ Fintype.card U)
    (first : Fintype.card U ≤ a j)
    (cap : ∀ i,j < i → Fintype.card K^(m i+1) ≤ a i ∨
      ∃ l,j > l ∧ v l=v i ∧ a l*Fintype.card K^(m i) ≤ a i) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let I:=Finset.Iio j
  let P:=(i : I) → Fin (a i.val)
  have cardI : I.card=j.val := by simp [I]
  let e : Fin j.val ≃ I := (Fintype.equivFinOfCardEq (by simpa using cardI : Fintype.card I=j.val)).symm
  let V (r : Fin j.val) := v (e r).val
  have memI (i : I) : i.val < j := Finset.mem_Iio.mp i.property
  have unit_pair (r s : Fin j.val) (ne : r ≠ s) : IsUnit (V r-V s) := by
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro eq
    apply ne
    apply e.injective
    apply Subtype.ext
    apply inj
    exact Prod.ext eq ((zer _ (memI _).le).trans (zer _ (memI _).le).symm)
  have unit_first (r : Fin j.val) : IsUnit (v j-V r) := by
    apply isUnit_iff_ne_zero.mpr
    apply sub_ne_zero.mpr
    intro eq
    exact (memI (e r)).ne.symm (inj (Prod.ext eq ((zer j le_rfl).trans (zer _ (memI _).le).symm)))
  obtain ⟨poly,deg,check,atInfo⟩:=WCPUnitLocators.normalized V (v j) unit_pair unit_first
  let digit (i : I) := embedFin U (embed i.val (memI i))
  let val (x : P) (r : Fin j.val) : K := (digit (e r) (x (e r)) : U)
  let p (x : P) := poly (val x)
  have coord (x y : P) (i : I) : (p x).eval (v i.val)=(p y).eval (v i.val) ↔ x i=y i := by
    let r:=e.symm i
    have hr : e r=i := e.apply_symm_apply _
    obtain ⟨z,hz⟩:=atInfo r
    have eqv : V r=v i.val := by simp only [V,hr]
    have X:=hz (val x)
    have Y:=hz (val y)
    change (p x).eval (V r)=_ at X
    change (p y).eval (V r)=_ at Y
    rw [eqv] at X Y
    rw [X,Y,mul_left_inj' z.ne_zero]
    simp only [val,SetLike.coe_eq_coe,EmbeddingLike.apply_eq_iff_eq]
    rw [hr]
  have poly_inj : Function.Injective p := by
    intro x y eq; funext i
    exact (coord x y i).mp (congrArg (fun f : K[X] => f.eval (v i.val)) eq)
  have orderZero (x y : P) (i : Fin t) (mi : m i=0)
      (eq : (p x).eval (v i)=(p y).eval (v i)) : dataAt (p x) (v i) (m i)=dataAt (p y) (v i) (m i) := by
    funext k
    have ek : k=0 := Fin.ext (by have := k.isLt; omega)
    rw [ek,data_zero,data_zero,eq]
  let firstVal (x : P) : U := ∑ r,digit (e r) (x (e r))
  have firstEq (x y : P) (eq : firstVal x=firstVal y) : (p x).eval (v j)=(p y).eval (v j) := by
    rw [show (p x).eval (v j)=_ from check (val x),show (p y).eval (v j)=_ from check (val y)]
    simpa [firstVal,val] using congrArg (fun s : U => (s:K)) eq
  have pack (i : Fin t) (after : j < i) : ∃ g : P → Fin (a i),∀ x y,g x=g y →
      dataAt (p x) (v i) (m i)=dataAt (p y) (v i) (m i) := by
    rcases cap i after with all|⟨l,lt,eqv,room⟩
    · let enc:=packFin (Fin (m i+1) → K) (by simpa using all)
      exact ⟨fun x => enc (dataAt (p x) (v i) (m i)),fun _ _ eq => enc.injective eq⟩
    · let s : I:=⟨l,Finset.mem_Iio.mpr lt⟩
      let enc:=packFin (Fin (a l) × (Fin (m i) → K)) (by simpa using room)
      let g (x : P) : Fin (a l) × (Fin (m i) → K) := (x s,fun k => dataAt (p x) (v i) (m i) k.succ)
      refine ⟨fun x => enc (g x),?_⟩
      intro x y e'
      have e0:=enc.injective e'
      funext k; refine Fin.cases ?_ (fun r => congrFun (congrArg Prod.snd e0) r) k
      rw [data_zero,data_zero,←eqv]
      exact (coord x y s).mpr (congrArg Prod.fst e0)
  let F (x : P) (i : Fin t) : Fin (a i) :=
    if hi : i∈I then x ⟨i,hi⟩ else if eq : i=j then eq.symm ▸ (packFin U first (firstVal x))
    else (pack i (lt_of_le_of_ne (le_of_not_gt (fun h => hi (Finset.mem_Iio.mpr h))) (Ne.symm eq))).choose x
  have identity (x : P) (i : I) : F x i.val=x i := by simp [F,i.property]
  have agree (x y : P) (i : Fin t) (same : F x i=F y i) :
      dataAt (p x) (v i) (m i)=dataAt (p y) (v i) (m i) := by
    by_cases hi : i∈I
    · let l : I:=⟨i,hi⟩
      exact orderZero x y i (zer i (memI l).le) ((coord x y l).mpr (by simpa [F,hi] using same))
    by_cases eq : i=j
    · subst i
      apply orderZero x y j (zer _ le_rfl)
      apply firstEq
      apply (packFin U first).injective
      simpa [F,hi] using same
    · have lt : j < i := lt_of_le_of_ne (le_of_not_gt (fun h => hi (Finset.mem_Iio.mpr h))) (Ne.symm eq)
      exact (pack i lt).choose_spec x y (by simpa [F,hi,eq] using same)
  have sep (x y : P) (ne : x ≠ y) : t-I.card < hammingDist (F x) (F y) := by
    let J:=Finset.univ.filter (fun i => F x i=F y i)
    have cert := rank v m inj (p x) (p y) (fun eq => ne (poly_inj eq)) J
      (fun i hi => agree x y i (Finset.mem_filter.mp hi).2)
    have d := (Polynomial.natDegree_sub_le (p x) (p y)).trans (max_le (deg (val x)) (deg (val y)))
    have count := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => F x i=F y i)
    change J.card+hammingDist (F x) (F y)=_ at count
    simp only [Finset.card_univ,Fintype.card_fin] at count
    change (p x-p y).natDegree ≤ j.val-1 at d
    omega
  rw [←cardI]
  exact op1056_systematic_blocked_fibre t a lo I j (by simp [I])
    (fun i hi => mono (le_of_not_gt (fun lt => hi (Finset.mem_Iio.mpr lt)))) fail F identity sep
