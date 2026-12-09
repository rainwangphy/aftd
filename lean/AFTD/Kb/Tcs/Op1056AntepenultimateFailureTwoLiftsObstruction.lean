import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphHasWellCoveredPowers
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.Op1056CarryCompressionPreservesSeparation
import AFTD.Kb.Tcs.Op1056FiveFactorRecursiveBound
import AFTD.Kb.Tcs.Op1056FourthPrefixTwoLiftObstruction
import AFTD.Kb.Tcs.Op1056MixedRepetitionBudgetObstruction
import AFTD.Kb.Tcs.Op1056NormalizedSubgroupJetTemplate
import AFTD.Kb.Tcs.Op1056PackingLargerThanCover
import AFTD.Kb.Tcs.Op1056PenultimateCounterexampleSmallBox
import AFTD.Kb.Tcs.Op1056PenultimateFromFiniteCodeCertificates
import AFTD.Kb.Tcs.Op1056PrimePowerPrefixThroughRecursiveTail
import AFTD.Kb.Tcs.Op1056RecursiveTailGrowth
import AFTD.Kb.Tcs.Op1056RecursiveTailTagCapacity
import AFTD.Kb.Tcs.Op1056RepeatedMinimumObstruction
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.Op1056TernaryMultiplicityAtMostFive
import AFTD.Kb.Tcs.Op1056UnitLocatorPrefixObstruction
import AFTD.Kb.Tcs.Op1056UnitLocatorSystematicTemplate
import AFTD.Kb.Tcs.Op1056PrefixAgreementCodeObstruction
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.Op1056PolynomialBoundedAlphabetDensity
import AFTD.Kb.Tcs.Op1056BalancedBinaryTernaryPacking
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.Bit
import AFTD.Kb.GameTheoryEconomics.Deficit
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op1056_antepenultimate_failure_two_lifts_obstruction

Topic: combinatorics   Node: f8c5f0fcb470

Provenance: original. Related work: OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Move from one recursive lift to two. The ordinary locator modulus works whenever a prime covering the information alphabets and n+3 fits twice into the penultimate alphabet and three times into the final alphabet. In the remaining profiles, test an extra checksum that separates triples with equal or carried weighted sums. The support bound already transfers a one-lift obstruction across a sufficiently large final alphabet.

Let n≥2 and let a nondecreasing list of n+3 natural alphabet sizes at least two be given. At the third alphabet from the end, assume its size is at most the sum of the preceding sizes minus one per preceding alphabet. At each of the final two alphabets, assume its size strictly exceeds the sum of the deficits of all preceding alphabets. Then some positive graph power of the Cartesian product of these complete graphs is not well-covered.
-/

namespace WCPRecursiveAlphabetProof

namespace WCPTwoLiftAssembly
open Finset

abbrev headIndex (n : ℕ) : Fin (n+3) := (Fin.last n).castSucc.castSucc

/-- The only remaining finite theorem. The first eligible prime above the
threshold gives the enumeration bound used in experiment 56123. -/
def FiniteObstruction : Prop :=
  ∀ (n : ℕ),4 ≤ n → n ≤ 30 → ∀ (a : Fin (n+3) → ℕ), (∀ i,2 ≤ a i) → Monotone a →
    a (headIndex n) ≤ ∑ i∈Iio (headIndex n),(a i-1) →
    (∀ i,headIndex n < i → 1+∑ k∈Iio i,(a k-1) ≤ a i) →
    a (headIndex n) < max 16 (n+8) →
    (∀ p : ℕ,p.Prime → max 16 (n+8) ≤ p →
      (∑ i∈Iic (headIndex n),(a i-1))+1 < 2*p) →
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)

end WCPTwoLiftAssembly

namespace WCPMiddleBudget
open Finset

private theorem middle_scalar (d m x B S Y e : ℕ) (wide : 16 ≤ d) (dim : m+1 ≤ d)
    (low : 1 ≤ x) (high : x < d) (space : Y+x+e ≤ B) (total : B+7 ≤ 3*d)
    (mass : m*x ≤ Y)
    (charge : (2*S+m*x ≤ Y) ∨ (2*S+m*d ≤ Y+m*(2*x+1))) :
    2*(m+S+1) ≤ B+d := by
  rcases charge with small|large
  · have pos:=Nat.mul_le_mul_left m low
    rw [Nat.mul_one] at pos
    omega
  · by_cases short : m ≤ 2
    · interval_cases m <;> simp at * <;> omega
    have three : 3 ≤ m := by omega
    have nonzero : 1 ≤ 2*m := by omega
    have calcX : (m+1)*x+7 ≤ 3*d := by rw [Nat.add_mul,Nat.one_mul]; omega
    have xx := Nat.mul_le_mul_left (2*m-1) calcX
    have polynomial : (2*m-1)*(3*d)+(3*m+2)*(m+1) ≤
        (m+1)^2*d+7*(2*m-1) := by
      obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le three
      obtain ⟨v,rfl⟩:=Nat.exists_eq_add_of_le wide
      rw [show 2*(3+u)-1=5+2*u by omega]
      calc _ ≤ _+(7+23*u+13*u^2+v*(1+u)^2) := Nat.le_add_right _ _
           _ = _ := by ring
    have multiplied : ((2*m-1)*x+3*m+2)*(m+1) ≤ ((m+1)*d)*(m+1) := by
      nlinarith only [xx,polynomial]
    have lin := Nat.le_of_mul_le_mul_right multiplied (show 0 < m+1 by omega)
    have eq : 2*m*x=(2*m-1)*x+x := by
      rw [←Nat.add_one_mul, Nat.sub_add_cancel nonzero]
    nlinarith only [lin,large,space,eq]

theorem op1056_middle_density_wrap_budget {n d : ℕ} (b : Fin n → ℕ) (mono : Monotone b)
    (room : n+2 ≤ d) (wide : 16 ≤ d)
    (lo : ∀ i,1 ≤ b i) (hi : ∀ i,b i < d) (upper : (∑ i,b i)+7 ≤ 3*d) (i : Fin n) :
    2*((Ioi i).card+(∑ k∈Ioi i,(b i+b k+1-d))+1) ≤ (∑ k,b k)+d := by
  classical
  let P:=Ioi i
  let m:=P.card
  let x:=b i
  let T:=insert i P
  have out : i∉P:=by simp [P]
  have cnt : T.card=m+1 := by simp [T,m,out]
  have nbound : m+1 ≤ n := by simpa [cnt] using card_le_univ T
  have decomp (H : Finset (Fin n)) : (∑ j∈H,(b j-1))+H.card=∑ j∈H,b j := by
    calc _ = ∑ j∈H,((b j-1)+1) := by simp [sum_add_distrib]
         _ = _ := sum_congr rfl (fun j _ => Nat.sub_add_cancel (lo j))
  have sub := sum_le_sum_of_subset (f:=fun j => b j-1) (subset_univ T)
  have whole:=decomp univ
  have part : (∑ k∈T,(b k-1))+(m+1)=b i+∑ k∈P,b k := calc
    _ = ∑ k∈T,b k := by rw [←cnt]; exact decomp T
    _ = _ := sum_insert out
  simp only [card_univ,Fintype.card_fin] at whole
  have space : (∑ k∈P,b k)+x+(n-(m+1)) ≤ ∑ k,b k := calc
    _ = (∑ k∈T,(b k-1))+n := by dsimp only [x]; omega
    _ ≤ (∑ k,(b k-1))+n := Nat.add_le_add_right sub n
    _ = _ := whole
  have base : m*x ≤ ∑ k∈P,b k := calc
    _ = ∑ _k∈P,x := by simp [m]
    _ ≤ _ := sum_le_sum (fun k hk => mono (mem_Ioi.mp hk).le)
  apply middle_scalar d m x _ _ _ (n-(m+1)) wide (by omega) (lo i) (hi i) space upper base
  by_cases dx : 3*x+1 ≤ d
  · left
    have h:=sum_le_sum (s:=P) (fun k hk => (show 2*(x+b k+1-d)+x ≤ b k from by
      have xb : x ≤ b k := mono (mem_Ioi.mp hk).le; have := hi k; omega))
    change 2*(∑ k∈P,(x+b k+1-d))+m*x ≤ ∑ k∈P,b k
    calc _ = ∑ k∈P,(2*(x+b k+1-d)+x) := by
           simp [sum_add_distrib,←mul_sum,m]
         _ ≤ _ := h
  · right
    have h:=sum_le_sum (s:=P) (fun k hk => (show 2*(x+b k+1-d)+d ≤ b k+(2*x+1) from by
      have xb : x ≤ b k := mono (mem_Ioi.mp hk).le; have := hi k; omega))
    change 2*(∑ k∈P,(x+b k+1-d))+m*d ≤ (∑ k∈P,b k)+m*(2*x+1)
    calc _ = ∑ k∈P,(2*(x+b k+1-d)+d) := by
           simp [sum_add_distrib,←mul_sum,m]
         _ ≤ ∑ k∈P,(b k+(2*x+1)) := h
         _ = _ := by simp [sum_add_distrib,m] <;> ring

end WCPMiddleBudget

open Finset in
theorem op1056_doubled_interval_prime_tail_budget (n d : ℕ) (b : Fin n → ℕ) (mono : Monotone b)
    (lo : ∀ i,1 ≤ b i) (hi : ∀ i,b i < d)
    (wide : max (n+8) 16 ≤ d) (fail : d ≤ ∑ i,b i) :
    ∃ p : ℕ,p.Prime ∧ d ≤ p ∧ p+3 ≤ 2*d ∧
      (p=d ∨ 2*p ≤ (∑ i,b i)+d ∨
       (∀ i : Fin n,(Ioi i).card+(∑ k∈Ioi i,(b i+b k+1-d))+1 < p) ∧
         ∃ c : ℕ,2 ≤ c ∧ c ≤ 3 ∧ (∑ i,b i) < c*d ∧
           c*p ≤ 2*((∑ i,b i)+d-1)+1) := by
  classical
  have d16 : 16 ≤ d := (le_max_right _ _).trans wide
  have nd : n+8 ≤ d := (le_max_left _ _).trans wide
  obtain ⟨p,pr,lower,upper⟩:=Nat.exists_prime_lt_and_le_two_mul (d-1) (by omega)
  have ne : p ≠ 2*(d-1) := by
    intro h
    have dv : 2 ∣ p := ⟨d-1,h⟩
    rcases (Nat.dvd_prime pr).mp dv with e|e <;> omega
  have pp : p+3 ≤ 2*d := by omega
  refine ⟨p,pr,by omega,pp,?_⟩
  by_cases equal : p=d
  · exact Or.inl equal
  right
  by_cases ord : 2*p ≤ (∑ i,b i)+d
  · exact Or.inl ord
  right
  have tight : (∑ i,b i)+7 ≤ 3*d := by omega
  have weights (i : Fin n) : (Ioi i).card+(∑ k∈Ioi i,(b i+b k+1-d))+1 < p := by
    have h:=WCPMiddleBudget.op1056_middle_density_wrap_budget b mono (by omega) d16 lo hi tight i
    omega
  refine ⟨weights,?_⟩
  by_cases sparse : (∑ i,b i) < 2*d
  · exact ⟨2,by decide,by decide,sparse,by omega⟩
  · exact ⟨3,by decide,by decide,by omega,by omega⟩

namespace WCPAsymmetricCarry
theorem short (m u v : ℕ) (hm : 0 < m) (eq : u%m=v%m) (L : v < u+m) (U : u < v+m) : u=v := by
  obtain ⟨k,hk⟩ := Nat.modEq_iff_dvd.mp (show v ≡ u [MOD m] from eq.symm)
  have pos : (0:ℤ) < m := by exact_mod_cast hm
  have Lz : (v:ℤ) < u+m := by exact_mod_cast L
  have Uz : (u:ℤ) < v+m := by exact_mod_cast U
  have l : -1 < k := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have r : k < 1 := (mul_lt_mul_iff_right₀ pos).mp (by push_cast at *; linarith)
  have z : k=0 := by omega
  rw [z,mul_zero] at hk; omega

theorem near {j : ℕ} (d K : ℕ) (x y : Fin j → ℕ)
    (hd : 0 < d) (hK : 0 < K) (h : hammingDist x y ≤ K) (hx : ∀ i,x i < d) :
    (∑ i,x i) < (∑ i,y i) + d*K := by
  classical
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  have H : D.card ≤ K := h
  have out : ∑ i∈Dᶜ,x i = ∑ i∈Dᶜ,y i := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simpa [D] using hi
  have B : ∑ i∈D,x i ≤ D.card*(d-1) := by
    calc ∑ i∈D,x i ≤ ∑ _i∈D,(d-1) := Finset.sum_le_sum (fun i _ => by have := hx i; omega)
         _ = D.card*(d-1) := by simp
  have a := Finset.sum_add_sum_compl D x
  have b := Finset.sum_add_sum_compl D y
  have w := Nat.mul_le_mul_right (d-1) H
  have z : K*(d-1) < d*K := by
    rw [Nat.mul_comm d K]; exact Nat.mul_lt_mul_of_pos_left (by omega) hK
  omega
end WCPAsymmetricCarry

namespace WCPAsymmetricCarry

abbrev Word {n : ℕ} (a : Fin n → ℕ) := (i : Fin n) → Fin (a i)
def total {n : ℕ} {a : Fin n → ℕ} (x : Word a) := ∑ i,(x i).val

theorem recover {n : ℕ} (d K : ℕ) (hd : 0 < d) (hK : 0 < K)
    (a : Fin n → ℕ) (ha : ∀ i,a i ≤ d) (x y : Word a) (dist : hammingDist x y ≤ K)
    (first : total x%d=total y%d) (tag : (total x/d)%K=(total y/d)%K) : total x=total y := by
  have dist' : hammingDist (fun i => (x i).val) (fun i => (y i).val) ≤ K := by
    classical
    have eq : (Finset.univ.filter (fun i => (x i).val ≠ (y i).val))=
        Finset.univ.filter (fun i => x i ≠ y i) := by
      ext i; simp [ne_eq,Fin.ext_iff]
    unfold hammingDist
    rw [eq]
    exact dist
  have upper : total x < total y+d*K := near d K _ _ hd hK dist' (fun i => (x i).isLt.trans_le (ha i))
  have lower : total y < total x+d*K := near d K _ _ hd hK (by rw [hammingDist_comm (fun i => (y i).val) (fun i => (x i).val)]; exact dist') (fun i => (y i).isLt.trans_le (ha i))
  have X:=Nat.mod_add_div (total x) d
  have Y:=Nat.mod_add_div (total y) d
  have U : total x/d < total y/d+K := by
    by_contra! h
    have H:=Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at H; omega
  have L : total y/d < total x/d+K := by
    by_contra! h
    have H:=Nat.mul_le_mul_left d h
    rw [Nat.mul_add] at H; omega
  have eq:=short K _ _ hK tag L U
  rw [eq] at X; omega

end WCPAsymmetricCarry

open WCPAsymmetricCarry in
theorem op1056_first_successor_without_carry_tag {n s : ℕ} (d m : ℕ) (hd : 0 < d)
    (a : Fin n → ℕ) (ha : ∀ i,a i ≤ d) (f : Fin s → Word a → ℕ) (tag : Fin s → Word a → ℕ)
    (later : ∀ k : Fin s,0 < k.val → ∀ x y,tag k x=tag k y →
       (total x/d)%(k.val+2)=(total y/d)%(k.val+2))
    (wrap : ∀ (x y : Word a) (k : Fin s),k.val=0 → f k x=f k y →
       hammingDist x y ≤ 2 → total x%d=total y%d → total x=total y)
    (template : ∀ x y,x ≠ y → (Finset.univ.filter (fun i => x i=y i)).card+
      (Finset.univ.filter (fun k => f k x=f k y)).card+
      (if total x%m=total y%m then 1 else 0) < n) :
    ∀ x y,x ≠ y → (Finset.univ.filter (fun i => x i=y i)).card+
      (Finset.univ.filter (fun k => f k x=f k y ∧ (k.val=0 ∨ tag k x=tag k y))).card+
      (if total x%d=total y%d then 1 else 0) < n := by
  classical
  intro x y ne
  let T:=Finset.univ.filter (fun k => f k x=f k y ∧ (k.val=0 ∨ tag k x=tag k y))
  have sub : T.card ≤ (Finset.univ.filter (fun k => f k x=f k y)).card :=
    Finset.card_le_card (fun k hk => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.1⟩)
  have H:=template x y ne
  change _+T.card+_ < n
  by_cases same : total x%d=total y%d
  · rw [if_pos same]
    by_contra! many
    have count:=Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin n))) (fun i => x i=y i)
    simp only [Finset.card_univ,Fintype.card_fin] at count
    have dist : hammingDist x y ≤ T.card+1 := by
      change (Finset.univ.filter (fun i => ¬x i=y i)).card ≤ T.card+1
      omega
    have all : total x=total y := by
      by_cases hp : T.Nonempty
      · let k:=T.max' hp
        have hit := (Finset.mem_filter.mp (Finset.max'_mem T hp)).2
        have bound : T.card ≤ k.val+1 := by
          have inc : T⊆Finset.Iic k := fun i mem => Finset.mem_Iic.mpr (Finset.le_max' _ _ mem)
          simpa using Finset.card_le_card inc
        by_cases zero : k.val=0
        · exact wrap x y k zero hit.1 (by omega) same
        · apply recover d (k.val+2) hd (by omega) a ha x y (by omega) same
          exact later k (by omega) x y (hit.2.resolve_left zero)
      · have empty:=Finset.not_nonempty_iff_eq_empty.mp hp
        rw [empty,Finset.card_empty] at dist
        exact recover d 1 hd (by decide) a ha x y dist same ((Nat.mod_one _).trans (Nat.mod_one _).symm)
    rw [if_pos (congrArg (fun u : ℕ => u%m) all)] at H; omega
  · rw [if_neg same]
    split at H <;> omega

namespace WCPAsymmetricCarry
open Polynomial Finset

noncomputable def numerator {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) : K[X] :=
  ∑ i,C (w i*x i)*∏ j∈(univ.erase i),(X-C (w j))

noncomputable def finiteCheck {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) (z : K) : K :=
  ∑ i,(w i*x i)/(z-w i)

theorem basis_degree {K : Type*} [Field K] {n : ℕ} (w : Fin n → K) (i : Fin n) :
    (∏ j∈(univ.erase i),(X-C (w j))).natDegree=n-1 := by
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
  simp

theorem numerator_degree {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) : (numerator w x).natDegree ≤ n-1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_C_mul_le _ _).trans (basis_degree w i).le

theorem numerator_top {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) :
    (numerator w x).coeff (n-1)=∑ i,w i*x i := by
  classical
  simp only [numerator,finsetSum_coeff,coeff_C_mul]
  apply sum_congr rfl
  intro i _
  rw [←basis_degree w i,(monic_prod_X_sub_C w _).coeff_natDegree,mul_one]

theorem eval_off {K : Type*} [Field K] {n : ℕ} (w x : Fin n → K) (z : K) (sep : ∀ i,z ≠ w i) :
    (numerator w x).eval z=finiteCheck w x z*∏ i,(z-w i) := by
  classical
  simp only [numerator,finiteCheck,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X,sum_mul]
  refine sum_congr rfl (fun i _ => ?_)
  rw [←mul_prod_erase univ (fun j => z-w j) (mem_univ i),←mul_assoc,div_mul_cancel₀ _ (sub_ne_zero.mpr (sep i))]

theorem recover_digit {K : Type*} [Field K] {n : ℕ} (w : Fin n ↪ K) (nz : ∀ i,w i ≠ 0)
    (x y : Fin n → K) (k : Fin n) :
    (numerator w x).eval (w k)=(numerator w y).eval (w k) ↔ x k=y k := by
  classical
  let U:=∏ j∈(univ.erase k),(w k-w j)
  have un : U ≠ 0 := prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (w.injective.ne (ne_of_mem_erase hj).symm))
  have only (x : Fin n → K) : (numerator w x).eval (w k)=(w k*x k)*U := by
    simp only [numerator,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_sub,eval_X]
    apply sum_eq_single k
    · intro i _ ne
      have zero : (∏ j∈(univ.erase i),(w k-w j))=0 :=
        prod_eq_zero (i:=k) (mem_erase.mpr ⟨ne.symm,mem_univ k⟩) (sub_self (w k))
      simp [zero]
    · simp
  rw [only,only,mul_left_inj' un,mul_right_inj' (nz k)]

theorem prescribed_separate {K : Type*} [Field K] [DecidableEq K] {n s : ℕ} (hn : 0 < n)
    (w : Fin n ↪ K) (nz : ∀ i,w i ≠ 0) (u : Fin s ↪ K)
    (distinct : ∀ k,u k ≠ 0) (apart : ∀ k i,u k ≠ w i)
    (x y : Fin n → K) (ne : x ≠ y) :
    (univ.filter (fun i => x i=y i)).card+
    (univ.filter (fun k => finiteCheck w x (u k)=finiteCheck w y (u k))).card+
    (if (∑ i,x i)=(∑ i,y i) then 1 else 0)+
    (if (∑ i,w i*x i)=(∑ i,w i*y i) then 1 else 0) < n := by
  classical
  let D:=numerator w x-numerator w y
  have nonzero : D ≠ 0 := by
    intro eq
    have ident : numerator w x=numerator w y := sub_eq_zero.mp eq
    exact ne (funext (fun i => (recover_digit w nz x y i).mp (congrArg (fun p : K[X] => p.eval (w i)) ident)))
  let I:=(univ.filter (fun i => x i=y i)).map w
  let U:=(univ.filter (fun k => finiteCheck w x (u k)=finiteCheck w y (u k))).map u
  have dIU : Disjoint I U := by
    apply disjoint_left.mpr
    intro z hi hu
    obtain ⟨i,_,rfl⟩:=mem_map.mp hi
    obtain ⟨k,_,eq⟩:=mem_map.mp hu
    exact apart k i eq
  have allI (z : K) (hz : z∈I∪U) : D.eval z=0 := by
    rw [show D.eval z=(numerator w x).eval z-(numerator w y).eval z from eval_sub _ _ _,sub_eq_zero]
    rcases mem_union.mp hz with h|h
    · obtain ⟨i,hi,rfl⟩:=mem_map.mp h
      exact (recover_digit w nz x y i).mpr (mem_filter.mp hi).2
    · obtain ⟨k,hk,rfl⟩:=mem_map.mp h
      rw [eval_off w x _ (apart k),eval_off w y _ (apart k),(mem_filter.mp hk).2]
  have zeroAbsent : 0∉I∪U := by
    intro mem
    rcases mem_union.mp mem with h|h
    · obtain ⟨i,_,e⟩:=mem_map.mp h; exact nz i e
    · obtain ⟨k,_,e⟩:=mem_map.mp h; exact distinct k e
  have zeroSum (x : Fin n → K) : finiteCheck w x 0= -(∑ i,x i) := by
    simp only [finiteCheck,zero_sub,div_neg,←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_comm (w i),mul_div_cancel_right₀ _ (nz i)]
  have root0 (agree : (∑ i,x i)=∑ i,y i) : D.eval 0=0 := by
    rw [show D.eval 0=(numerator w x).eval 0-(numerator w y).eval 0 from eval_sub _ _ _,sub_eq_zero,
      eval_off w x _ (fun i => (nz i).symm),eval_off w y _ (fun i => (nz i).symm),zeroSum,zeroSum,agree]
  have d := natDegree_sub_le (numerator w x) (numerator w y)
  have deg : D.natDegree ≤ n-1 := d.trans (max_le (numerator_degree w x) (numerator_degree w y))
  have top (e : (∑ i,w i*x i)=∑ i,w i*y i) : D.natDegree < n-1 := by
    by_contra! h
    have eq : D.natDegree=n-1:=le_antisymm deg h
    have z : D.coeff (n-1)=0 := by simp [D,coeff_sub,numerator_top,e]
    rw [←eq,coeff_natDegree,leadingCoeff_eq_zero] at z
    exact nonzero z
  have count (J : Finset K) (h : ∀ z∈J,D.eval z=0) : J.card ≤ D.natDegree :=
    WCPUnitLocators.agree J id (fun _ _ _ _ ne => isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ne)) D nonzero h
  have card : (I∪U).card=(univ.filter (fun i => x i=y i)).card+
    (univ.filter (fun k => finiteCheck w x (u k)=finiteCheck w y (u k))).card := by
    rw [card_union_of_disjoint dIU]; simp [I,U]
  by_cases first : (∑ i,x i)=∑ i,y i
  · have H:=count (insert 0 (I∪U)) (fun z hz => by
      rcases mem_insert.mp hz with rfl|h; exact root0 first; exact allI _ h)
    rw [card_insert_of_notMem zeroAbsent,card] at H
    rw [if_pos first]; split_ifs with equal
    · have := top equal; omega
    · omega
  · have H:=count _ allI
    rw [card] at H
    rw [if_neg first]; split_ifs with equal
    · have := top equal; omega
    · omega

end WCPAsymmetricCarry

namespace WCPWrapped
def cost (d a b : ℕ) := a+b+1-d
end WCPWrapped

namespace WCPWrapped
open Finset

def good {n p : ℕ} (d : ℕ) (b : Fin n → ℕ) (P : Finset (Fin n)) (w : Fin n → ZMod p) : Prop :=
  (∀ i∈P,w i ≠ 0) ∧ ∀ i∈P,∀ j∈P,i < j → w i ≠ w j ∧
   ∀ x y : ℕ,0 < x → x ≤ b i → 0 < y → y ≤ b j → x+y=d → w i*x+w j*y ≠ 0

theorem assign {n d p : ℕ} (b : Fin n → ℕ) (pr : p.Prime) (hi : ∀ i,b i < d) (dp : d ≤ p)
    (budget : ∀ i : Fin n,(Ioi i).card+(∑ k∈Ioi i,cost d (b i) (b k))+1 < p) :
    ∃ w : Fin n ↪ ZMod p,(∀ i,w i ≠ 0) ∧ ∀ i j : Fin n,i < j →
      ∀ x y : ℕ,0 < x → x ≤ b i → 0 < y → y ≤ b j → x+y=d → w i*x+w j*y ≠ 0 := by
  classical
  letI : Fact p.Prime:=⟨pr⟩
  have pick (P : Finset (Fin n)) : ∃ w : Fin n → ZMod p,good d b P w := by
    induction P using Finset.induction_on_min with
    | empty => exact ⟨fun _ => 0,by simp [good]⟩
    | insert i P smaller ih =>
      obtain ⟨w,nz,rule⟩:=ih
      let interval (j : Fin n):=Icc (d-b j) (b i)
      let bad (j : Fin n):=(interval j).image (fun x : ℕ => -(w j*(d-x:ℕ))/(x:ZMod p))
      let taken:=insert 0 (P.image w ∪ P.biUnion bad)
      have sub : P⊆Ioi i:=fun j hj => mem_Ioi.mpr (smaller j hj)
      have bound (j : Fin n) : (bad j).card ≤ cost d (b i) (b j) := by
        apply card_image_le.trans
        dsimp [interval,cost]
        rw [Nat.card_Icc]; have:=hi j; omega
      have union : (P.biUnion bad).card≤∑ j∈Ioi i,cost d (b i) (b j) :=
        card_biUnion_le.trans ((sum_le_sum (fun j _ => bound j)).trans (sum_le_sum_of_subset sub))
      have used : (P.image w).card ≤ (Ioi i).card:=card_image_le.trans (card_le_card sub)
      have total:=card_insert_le (0:ZMod p) (P.image w ∪ P.biUnion bad)
      have pair:=card_union_le (P.image w) (P.biUnion bad)
      have upper:=budget i
      have fresh : taken.card < (univ : Finset (ZMod p)).card := by
        change (insert 0 (P.image w ∪ P.biUnion bad)).card < _
        rw [card_univ,ZMod.card]; omega
      obtain ⟨z,_,no⟩:=exists_mem_notMem_of_card_lt_card fresh
      have nonzero : z ≠ 0 := by intro e; apply no; simp [taken,e]
      have other (j : Fin n) (hj : j∈P) : z ≠ w j := by
        intro e; apply no; exact mem_insert_of_mem (mem_union_left _ (e ▸ mem_image_of_mem w hj))
      have newrule (j : Fin n) (hj : j∈P) (x y : ℕ) (xp : 0 < x) (xb : x ≤ b i)
          (yp : 0 < y) (yb : y ≤ b j) (sum : x+y=d) : z*x+w j*y ≠ 0 := by
        intro eq
        have xlt : x < p := (xb.trans_lt (hi i)).trans_le dp
        have ux : (x:ZMod p) ≠ 0 := fun e => xlt.not_ge (Nat.le_of_dvd xp ((ZMod.natCast_eq_zero_iff _ _).mp e))
        have idx : x∈interval j := mem_Icc.mpr ⟨by omega,xb⟩
        have val : -(w j*(d-x:ℕ))/(x:ZMod p)=z := by
          rw [show d-x=y by omega]
          apply (div_eq_iff ux).mpr
          linear_combination -eq
        exact no (mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨x,idx,val⟩⟩)))
      let g (k : Fin n):=if k=i then z else w k
      have atI : g i=z := by simp [g]
      have old (k : Fin n) (hk : k∈P) : g k=w k := if_neg (smaller k hk).ne.symm
      refine ⟨g,?_,?_⟩
      · intro k hk; rcases mem_insert.mp hk with rfl|hk
        · simpa only [atI] using nonzero
        · simpa only [old k hk] using nz k hk
      · intro k hk l hl lt
        rcases mem_insert.mp hl with leq|memL
        · subst l
          rcases mem_insert.mp hk with keq|memK
          · exact (lt_irrefl _ (keq ▸ lt)).elim
          · exact (asymm lt (smaller k memK)).elim
        · rw [old l memL]
          rcases mem_insert.mp hk with keq|memK
          · subst k; rw [atI]; exact ⟨other l memL,newrule l memL⟩
          · rw [old k memK]; exact rule k memK l memL lt
  obtain ⟨w,nz,ok⟩:=pick univ
  have diff (i j : Fin n) (lt : i < j) := (ok i (mem_univ i) j (mem_univ j) lt).1
  have inj : Function.Injective w := by
    intro i j e; rcases lt_trichotomy i j with lt|same|gt
    · exact (diff i j lt e).elim
    · exact same
    · exact (diff j i gt e.symm).elim
  exact ⟨⟨w,inj⟩,fun i => nz i (mem_univ i),fun i j lt => (ok i (mem_univ i) j (mem_univ j) lt).2⟩

end WCPWrapped

namespace WCPAsymmetricCarry
open Finset

theorem weighted_recover {n p d : ℕ} (a : Fin n → ℕ) (hd : 0 < d) (fits : ∀ i,a i ≤ d)
    (w : Fin n → ZMod p) (pair : ∀ i j : Fin n,i ≠ j → ∀ u v : ℕ,
      0 < u → u < a i → 0 < v → v < a j → u+v=d → w i*u+w j*v ≠ 0)
    (x y : Word a) (dist : hammingDist x y ≤ 2) (first : total x%d=total y%d)
    (weighted : (∑ i,w i*(x i).val)=(∑ i,w i*(y i).val)) : total x=total y := by
  classical
  by_cases small : hammingDist x y ≤ 1
  · exact recover d 1 hd (by decide) a fits x y small first ((Nat.mod_one _).trans (Nat.mod_one _).symm)
  have impossible (x y : Word a) (ex : hammingDist x y=2) (gt : total y < total x)
      (modEq : total x%d=total y%d) (same : (∑ i,w i*(x i).val)=(∑ i,w i*(y i).val)) : False := by
    let T:=univ.filter (fun i => x i ≠ y i)
    obtain ⟨i,j,ij,eq⟩:=card_eq_two.mp (show T.card=2 from ex)
    have complement (k : Fin n) (hk : k∈Tᶜ) : x k=y k := by simpa [T] using hk
    have raw (z : Word a) : total z=(z i).val+(z j).val+∑ k∈Tᶜ,(z k).val := by
      change (∑ k,(z k).val)=_
      rw [←sum_add_sum_compl T (fun k => (z k).val)]
      congr 1; rw [eq,sum_pair ij]
    have tail : (∑ k∈Tᶜ,(x k).val)=∑ k∈Tᶜ,(y k).val :=
      sum_congr rfl (fun k hk => congrArg Fin.val (complement k hk))
    have out (z : Word a) : (∑ k,w k*(z k).val)=w i*(z i).val+w j*(z j).val+
        ∑ k∈Tᶜ,w k*(z k).val := by
      rw [←sum_add_sum_compl T (fun k => w k*(z k).val)]
      congr 1; rw [eq,sum_pair ij]
    rw [out x,out y,show (∑ k∈Tᶜ,w k*(x k).val)=∑ k∈Tᶜ,w k*(y k).val
      from sum_congr rfl (fun k hk => by rw [complement k hk]),add_left_inj] at same
    have xh:=raw x; have yh:=raw y
    rw [tail] at xh
    have xi:=(x i).isLt.trans_le (fits i); have xj:=(x j).isLt.trans_le (fits j)
    have yd:=Nat.mod_add_div (total y) d
    have xd:=Nat.mod_add_div (total x) d
    have dif : total y/d < total x/d := by
      by_contra! mono
      have h:=Nat.mul_le_mul_left d mono
      omega
    have one : total x/d=total y/d+1 := by
      by_contra! ne
      have le : total y/d+2 ≤ total x/d := by omega
      have h:=Nat.mul_le_mul_left d le
      rw [Nat.mul_add] at h
      omega
    rw [one,Nat.mul_add,Nat.mul_one] at xd
    let u:=(x i).val-(y i).val
    let v:=(x j).val-(y j).val
    have ui : (x i).val=(y i).val+u := by dsimp [u]; omega
    have vj : (x j).val=(y j).val+v := by dsimp [v]; omega
    apply pair i j ij u v (by omega) (by have:=(x i).isLt; omega) (by omega)
      (by have:=(x j).isLt; omega) (by omega)
    rw [ui,vj,Nat.cast_add,Nat.cast_add,mul_add,mul_add] at same
    linear_combination same
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact impossible y x (by rw [hammingDist_comm]; omega) lt first.symm weighted.symm
  · exact impossible x y (by omega) gt first weighted

end WCPAsymmetricCarry

namespace WCPAsymmetricCarry
open Finset

theorem first_unweighted_carry_template (n s d p c : ℕ) (a : Fin n → ℕ) (pr : p.Prime)
    (n4 : 4 ≤ n) (dpos : 0 < d) (dp : d < p) (length : n+s+1 ≤ p)
    (lo : ∀ i,2 ≤ a i) (fits : ∀ i,a i ≤ d) (cap : (∑ i,(a i-1)) < c*d)
    (budget : ∀ i : Fin n,(Ioi i).card+(∑ k∈Ioi i,((a i-1)+(a k-1)+1-d))+1 < p) :
    ∃ g : Fin s → Word a → ℕ,(∀ k x,g k x < (if k.val=0 then p else c*p)) ∧
      ∀ x y,x ≠ y → (univ.filter (fun i => x i=y i)).card+
      (univ.filter (fun k => g k x=g k y)).card+(if total x%d=total y%d then 1 else 0) < n := by
  classical
  letI : Fact p.Prime := ⟨pr⟩
  let b (i : Fin n):=a i-1
  have bh (i : Fin n) : b i < d := by have := lo i; have := fits i; dsimp [b]; omega
  obtain ⟨w,nz,reg⟩:=WCPWrapped.assign b pr bh dp.le (by simpa only [WCPWrapped.cost,b] using budget)
  have pair (i j : Fin n) (ne : i ≠ j) (u v : ℕ) (up : 0 < u) (ua : u < a i)
      (vp : 0 < v) (va : v < a j) (uv : u+v=d) : w i*u+w j*v ≠ 0 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact reg _ _ lt _ _ up (by dsimp [b]; omega) vp (by dsimp [b]; omega) uv
    · rw [add_comm]
      exact reg _ _ gt _ _ vp (by dsimp [b]; omega) up (by dsimp [b]; omega) (by omega)
  let used:=insert 0 (univ.map w)
  let S:=usedᶜ
  have few : used.card ≤ n+1 := by simpa only [card_map,card_univ,Fintype.card_fin] using card_insert_le (0:ZMod p) (univ.map w)
  have enough : s ≤ Fintype.card S := by
    change s ≤ Fintype.card (↥usedᶜ); rw [Fintype.card_coe,card_compl,ZMod.card]; omega
  let dest : Fin s ↪ S := (Fin.castLEEmb enough).trans (Fintype.equivFin S).symm.toEmbedding
  let U : Fin s ↪ ZMod p:=dest.trans (Function.Embedding.subtype _)
  have fresh (k : Fin s) : U k∉used := mem_compl.mp (dest k).property
  have un (k : Fin s) : U k ≠ 0 := fun h => fresh k (h ▸ mem_insert_self _ _)
  have sep (k : Fin s) (i : Fin n) : U k ≠ w i := fun h => fresh k (h ▸
    mem_insert_of_mem (mem_map.mpr ⟨i,mem_univ _,rfl⟩))
  let val (x : Word a) (i : Fin n) : ZMod p := (x i).val
  have coord (x y : Word a) (i : Fin n) : val x i=val y i ↔ x i=y i := by
    constructor
    · intro eq; apply Fin.ext
      have H:=congrArg ZMod.val eq
      simpa [val,ZMod.val_natCast_of_lt ((x i).isLt.trans_le ((fits i).trans dp.le)),
        ZMod.val_natCast_of_lt ((y i).isLt.trans_le ((fits i).trans dp.le))] using H
    · intro e; simp [val,e]
  let head (x : Word a) := ∑ i,w i*val x i
  let row (k : Fin s) (x : Word a) := finiteCheck w (val x) (U k)
  let full (k : Fin (s+1)) (x : Word a) : ZMod p := Fin.cases (head x) (fun i => row i x) k
  let f (k : Fin s) (x : Word a):=(full k.castSucc x).val
  have cnt (x y : Word a) : (univ.filter (fun k : Fin (s+1) => full k x=full k y)).card =
      (if head x=head y then 1 else 0)+(univ.filter (fun k => row k x=row k y)).card := by
    simp only [card_filter,Fin.sum_univ_succ,full,Fin.cases_zero,Fin.cases_succ]
    rfl
  have sm (x y : Word a) : (∑ i,val x i)=(∑ i,val y i) ↔ total x%p=total y%p := by
    have hv (z : Word a) : (∑ i,val z i)=(total z:ZMod p) := by simp [val,total]
    rw [hv,hv,ZMod.natCast_eq_natCast_iff']
  have template (x y : Word a) (ne : x ≠ y) : (univ.filter (fun i => x i=y i)).card+
      (univ.filter (fun k => f k x=f k y)).card+(if total x%p=total y%p then 1 else 0) < n := by
    have h:=prescribed_separate (by omega : 0 < n) w nz U un sep (val x) (val y)
      (fun h => ne (funext (fun i => (coord _ _ _).mp (congrFun h i))))
    simp only [coord,sm] at h
    change _+(univ.filter (fun k => row k x=row k y)).card+_+(if head x=head y then 1 else 0) < n at h
    have le : (univ.filter (fun k => f k x=f k y)).card ≤ (univ.filter (fun k => full k x=full k y)).card := by
      apply card_le_card_of_injOn Fin.castSucc
      · intro k hk; apply mem_filter.mpr
        exact ⟨mem_univ _,(ZMod.val_injective p) ((mem_filter.mp hk).2)⟩
      · intro k _ l _ e; exact Fin.castSucc_injective _ e
    rw [cnt] at le; omega
  let tag (_ : Fin s) (x : Word a):=total x/d
  have wrap (x y : Word a) (k : Fin s) (zero : k.val=0) (eq : f k x=f k y)
      (dist : hammingDist x y ≤ 2) (e : total x%d=total y%d) : total x=total y := by
    have zk : k.castSucc=0 := Fin.ext zero
    have h := (ZMod.val_injective p) eq
    change full k.castSucc x=full k.castSucc y at h
    rw [zk] at h
    exact weighted_recover a (by omega) fits w pair x y dist e h
  have H:=op1056_first_successor_without_carry_tag d p (by omega) a fits f tag
    (fun k _ x y eq => congrArg (fun u : ℕ => u%(k.val+2)) eq) wrap template
  let T (k : Fin s) (x : Word a):=if k.val=0 then 0 else tag k x
  let g (k : Fin s) (x : Word a):=f k x+p*T k x
  have fit (k : Fin s) (x : Word a) : f k x < p:=ZMod.val_lt _
  have bound (x : Word a) : total x < c*d := (sum_le_sum (fun i _ => show (x i).val ≤ a i-1 by have := (x i).isLt; omega)).trans_lt cap
  have short (k : Fin s) (x : Word a) : tag k x < c := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mpr (by simpa [Nat.mul_comm] using bound x)
  refine ⟨g,?_,?_⟩
  · intro k x
    by_cases z : k.val=0
    · simpa [g,T,z] using fit k x
    · simp only [g,T,if_neg z]
      calc f k x+p*tag k x < p+p*tag k x := Nat.add_lt_add_right (fit k x) _
           _ = (tag k x+1)*p := by ring
           _ ≤ c*p := Nat.mul_le_mul_right _ (short k x)
  · intro x y ne
    have eq (k : Fin s) : g k x=g k y ↔ f k x=f k y ∧ (k.val=0 ∨ tag k x=tag k y) := by
      by_cases z : k.val=0
      · simp [g,T,z]
      · simp only [g,T,if_neg z,z,false_or]
        constructor
        · intro e
          have v:=congrArg (fun v : ℕ => v%p) e
          have ef : f k x=f k y := by simpa [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fit k x),Nat.mod_eq_of_lt (fit k y)] using v
          rw [ef] at e
          exact ⟨ef,Nat.eq_of_mul_eq_mul_left pr.pos (Nat.add_left_cancel e)⟩
        · rintro ⟨u,v⟩; rw [u,v]
    simpa only [eq] using H x y ne

end WCPAsymmetricCarry

open Finset in
theorem op1056_numeric_first_untagged_prefix_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (p c : ℕ) (pr : p.Prime) (hj : 4 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1))
    (tail : ∀ i,j < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (pd : a j < p) (len : t ≤ p)
    (cap : (∑ i∈Iio j,(a i-1)) < c*a j)
    (weights : let b:=fun k : Fin j.val => a (k.castLE j.isLt.le)-1
      ∀ i : Fin j.val,(Ioi i).card+(∑ k∈Ioi i,(b i+b k+1-a j))+1 < p)
    (first : p ≤ (∑ i∈Iio j,(a i-1))+(a j-1)+1)
    (later : c*p ≤ 2*((∑ i∈Iio j,(a i-1))+(a j-1))+1) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let b (i : Fin j.val):=a (i.castLE j.isLt.le)
  let D:=(∑ i∈Iio j,(a i-1))+(a j-1)
  have sum : (∑ k : Fin j.val,(b k-1))=∑ i∈Iio j,(a i-1) := by
    apply sum_bij (fun k _ => k.castLE j.isLt.le)
    · intro k _; exact mem_Iio.mpr (show k.castLE j.isLt.le < j from k.isLt)
    · intro k _ v _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro k hk; exact ⟨⟨k.val,show k < j from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
    · intro _ _; rfl
  have hbl (k : Fin j.val) : 2 ≤ b k := lo _
  have hbu (k : Fin j.val) : b k ≤ a j := mono (show k.castLE j.isLt.le ≤ j from k.isLt.le)
  have jpos:=lo j
  obtain ⟨g,room,separate⟩:=WCPAsymmetricCarry.first_unweighted_carry_template j.val (t-j.val-1)
    (a j) p c b pr hj (by omega) pd (by have := j.isLt; omega) hbl hbu (by rwa [sum]) weights
  apply op1056_prefix_agreement_code_obstruction t a j lo mono fail
  refine ⟨g,?_,separate⟩
  intro k x i index after
  have bound:=room k x
  have grow:=op1056_recursive_tail_growth t a j tail i after
  change 2^(i.val-j.val-1)*D+1 ≤ a i at grow
  rw [←index] at grow
  change p ≤ D+1 at first
  change c*p ≤ 2*D+1 at later
  by_cases z : k.val=0
  · rw [if_pos z] at bound
    rw [z,pow_zero,one_mul] at grow
    omega
  · rw [if_neg z] at bound
    have two : 2 ≤ 2^k.val := (by decide : 2 ≤ (2:ℕ)^1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h:=Nat.mul_le_mul_right D two
    omega

open Finset in
theorem op1056_large_failed_alphabet_short_recursive_suffix (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 4 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Iio j,(a i-1))
    (tail : ∀ i,j < i → 1+(∑ k∈Iio i,(a k-1)) ≤ a i)
    (large : max (j.val+8) 16 ≤ a j) (short : t ≤ a j) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let b (i : Fin j.val) := a (i.castLE j.isLt.le)
  let D:=(∑ i∈Iio j,(a i-1))+(a j-1)
  have sum : (∑ k : Fin j.val,(b k-1))=∑ i∈Iio j,(a i-1) := by
    apply sum_bij (fun k _ => k.castLE j.isLt.le)
    · intro k _; exact mem_Iio.mpr (show k.castLE j.isLt.le < j from k.isLt)
    · intro k _ v _ e; exact Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro k hk; exact ⟨⟨k.val,show k < j from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
    · intro _ _; rfl
  have hbl (k : Fin j.val) : 2 ≤ b k := lo _
  have hbu (k : Fin j.val) : b k ≤ a j := mono (show k.castLE j.isLt.le ≤ j from k.isLt.le)
  have hbm : Monotone b := fun _ _ e => mono e
  obtain ⟨p,pr,dp,pd,choice⟩:=op1056_doubled_interval_prime_tail_budget j.val (a j) (fun k => b k-1)
    (fun _ _ le => Nat.sub_le_sub_right (hbm le) 1)
    (fun k => by have := hbl k; omega) (fun k => by have := hbl k; have := hbu k; omega)
    large (by rwa [sum])
  have dpos:=lo j
  have jd : j.val+8 ≤ a j := (le_max_left _ _).trans large
  rcases choice with equal|ordinary|⟨weights,c,cl,cu,cap,cost⟩
  · letI : Fact p.Prime:=⟨pr⟩
    apply op1056_prime_power_prefix_through_recursive_tail t a j lo mono (by omega) fail tail (ZMod p)
    · rw [ZMod.card]; omega
    · intro i hi; rw [ZMod.card]; exact (mono hi.le).trans dp
    · rw [ZMod.card,equal]
  · apply op1056_unit_locator_prefix_obstruction t a j p lo mono (by omega) pr.two_le
      (fun k hk ht => (pr.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd hk dv).not_gt (ht.trans_le (short.trans dp)))).symm)
      (fun i hi => (mono hi.le).trans dp) fail
    apply op1056_recursive_tail_tag_capacity t a j tail
    rw [sum] at ordinary
    omega
  · by_cases equal : p=a j
    · letI : Fact p.Prime:=⟨pr⟩
      apply op1056_prime_power_prefix_through_recursive_tail t a j lo mono (by omega) fail tail (ZMod p)
      · rw [ZMod.card]; omega
      · intro i hi; rw [ZMod.card]; exact (mono hi.le).trans dp
      · rw [ZMod.card,equal]
    apply op1056_numeric_first_untagged_prefix_obstruction t a j p c pr hj lo mono fail tail
      (by omega) (short.trans dp) _ weights _ _
    · rwa [←sum]
    · omega
    · rw [sum] at cost
      have eq : (∑ i∈Iio j,(a i-1))+(a j-1)=(∑ i∈Iio j,(a i-1))+a j-1 := by omega
      rwa [eq]

namespace WCPBinaryTernary

def bit : Fin 4 → Fin 2 := ![0,0,1,1]
def col : Fin 4 → Fin 4 → Fin 3 := ![![0,1,0,2],![0,1,2,0],![1,0,0,2],![1,0,2,0]]

theorem apart : ∀ (u v k : Fin 4),u ≠ v → bit u=bit v → col k u ≠ col k v := by decide +kernel
theorem unique : ∀ (u v k l : Fin 4),u ≠ v → col k u=col k v → col l u=col l v → k=l := by decide +kernel

end WCPBinaryTernary

open WCPBinaryTernary Finset in
theorem op1056_binary_ternary_packing_obstruction (t m : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (positive : 0 < m)
    (bin : (univ.filter (fun i => a i=2)).card ≤ m)
    (ter : (univ.filter (fun i => a i=3)).card ≤ 4*m)
    (cover : 3*m < (univ.filter (fun i => a i ≤ 3)).card) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  let r:=t-(m+1)
  have size : L.card ≤ t := by simpa using card_le_univ L
  change 3*m < L.card at cover
  change B.card ≤ m at bin
  have bound : Fintype.card T ≤ Fintype.card (Fin 4 × Fin m) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]
    exact ter
  obtain ⟨assign⟩:=Function.Embedding.nonempty_of_card_le bound
  let C (u : Fin 3) (i : Fin t) : Fin (a i) :=
    if h : u.val < a i then ⟨u.val,h⟩ else ⟨0,by have := lo i; omega⟩
  let D (u : Fin 4) (i : Fin t) : Fin (a i) :=
    if b : a i=2 then Fin.castLE (lo i) (bit u)
    else if h : i∈T then Fin.castLE (show 3 ≤ a i from (mem_filter.mp h).2.ge) (col (assign ⟨i,h⟩).1 u)
    else ⟨u.val,by
      have h3 : a i ≠ 3 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      have := lo i; have := u.isLt; omega⟩
  have ct (x y : (i : Fin t) → Fin (a i)) :
      (univ.filter (fun i => x i=y i)).card+hammingDist x y=t := by
    simpa [hammingDist] using card_filter_add_card_filter_not (s:=(univ : Finset (Fin t))) (fun i => x i=y i)
  intro wc
  apply op1056_packing_larger_than_cover a (show 3 < 4 by decide) C D _ _ _ (wc r (by dsimp [r]; omega))
  · intro u v ne
    have sub : (univ.filter (fun i => C u i=C v i)) ⊆ B := by
      intro i hi
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_contra h
      have au : u.val < a i := by have := lo i; have := u.isLt; omega
      have av : v.val < a i := by have := lo i; have := v.isLt; omega
      exact ne (Fin.ext (by simpa [C,au,av] using congrArg Fin.val (mem_filter.mp hi).2))
    have := card_le_card sub; have := ct (C u) (C v); dsimp [r]; omega
  · intro x
    let row (i : L) : Fin 3 := ⟨(x i.val).val,(x i.val).isLt.trans_le (mem_filter.mp i.property).2⟩
    have load : Fintype.card (Fin 3)*m < Fintype.card L := by simpa using cover
    obtain ⟨u,hu⟩:=Fintype.exists_lt_card_fiber_of_mul_lt_card (f:=row) load
    have sub : (univ.filter (fun i : L => row i=u)).card ≤ (univ.filter (fun i => x i=C u i)).card := by
      apply card_le_card_of_injOn Subtype.val
      · intro i hi
        have eq : (x i.val).val=u.val := congrArg Fin.val (mem_filter.mp hi).2
        have hu : u.val < a i.val := eq ▸ (x i.val).isLt
        exact mem_filter.mpr ⟨mem_univ _,Fin.ext (by simpa [C,hu] using eq)⟩
      · exact fun _ _ _ _ => Subtype.ext
    have := ct x (C u)
    exact ⟨u,by dsimp [r]; omega⟩
  · intro u v ne
    let E:=univ.filter (fun i => D u i=D v i)
    have noLarge (i : E) (b : a i.val ≠ 2) (h : i.val∉T) : False := by
      exact ne (Fin.ext (by simpa [D,b,h] using congrArg Fin.val (mem_filter.mp i.property).2))
    have matchCol (i : E) (h : i.val∈T) : col (assign ⟨i.val,h⟩).1 u=col (assign ⟨i.val,h⟩).1 v := by
      have b : a i.val ≠ 2 := by have zz : a i.val=3 := (mem_filter.mp h).2; omega
      apply Fin.ext
      simpa [D,b,h] using congrArg Fin.val (mem_filter.mp i.property).2
    have small : E.card ≤ m := by
      by_cases same : WCPRecursiveAlphabetProof.WCPBinaryTernary.bit u=WCPRecursiveAlphabetProof.WCPBinaryTernary.bit v
      · apply le_trans (card_le_card (show E⊆B from ?_)) bin
        intro i hi
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_contra b
        by_cases h : i∈T
        · exact apart u v _ ne same (matchCol ⟨i,hi⟩ h)
        · exact noLarge ⟨i,hi⟩ b h
      · have inside (i : E) : i.val∈T := by
          by_contra h
          by_cases b : a i.val=2
          · exact same (Fin.ext (by simpa [D,b] using congrArg Fin.val (mem_filter.mp i.property).2))
          · exact noLarge i b h
        let f (i : E) := (assign ⟨i.val,inside i⟩).2
        have inj : Function.Injective f := by
          intro i k eq
          have first := unique u v _ _ ne (matchCol i (inside i)) (matchCol k (inside k))
          exact Subtype.ext (congrArg (fun x : T => x.val) (assign.injective (Prod.ext first eq)))
        simpa using Fintype.card_le_of_injective f inj
    have eq := ct (D u) (D v)
    change E.card+hammingDist (D u) (D v)=t at eq
    dsimp [r]; omega

open Finset in
theorem op1056_ternary_multiplicity_at_most_twelve (t : ℕ) (a : Fin t → ℕ)
    (lo : ∀ i,2 ≤ a i) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    (univ.filter (fun i => a i=3)).card ≤ 12 := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  have b : B.card ≤ 4 := by
    by_contra! h
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by change 2 < B.card; omega)
      (Or.inr (by change B.card ≠ 4; omega)) wc
  have eq : B∪T=L := by
    ext i
    simp only [B,T,L,mem_union,mem_filter,mem_univ,true_and]
    have := lo i; omega
  have dis : Disjoint B T := Finset.disjoint_left.mpr (fun i hb ht => by
    have a2 : a i=2 := (mem_filter.mp hb).2
    have a3 : a i=3 := (mem_filter.mp ht).2
    omega)
  have count : L.card=B.card+T.card := by rw [←eq,card_union_of_disjoint dis]
  by_contra! large
  change 12 < T.card at large
  let m:=max B.card ((T.card+3)/4)
  apply op1056_binary_ternary_packing_obstruction t m a lo (by dsimp [m]; omega) (le_max_left _ _)
    (by change T.card ≤ 4*m; dsimp [m]; omega) _ wc
  change 3*m < L.card
  dsimp [m]; omega

open Finset in
theorem op1056_eight_spare_locators_force_small_index (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (lo : ∀ i,2 ≤ a i) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (tight : ∀ p : ℕ,p.Prime → max 16 (j.val+8) ≤ p → (∑ i∈Iic j,(a i-1))+1 < 2*p) :
    j.val ≤ 58 := by
  classical
  by_contra! tall
  let I:=Iic j
  let D:=∑ i∈I,(a i-1)
  let H (v : ℕ):=I.filter (fun i => a i=v)
  have number : I.card=j.val+1 := by simp [I]
  have count (q : ℕ) : (H q).card ≤ (univ.filter (fun i => a i=q)).card :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  have cb : (H 2).card ≤ 4 := by
    apply (count 2).trans
    by_contra! high
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
  have cc : (H 3).card ≤ 12 := (count 3).trans (op1056_ternary_multiplicity_at_most_twelve t a lo wc)
  have how (q : ℕ) : (∑ i∈I,if a i=q then 1 else 0)=(H q).card := by simp [H,sum_boole]
  have lower := sum_le_sum (s:=I) (fun i _ => (show 3 ≤ (a i-1)+(if a i=2 then 1 else 0)+
    (if a i=2 then 1 else 0)+(if a i=3 then 1 else 0) by have := lo i; split_ifs <;> omega))
  simp only [sum_add_distrib,how,sum_const,nsmul_eq_mul] at lower
  rw [number] at lower
  norm_cast at lower
  have low : 3*(j.val+1) ≤ D+20 := by dsimp [D]; omega
  let S:=I.filter (fun i => a i ≤ 5)
  let L:=I.filter (fun i => ¬a i ≤ 5)
  have limited : S.card ≤ 1000000 :=
    (card_le_card (show S⊆univ.filter (fun i => a i ≤ 5) from
      fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)).trans
      (op1056_polynomial_bounded_alphabet_density t 5 a lo (by decide) wc)
  have split : S.card+L.card=I.card := card_filter_add_card_filter_not (s:=I) (fun i => a i ≤ 5)
  have mass : L.card*4≤∑ i∈I,(a i-2) := calc
    _ = ∑ _∈L,4 := by simp
    _ ≤ ∑ i∈L,(a i-2) := sum_le_sum (fun i hi => by have high := (mem_filter.mp hi).2; omega)
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have shift : (∑ i∈I,(a i-2))+I.card=D := calc
    _ = ∑ i∈I,((a i-2)+1) := by simp [sum_add_distrib]
    _ = _ := sum_congr rfl (fun i _ => by have := lo i; omega)
  have coarse : 5*(j.val+1) ≤ D+4000000 := by omega
  let x:=j.val+8
  have x25 : 25 ≤ x := by dsimp [x]; omega
  have full : max 16 (j.val+8)=x := max_eq_right (by omega)
  obtain ⟨p,pr,lower,upper⟩:=Nat.exists_prime_lt_and_le_two_mul x (by omega)
  have weak:=tight p pr (by rw [full]; exact lower.le)
  change D+1 < 2*p at weak
  have xcap : x ≤ 5000020 := by dsimp [x] at *; omega
  obtain ⟨q,qp,ql,qu⟩:=WCPFinitePrimes.bounded x x25 xcap
  have strong:=tight q qp (by rw [full]; exact ql)
  change D+1 < 2*q at strong
  dsimp [x] at qu
  omega

open Finset in
theorem op1056_eight_spare_locators_bound_thirty (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (lo : ∀ i,2 ≤ a i) (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (tight : ∀ p : ℕ,p.Prime → max 16 (j.val+8) ≤ p → (∑ i∈Iic j,(a i-1))+1 < 2*p) :
    j.val ≤ 30 := by
  classical
  have ht := op1056_eight_spare_locators_force_small_index t a j lo wc tight
  by_contra! tall
  let I:=Iic j
  let D:=∑ i∈I,(a i-1)
  let H (v : ℕ):=I.filter (fun i => a i=v)
  have number : I.card=j.val+1 := by simp [I]
  have count (q : ℕ) : (H q).card ≤ (univ.filter (fun i => a i=q)).card :=
    card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  have cb : (H 2).card ≤ 4 := by
    apply (count 2).trans
    by_contra! high
    exact op1056_repeated_minimum_obstruction t 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
  have cc : (H 3).card ≤ 5 := (count 3).trans (op1056_ternary_multiplicity_at_most_five t a lo wc)
  have how (q : ℕ) : (∑ i∈I,if a i=q then 1 else 0)=(H q).card := by simp [H,sum_boole]
  have lower := sum_le_sum (s:=I) (fun i _ => (show 3 ≤ (a i-1)+(if a i=2 then 1 else 0)+
    (if a i=2 then 1 else 0)+(if a i=3 then 1 else 0) by have := lo i; split_ifs <;> omega))
  simp only [sum_add_distrib,how,sum_const,nsmul_eq_mul] at lower
  rw [number] at lower
  norm_cast at lower
  have low : 3*(j.val+1) ≤ D+13 := by dsimp [D]; omega
  have no (p : ℕ) (pr : p.Prime) (enough : j.val+8 ≤ p) (tooSmall : 2*p ≤ 3*(j.val+1)-12) : False := by
    have h := tight p pr (max_le (by omega) enough)
    change D+1 < 2*p at h
    omega
  by_cases h41 : j.val+8 ≤ 41
  · exact no 41 (by decide) h41 (by omega)
  by_cases h43 : j.val+8 ≤ 43
  · exact no 43 (by decide) h43 (by omega)
  by_cases h47 : j.val+8 ≤ 47
  · exact no 47 (by decide) h47 (by omega)
  by_cases h53 : j.val+8 ≤ 53
  · exact no 53 (by decide) h53 (by omega)
  by_cases h59 : j.val+8 ≤ 59
  · exact no 59 (by decide) h59 (by omega)
  by_cases h61 : j.val+8 ≤ 61
  · exact no 61 (by decide) h61 (by omega)
  exact no 67 (by decide) (by omega) (by omega)

namespace WCPTwoLiftAssembly
open Finset

theorem assemble (smallBox : FiniteObstruction)
    (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a (headIndex n) ≤ ∑ i∈Iio (headIndex n),(a i-1))
    (tail : ∀ i,headIndex n < i → 1+∑ k∈Iio i,(a k-1) ≤ a i) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  intro wc
  by_cases low : n ≤ 3
  · interval_cases n
    · have h:=op1056_five_factor_recursive_bound a lo mono wc (headIndex 2) (by decide)
      exact (Nat.not_succ_le_self _) ((Nat.add_comm 1 _ ▸ h).trans fail)
    · have h4:=tail (4 : Fin 6) (by decide)
      have h5:=tail (5 : Fin 6) (by decide)
      change a 3 ≤ ∑ i∈Iio (3 : Fin 6),(a i-1) at fail
      rw [show Iio (3 : Fin 6)={0,1,2} by decide] at fail
      rw [show Iio (4 : Fin 6)={0,1,2,3} by decide] at h4
      rw [show Iio (5 : Fin 6)={0,1,2,3,4} by decide] at h5
      simp at fail h4 h5
      have L0:=lo 0; have L1:=lo 1; have L2:=lo 2; have L3:=lo 3; have L4:=lo 4
      exact op1056_fourth_prefix_two_lift_obstruction a lo mono (by omega) (by omega) (by omega)
        (wc 3 (by decide))
  let j:=headIndex n
  have jn : j.val=n := rfl
  have hj : 4 ≤ j.val := by omega
  have pos : 0 < n+3-j.val := by omega
  by_cases big : max 16 (n+8) ≤ a j
  · have enough : n+8 ≤ a j := (le_max_right _ _).trans big
    exact op1056_large_failed_alphabet_short_recursive_suffix (n+3) a j hj lo mono fail tail
      (by simpa [jn,max_comm] using big) (by omega) (wc _ pos)
  have tight (p : ℕ) (pr : p.Prime) (ge : max 16 (n+8) ≤ p) :
      (∑ i∈Iic j,(a i-1))+1 < 2*p := by
    by_contra! room
    have pd : a j ≤ p := (Nat.le_of_lt (Nat.lt_of_not_ge big)).trans ge
    have pt : n+3 ≤ p := by have : n+8 ≤ p := (le_max_right _ _).trans ge; omega
    have eq : Iic j=insert j (Iio j) := by
      ext i
      simp only [mem_Iic,mem_insert,mem_Iio]
      exact le_iff_eq_or_lt
    rw [eq,sum_insert (by simp)] at room
    apply op1056_unit_locator_prefix_obstruction (n+3) a j p lo mono (by omega) pr.two_le
      (fun k hk ht => (pr.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd hk dv).not_gt (ht.trans_le pt))).symm)
      (fun i hi => (mono hi.le).trans pd) fail _ (wc _ pos)
    apply op1056_recursive_tail_tag_capacity (n+3) a j tail
    omega
  have small := op1056_eight_spare_locators_bound_thirty (n+3) a j lo wc (by simpa only [jn] using tight)
  exact smallBox n (by omega) (by omega) a lo mono fail tail (Nat.lt_of_not_ge big) tight wc

end WCPTwoLiftAssembly

namespace WCPTwoLiftFinite
open WCPLiftCoverage (budget kills minima low_count few_count)

def rowHeads : ℕ → ℕ → List (List ℕ)
  | 4, 3 => [[2,2,2,2]]
  | 5, 5 => [[4,4,4,4,5],[3,4,4,4,5],[3,4,4,5,5],[3,3,4,5,5],[3,3,5,5,5],[2,4,4,4,5],[2,4,4,5,5],[2,4,5,5,5],[2,3,5,5,5],[2,2,5,5,5],[2,2,3,4,5]]
  | 6, 5 => [[3,3,3,4,4,5],[2,3,4,4,4,5],[2,3,3,4,4,5],[2,3,3,4,5,5],[2,2,4,4,4,5],[2,2,4,4,5,5],[2,2,3,4,5,5],[2,2,3,5,5,5],[2,2,2,2,4,5],[2,2,2,2,3,5]]
  | 7, 4 => [[2,2,2,2,3,3,4]]
  | 7, 5 => [[2,3,3,3,3,3,5],[2,2,3,3,3,4,5],[2,2,3,3,3,5,5],[2,2,2,2,4,5,5],[2,2,2,2,5,5,5]]
  | 8, 3 => [[2,2,2,2,3,3,3,3]]
  | 8, 5 => [[2,2,2,2,3,4,4,5],[2,2,2,2,3,3,4,5],[2,2,2,2,3,3,5,5]]
  | 9, 5 => [[2,2,2,2,3,4,4,4,5],[2,2,2,2,3,3,4,4,5],[2,2,2,2,3,3,4,5,5]]
  | 9, 6 => [[2,2,2,2,3,3,4,4,5],[2,2,2,2,3,3,4,4,6]]
  | 10, 5 => [[2,2,2,2,3,3,3,3,3,5]]
  | 10, 6 => [[2,2,2,2,3,3,3,3,3,5],[2,2,2,2,3,3,3,3,3,6]]
  | 11, 6 => [[2,2,3,3,3,3,4,4,4,4,6],[2,2,2,2,4,4,4,4,4,4,6],[2,2,2,2,3,4,4,4,4,4,6],[2,2,2,2,3,4,4,4,4,5,6],[2,2,2,2,3,3,4,4,4,4,6],[2,2,2,2,3,3,4,4,4,5,6],[2,2,2,2,3,3,4,4,4,6,6],[2,2,2,2,3,3,4,4,5,5,6],[2,2,2,2,3,3,3,3,3,4,6],[2,2,2,2,3,3,3,3,3,5,6],[2,2,2,2,3,3,3,3,3,6,6]]
  | 11, 7 => [[2,2,2,2,3,4,4,4,4,4,6],[2,2,2,2,3,3,4,4,4,4,6],[2,2,2,2,3,3,4,4,4,4,7],[2,2,2,2,3,3,4,4,4,5,6],[2,2,2,2,3,3,3,3,3,4,6],[2,2,2,2,3,3,3,3,3,4,7],[2,2,2,2,3,3,3,3,3,5,6],[2,2,2,2,3,3,3,3,3,5,7],[2,2,2,2,3,3,3,3,3,6,6],[2,2,2,2,3,3,3,3,3,6,7],[2,2,2,2,3,3,3,3,3,7,7]]
  | 12, 6 => [[2,2,2,2,3,3,3,3,3,4,4,6],[2,2,2,2,3,3,3,3,3,4,5,6],[2,2,2,2,3,3,3,3,3,4,6,6],[2,2,2,2,3,3,3,3,3,5,5,6]]
  | 12, 7 => [[2,2,2,2,3,3,3,3,3,4,4,6],[2,2,2,2,3,3,3,3,3,4,4,7],[2,2,2,2,3,3,3,3,3,4,5,6]]
  | _, _ => []

def ordinaryPrimes : List ℕ := [7,11,13,17,19,23,29,31,37]
def weightPrimes : List ℕ := [7,11,13,17]
def subfields : List (ℕ × ℕ × ℕ) := [(2,4,8),(2,4,16),(2,4,32),(2,8,16),(3,3,9),(5,5,25)]

def mass (d : ℕ) (xs : List ℕ) : ℕ :=
  match xs with
  | [] => 0
  | x::ys => max (ys.length+1+(ys.map (fun y => x+y-1-d)).sum) (mass d ys)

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
    ordinaryPrimes.any (fun p => decide (max A (n+3) ≤ p ∧ (p ≤ d ∨ 2*p ≤ q))) ||
    weightPrimes.any (fun p => decide (d < p ∧ n+3 ≤ p ∧ mass d xs < p ∧ p ≤ q ∧
        (B/d+1)*p ≤ 2*q-1)) ||
    subfields.any (fun f => let U:=f.2.1; let Q:=f.2.2
      decide (A ≤ U ∧ U ≤ d ∧ n+2 ≤ Q ∧ (n+3 ≤ Q ∨ 3 ≤ d) ∧ Q ≤ q)) ||
    (rowHeads n d).contains xs

def ceiling (n : ℕ) : ℕ :=
  ([17,19,23,29,31,37,41].find? (fun p => decide (max 16 (n+8) ≤ p))).getD 0

/-- A lower bound for the deficit of a remaining prefix with at most four
binary and five ternary symbols in the full head. -/
def minimumBudget (r c2 c3 : ℕ) : ℕ :=
  max r (max (2*r-(4-c2)) (3*r-2*(4-c2)-(5-c3)))

def primeCut (d M n B : ℕ) : Bool :=
  ordinaryPrimes.any (fun p => decide (max M (n+3) ≤ p ∧ (p ≤ d ∨ 2*p ≤ B+d)))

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

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
open WCPLiftCoverage (budget kills minima low_count few_count)

theorem last_le {xs : List ℕ} {d : ℕ} (bound : ∀ v ∈ xs, v ≤ d) :
    xs.getLast?.getD 0 ≤ d := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.getLast?_eq_getLast_of_ne_nil (by simp)]
    exact bound _ (List.getLast_mem _)

theorem budget_upper (xs : List ℕ) (U : ℕ) (hi : ∀ v∈xs,v ≤ U) :
    budget xs ≤ xs.length*(U-1) := by
  induction xs with
  | nil => simp [budget]
  | cons x xs ih =>
    have a:=Nat.sub_le_sub_right (hi x (List.mem_cons_self ..)) 1
    have b:=ih (fun v hv => hi v (List.mem_cons_of_mem _ hv))
    simp only [WCPLiftCoverage.budget_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem le_fold_max {x : ℕ} {xs : List ℕ} (h : x∈xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|hy
    · exact le_max_left _ _
    · exact (ih hy).trans (le_max_right _ _)

theorem bound_complete (todo acc : List ℕ) (U : ℕ) (hi : ∀ v∈todo,v ≤ U) :
    ∀ v∈todo.reverse++acc,v ≤ max U (acc.foldr max 0) := by
  intro v hv
  rcases List.mem_append.mp hv with left|right
  · exact (hi v (List.mem_reverse.mp left)).trans (le_max_left _ _)
  · exact (le_fold_max right).trans (le_max_right _ _)

set_option maxHeartbeats 1200000 in
theorem walk_sound (d A : ℕ) (todo : List ℕ) (acc : List ℕ) (U money c2 c3 : ℕ)
    (order : todo.Pairwise (· ≥ ·)) (low : ∀ v∈todo,2 ≤ v) (high : ∀ v∈todo,v ≤ U)
    (room : budget todo ≤ money) (twos : c2+todo.count 2 ≤ 4) (threes : c3+todo.count 3 ≤ 5)
    (last : (todo.reverse++acc).getLast?.getD 0 ≤ d)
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
             (p ≤ d ∨ 2*p ≤ budget full+d)))=true := by
        apply List.any_eq_true.mpr
        refine ⟨p,hp,decide_eq_true ?_⟩
        have cap : full.getLast?.getD 0 ≤ max U (acc.foldr max 0):=last_le (bound_complete (v::xs) acc U high)
        omega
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
    have h:=ih (v::acc) v (money-(v-1)) _ _ before.2 lx before.1 (by omega) cap2 cap3 (by simpa [List.reverse_cons,List.append_assoc] using last) take
    simpa [List.reverse_cons,List.append_assoc] using h

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
open Finset

theorem mass_bound {n : ℕ} (d : ℕ) (f : Fin n → ℕ) (i : Fin n) :
    (Ioi i).card+1+(∑ j∈Ioi i,(f i+f j-1-d)) ≤ mass d (List.ofFn f) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [List.ofFn_succ,mass]
    refine Fin.cases ?_ (fun v => ?_) i
    · apply le_trans _ (le_max_left _ _)
      simp [Fin.sum_Ioi_zero,Fin.Ioi_zero_eq_map,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    · apply le_trans _ (le_max_right _ _)
      rw [Fin.Ioi_succ,Finset.card_map,Finset.sum_map]
      exact ih (fun j => f j.succ) v

theorem ordinary_prime (p : ℕ) : p∈ordinaryPrimes → p.Prime := by
  simp only [ordinaryPrimes,List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

theorem weight_prime (p : ℕ) : p∈weightPrimes → p.Prime := by
  simp only [weightPrimes,List.mem_cons,List.not_mem_nil,or_false]
  rintro (rfl|rfl|rfl|rfl) <;> decide

theorem realize_sub (s : ℕ × ℕ × ℕ) (mem : s∈subfields) :
    ∃ e v : ℕ,s.1.Prime ∧ v ≤ e ∧ e ≠ 0 ∧ s.1^v=s.2.1 ∧ s.1^e=s.2.2 := by
  simp only [subfields,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨3,2,by decide⟩
  · exact ⟨4,2,by decide⟩
  · exact ⟨5,2,by decide⟩
  · exact ⟨4,3,by decide⟩
  · exact ⟨2,1,by decide⟩
  · exact ⟨2,1,by decide⟩

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
open Finset WCPTwoLiftAssembly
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
  have out:=walk_sound d d xs.reverse [] d _ _ _ sorted
    (fun x hx => low x (List.mem_reverse.mp hx)) (fun x hx => high x (List.mem_reverse.mp hx))
    (by omega) (by simpa using twos) (by simpa using threes) (by simpa using last_le high) check
  simpa using out

abbrev pre {n : ℕ} (a : Fin (n+3) → ℕ) (i : Fin n) := a i.castSucc.castSucc.castSucc

theorem budget_pre {n : ℕ} (a : Fin (n+3) → ℕ) :
    WCPLiftCoverage.budget (List.ofFn (pre a))=∑ i∈Iio (headIndex n),(a i-1) := by
  rw [WCPLiftCoverage.shape_budget]
  apply sum_bij (fun i _ => i.castSucc.castSucc.castSucc)
  · intro k _; exact mem_Iio.mpr (show k.castSucc.castSucc.castSucc < headIndex n from k.isLt)
  · intro k _ l _ e; exact Fin.ext (congrArg (fun v : Fin (n+3) => v.val) e)
  · intro k hk; exact ⟨⟨k.val,show k < headIndex n from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
  · intro _ _; rfl

theorem prefix_counts {n : ℕ} (a : Fin (n+3) → ℕ) (v : ℕ) :
    (if a (headIndex n)=v then 1 else 0)+(List.ofFn (pre a)).count v ≤
      (univ.filter (fun i => a i=v)).card := by
  let full (i : Fin (n+1)):=a i.castSucc.castSucc
  have last : List.ofFn full=List.ofFn (pre a)++[a (headIndex n)] := by
    simpa [full,pre,headIndex,List.concat_eq_append] using List.ofFn_succ' full
  have h:=(WCPLiftCoverage.countp_ofFn full (fun x => x==v))
  have cnt : (List.ofFn full).count v=(univ.filter (fun i => full i=v)).card := by
    simpa [List.count] using h
  have le : (univ.filter (fun i => full i=v)).card ≤ (univ.filter (fun i => a i=v)).card := by
    apply card_le_card_of_injOn (fun i : Fin (n+1) => i.castSucc.castSucc)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ j _ e; exact Fin.ext (congrArg (fun q : Fin (n+3) => q.val) e)
  rw [←cnt,last,List.count_append] at le
  by_cases e : a (headIndex n)=v <;> simp_all [List.count_cons,add_comm]

theorem graph_shape {n : ℕ} (n30 : n ≤ 30) (a : Fin (n+3) → ℕ)
    (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a))
    (dhi : a (headIndex n) < max 16 (n+8))
    (tight : ∀ p : ℕ,p.Prime → max 16 (n+8) ≤ p →
      (∑ i∈Iic (headIndex n),(a i-1))+1 < 2*p)
    (check : dimension n=true) : leaf (List.ofFn (pre a)) (a (headIndex n))=true := by
  classical
  let j:=headIndex n
  have jn : j.val=n := rfl
  have dpos:=lo j
  have sum : (∑ k : Fin n,(pre a k-1))=∑ i∈Iio j,(a i-1) := by
    apply sum_bij (fun k _ => k.castSucc.castSucc.castSucc)
    · intro k _; exact mem_Iio.mpr (show k.castSucc.castSucc.castSucc < j from k.isLt)
    · intro k _ l _ e; exact Fin.ext (congrArg (fun v : Fin (n+3) => v.val) e)
    · intro k hk; exact ⟨⟨k.val,show k < j from mem_Iio.mp hk⟩,mem_univ _,rfl⟩
    · intro _ _; rfl
  have eq : Iic j=insert j (Iio j) := by ext i; simp only [mem_Iic,mem_insert,mem_Iio]; exact le_iff_eq_or_lt
  have p:=ceiling_spec ⟨n,by omega⟩
  have room:=tight (ceiling n) p.1 p.2
  change (∑ i∈Iic j,(a i-1))+1 < _ at room
  rw [eq,sum_insert (by simp)] at room
  have bin : (univ.filter (fun i => a i=2)).card ≤ 4 := by
    by_contra! h
    exact op1056_repeated_minimum_obstruction (n+3) 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
  apply of_proved_dimension n (a j) (List.ofFn (pre a)) check List.length_ofFn (List.pairwise_ofFn.mpr (fun _ _ h => mono h.le))
    (fun v mem => by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem; exact lo _)
    (fun v mem => by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp mem; exact mono (show i.castSucc.castSucc.castSucc ≤ j from i.isLt.le))
    dpos dhi
  · rw [WCPLiftCoverage.shape_budget,sum]; omega
  · exact (prefix_counts a 2).trans bin
  · exact (prefix_counts a 3).trans (op1056_ternary_multiplicity_at_most_five _ a lo wc)

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
open WCPTwoLiftAssembly Finset

abbrev firstAfter (n : ℕ) : Fin (n+3) := (Fin.last (n+1)).castSucc
abbrev lastAfter (n : ℕ) : Fin (n+3) := Fin.last (n+2)
abbrev fullHead {n : ℕ} (a : Fin (n+3) → ℕ) := a (headIndex n)::List.ofFn (pre a)

theorem count_head {n : ℕ} (a : Fin (n+3) → ℕ) (p : ℕ → Bool)
    (later : ∀ i,headIndex n < i → p (a i)=false) :
    (fullHead a).countP p=(univ.filter (fun i => p (a i)=true)).card := by
  have all : List.ofFn a=List.ofFn (pre a)++[a (headIndex n),a (firstAfter n),a (lastAfter n)] := by
    rw [List.ofFn_succ' a,List.ofFn_succ' (fun i => a i.castSucc),
        List.ofFn_succ' (fun i => a i.castSucc.castSucc)]
    simp [List.concat_eq_append,pre,headIndex,firstAfter,lastAfter]
  have first:=later (firstAfter n) (show n < n+1 by omega)
  have last:=later (lastAfter n) (show n < n+2 by omega)
  rw [←WCPLiftCoverage.countp_ofFn,all]
  simp [fullHead,List.countP_append,List.countP_cons,first,last,add_comm]

theorem later_large {n : ℕ} (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i)
    (fail : a (headIndex n) ≤ ∑ i∈Iio (headIndex n),(a i-1))
    (tail : ∀ k,headIndex n < k → 1+∑ i∈Iio k,(a i-1) ≤ a k) :
    ∀ i,headIndex n < i → max (a (headIndex n)) 3 < a i := by
  intro i hi
  let j:=headIndex n
  let D:=(∑ k∈Iio j,(a k-1))+(a j-1)
  have growth:=op1056_recursive_tail_growth _ a j tail i hi
  change 2^(i.val-j.val-1)*D+1 ≤ a i at growth
  have hp : 1 ≤ 2^(i.val-j.val-1) := Nat.two_pow_pos _
  have mul:=Nat.mul_le_mul_right D hp
  rw [one_mul] at mul
  have low:=lo j
  change a j ≤ ∑ k∈Iio j,(a k-1) at fail
  have largeD : a j+1 ≤ D := by dsimp only [D]; omega
  change max (a j) 3 < a i
  omega

theorem binary_ternary {n : ℕ} (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i)
    (large : ∀ i,headIndex n < i → max (a (headIndex n)) 3 < a i)
    (wc : simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a)) :
    ¬3*((2*(fullHead a).count 2+(fullHead a).count 3+5)/6) <
      (fullHead a).count 2+(fullHead a).count 3 := by
  classical
  let B:=univ.filter (fun i => a i=2)
  let T:=univ.filter (fun i => a i=3)
  let L:=univ.filter (fun i => a i ≤ 3)
  have cb : (fullHead a).count 2=B.card := by
    simpa [List.count,B] using count_head a (fun x => x==2) (fun i hi => by
      have h:=large i hi; simp only [beq_eq_false_iff_ne]; omega)
  have ct : (fullHead a).count 3=T.card := by
    simpa [List.count,T] using count_head a (fun x => x==3) (fun i hi => by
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

theorem repeated {n : ℕ} (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (large : ∀ i,headIndex n < i → max (a (headIndex n)) 3 < a i)
    (q : ℕ) (mem : q∈fullHead a) (yes : WCPLiftCoverage.kills (fullHead a) q) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let d:=a (headIndex n)
  let xs:=fullHead a
  have hq : 2 ≤ q ∧ q ≤ d := by
    rcases List.mem_cons.mp mem with eq|other
    · subst q; exact ⟨lo _,le_rfl⟩
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp other
      exact ⟨lo _,mono (show i.castSucc.castSucc.castSucc ≤ headIndex n from i.isLt.le)⟩
  have beyond (i) (hi : headIndex n < i) : q < a i := hq.2.trans_lt ((le_max_left _ _).trans_lt (large i hi))
  have below : (xs.filter (· < q)).length=(univ.filter (fun i => a i < q)).card := by
    simpa [xs,List.countP_eq_length_filter] using count_head a (fun x => decide (x < q))
      (fun i hi => by simp [(beyond i hi).not_gt])
  have same : xs.count q=(univ.filter (fun i => a i=q)).card := by
    simpa [xs,List.count] using count_head a (fun x => x==q)
      (fun i hi => by simp [(beyond i hi).ne'])
  let k:=xs.count q
  let L:=(xs.filter (· < q)).length
  let T:=q*(q+1)/2
  let m:=(k+T-1)/T
  change decide ((L=0 ∧ q < k ∧ (q ≠ 2 ∨ k ≠ 4)) ∨ (0 < m ∧ q*(m+L) < k ∧ k ≤ T*m))=true at yes
  rcases of_decide_eq_true yes with ⟨low,many,exc⟩|⟨mp,many,room⟩
  · apply op1056_repeated_minimum_obstruction (n+3) q a hq.1 _ (same ▸ many) (same ▸ exc)
    intro i
    by_contra! bad
    have mem : i∈univ.filter (fun j => a j < q) := mem_filter.mpr ⟨mem_univ _,bad⟩
    have pos:=card_pos.mpr ⟨i,mem⟩
    change (xs.filter (· < q)).length=0 at low
    omega
  · apply op1056_mixed_repetition_budget_obstruction (n+3) q m a hq.1 (fun i => (lo i).trans' (by decide)) mp
    · simpa only [←below,←same] using many
    · rw [←same,Nat.choose_two_right]
      simpa [T,Nat.mul_comm,Nat.add_one_sub_one] using room

end WCPTwoLiftFinite

namespace WCPJetPeriod

noncomputable def loc (K : Type*) [Field K] [Fintype K] {t : ℕ} (i : Fin t) : K :=
  (Fintype.equivFin K).symm ⟨i.val%Fintype.card K,Nat.mod_lt _ Fintype.card_pos⟩

theorem index_injective (K : Type*) [Field K] [Fintype K] (t : ℕ) :
    Function.Injective (fun i : Fin t => (loc K i,i.val/Fintype.card K)) := by
  intro i k e
  have h1 := congrArg Fin.val ((Fintype.equivFin K).symm.injective (congrArg Prod.fst e))
  have h2 := congrArg Prod.snd e
  let Q := Fintype.card K
  change i.val%Q=k.val%Q at h1
  change i.val/Q=k.val/Q at h2
  apply Fin.ext
  calc i.val = i.val%Q+Q*(i.val/Q) := (Nat.mod_add_div _ _).symm
       _ = k.val%Q+Q*(k.val/Q) := by rw [h1,h2]
       _ = k.val := Nat.mod_add_div _ _

end WCPJetPeriod

theorem op1056_additive_subgroup_jet_lift_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1)) (K : Type*) [Field K] [Fintype K]
    (U : AddSubgroup K) [Fintype U] (loc : j.val+2 ≤ Fintype.card K)
    (embed : ∀ i,i < j → a i ≤ Fintype.card U) (first : Fintype.card U ≤ a j)
    (later : ∀ k,j < k → Fintype.card K^(k.val/Fintype.card K+1) ≤ a k) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  apply op1056_normalized_subgroup_jet_template t a j hj lo mono fail K U (WCPJetPeriod.loc K)
    (fun i => i.val/Fintype.card K) (WCPJetPeriod.index_injective K t) _ embed first
  · exact fun k hk => Or.inl (later k hk)
  · intro i hi
    exact Nat.div_eq_of_lt (by change i.val ≤ j.val at hi; omega)

namespace WCPJetPeriod

private theorem factor (r s : ℕ) (hs : 1 ≤ s) : r+s ≤ 2^r*s := by
  induction r with
  | zero => simp
  | succ r ih => rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n:=r)]

theorem geometric (j Q r : ℕ) (hj : 2 ≤ j) (hq : j+3 ≤ Q) (hr : r < j) :
    2*Q ≤ 2^(Q-j-1+r)*(j-r+1) := by
  have step (s : ℕ) (h : 2 ≤ s) : 2*(j+s+1) ≤ 2^s*(j+1) := by
    induction s,h using Nat.le_induction with
    | base => norm_num; omega
    | succ s hs ih => rw [pow_succ]; nlinarith
  have a := step (Q-j-1) (by omega)
  have b := factor r (j-r+1) (by omega)
  rw [show r+(j-r+1)=j+1 by omega] at b
  have c := Nat.mul_le_mul_left (2^(Q-j-1)) b
  rw [pow_add,mul_assoc]
  omega

private theorem near_geometric (j r : ℕ) (hj : 2 ≤ j) (hr : r < j) (pos : 0 < r) :
    2*(j+2) ≤ 2^(1+r)*(j-r+1) := by
  have h:=factor (r-1) (j-r+1) (by omega)
  rw [show r-1+(j-r+1)=j by omega] at h
  rw [show 1+r=(r-1+1)+1 by omega,pow_succ,pow_succ]
  nlinarith only [h,hj]

theorem cost (j Q D r m b : ℕ) (hj : 2 ≤ j) (hq : j+2 ≤ Q) (hD : Q ≤ D+1)
    (edge : Q=j+2 → r=0 → b*Q ≤ 2*D)
    (hb : if r < j then (j-r+1)*b ≤ 2*D else True) :
    (if r < j then b else Q)*Q^(m+1) ≤ 2^(Q*(m+1)+r-j-1)*D := by
  have base : (if r < j then b else Q)*Q ≤ 2^(Q-j-1+r)*D := by
    by_cases h : r < j
    · simp only [if_pos h] at hb ⊢
      by_cases close : Q=j+2 ∧ r=0
      · have bound:=edge close.1 close.2
        simpa [close.2,show Q-j-1=1 by omega,Nat.mul_comm] using bound
      have geometry : 2*Q ≤ 2^(Q-j-1+r)*(j-r+1) := by
        by_cases extra : j+3 ≤ Q
        · exact geometric j Q r hj extra h
        · have E : Q=j+2 := by omega
          simpa [E] using near_geometric j r hj h (by omega)
      have h1 := Nat.mul_le_mul_left b geometry
      have h2 := Nat.mul_le_mul_left (2^(Q-j-1+r)) hb
      nlinarith only [h1,h2]
    · simp only [if_neg h]
      have e : Q-1 ≤ Q-j-1+r := by omega
      have hs (s : ℕ) (h : 3 ≤ s) : 2*(s+1) ≤ 2^s := by
        induction s,h using Nat.le_induction with
        | base => decide
        | succ s hs ih => rw [pow_succ]; omega
      have hp := (hs (Q-1) (by omega)).trans (Nat.pow_le_pow_right (by decide) e)
      have le : 2*Q ≤ 2^(Q-j-1+r) := by omega
      have dl : Q ≤ 2*D := by omega
      have ml := Nat.mul_le_mul_left Q dl
      have mr := Nat.mul_le_mul_right D le
      nlinarith only [ml,mr]
  have pm : Q^m ≤ 2^(Q*m) := by rw [pow_mul]; exact Nat.pow_le_pow_left (Q.lt_two_pow_self.le) _
  have ex : Q*(m+1)+r-j-1=(Q-j-1+r)+Q*m := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [ex,pow_add (2:ℕ) (Q-j-1+r) (Q*m),pow_succ Q m]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul base pm

end WCPJetPeriod

theorem op1056_subgroup_prefix_through_recursive_tail (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (K : Type*) [Field K] [Fintype K] (U : AddSubgroup K) [Fintype U]
    (loc : j.val+2 ≤ Fintype.card K) (edge : j.val+3 ≤ Fintype.card K ∨ 3 ≤ a j) (room : Fintype.card K ≤ (∑ i∈Finset.Iio j,(a i-1))+a j)
    (embed : ∀ i,i < j → a i ≤ Fintype.card U) (first : Fintype.card U ≤ a j) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let Q:=Fintype.card K
  let D:=(∑ i∈Finset.Iio j,(a i-1))+(a j-1)
  have hq : j.val+2 ≤ Q := loc
  have hd : Q ≤ D+1 := by dsimp [D,Q]; have := lo j; omega
  apply op1056_normalized_subgroup_jet_template t a j hj lo mono fail K U (WCPJetPeriod.loc K)
    (fun i => i.val/Q) (WCPJetPeriod.index_injective K t) _ embed first
  · intro i hi
    have grow := op1056_recursive_tail_growth t a j tail i hi
    change 2^(i.val-j.val-1)*D+1 ≤ a i at grow
    by_cases small : i.val < Q
    · left
      rw [Nat.div_eq_of_lt small]
      simp only [Nat.zero_add,pow_one]
      have h := Nat.mul_le_mul_right D (Nat.one_le_two_pow (n:=i.val-j.val-1))
      simpa [Q] using (show Q ≤ a i by omega)
    let r:=i.val%Q
    let m:=i.val/Q
    have hr : r < Q := Nat.mod_lt _ (by omega)
    have mp : 0 < m := Nat.div_pos (by omega) (by omega)
    let z:=m-1
    have mz : m=z+1 := by dsimp [z]; omega
    have ie : i.val=Q*(z+1)+r := by rw [←mz]; exact (Nat.div_add_mod _ _).symm
    by_cases old : r < j.val
    · right
      let w : Fin t:=⟨r,by omega⟩
      have wj : w < j := old
      have seg : (j.val-r)*(a w-1)≤∑ l∈Finset.Iio j,(a l-1) := by
        calc (j.val-r)*(a w-1) = ∑ _∈Finset.Ico w j,(a w-1) := by simp [Fin.card_Ico,w]
             _ ≤ ∑ l∈Finset.Ico w j,(a l-1) := Finset.sum_le_sum (fun l hl => Nat.sub_le_sub_right (mono (Finset.mem_Ico.mp hl).1) _)
             _ ≤ _ := Finset.sum_le_sum_of_subset (fun l hl => Finset.mem_Iio.mpr (Finset.mem_Ico.mp hl).2)
      have seg' : (j.val-r+1)*(a w-1) ≤ D := by
        rw [Nat.add_mul,Nat.one_mul]
        exact Nat.add_le_add seg (Nat.sub_le_sub_right (mono wj.le) _)
      have double : a w ≤ 2*(a w-1) := by have := lo w; omega
      have ds := Nat.mul_le_mul_left (j.val-r+1) double
      have seg2 : (j.val-r+1)*a w ≤ 2*D := by nlinarith only [ds,seg']
      have base (E : Q=j.val+2) (R : r=0) : a w*Q ≤ 2*D := by
        have fd : 3 ≤ a j := edge.resolve_left (by change ¬j.val+3 ≤ Q; omega)
        rw [R,Nat.sub_zero] at seg'
        by_cases tw : a w=2
        · have count : j.val≤∑ i∈Finset.Iio j,(a i-1) := by
            calc j.val=∑ _∈Finset.Iio j,(1:ℕ) := by simp
                 _ ≤ _ := Finset.sum_le_sum (fun i _ => by have := lo i; omega)
          rw [tw,E]; dsimp [D]; omega
        · have aw : a w=(a w-1)+1 := by have := lo w; omega
          have almost : 2 ≤ a w-1 := by have := lo w; omega
          have room2:=Nat.mul_le_mul_left j.val almost
          rw [E,aw]
          nlinarith only [seg',room2,almost,hj]
      have h:=WCPJetPeriod.cost j.val Q D r z (a w) hj hq hd base (by simpa [old] using seg2)
      simp only [if_pos old] at h
      rw [←ie,←mz] at h
      refine ⟨w,wj,?_,by change a w*Q^m ≤ a i; omega⟩
      apply congrArg (Fintype.equivFin K).symm
      apply Fin.ext
      exact Nat.mod_eq_of_lt hr
    · left
      have h:=WCPJetPeriod.cost j.val Q D r z 0 hj hq hd (by simp) (by simp [old])
      simp only [if_neg old] at h
      rw [←ie,←mz,mul_comm] at h
      change Q^(m+1) ≤ a i
      rw [pow_succ]
      omega
  · intro i hi; exact Nat.div_eq_of_lt (by change i.val ≤ j.val at hi; omega)

namespace WCPJetField

theorem subgroup (p e v : ℕ) [Fact p.Prime] (ve : v ≤ e) (pos : e ≠ 0) :
    ∃ U : AddSubgroup (GaloisField p e), Nat.card U=p^v := by
  classical
  let K:=GaloisField p e
  have hv : v ≤ Module.finrank (ZMod p) K := by rw [GaloisField.finrank p pos]; exact ve
  obtain ⟨f,ind⟩:=exists_linearIndependent_of_le_finrank (R:=ZMod p) (M:=K) hv
  let T:=Submodule.span (ZMod p) (Set.range f)
  letI : Fintype T:=Fintype.ofFinite _
  refine ⟨T.toAddSubgroup,?_⟩
  change Nat.card T=p^v
  have dim : Module.finrank (ZMod p) T=v := by simpa [T] using finrank_span_eq_card ind
  rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K:=ZMod p),ZMod.card,dim]

end WCPJetField

theorem op1056_prime_power_subgroup_recursive_obstruction (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j≤∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (p e v : ℕ) (prime : p.Prime) (ve : v ≤ e) (pos : e ≠ 0)
    (loc : j.val+2 ≤ p^e) (edge : j.val+3 ≤ p^e ∨ 3 ≤ a j)
    (room : p^e ≤ (∑ i∈Finset.Iio j,(a i-1))+a j)
    (embed : ∀ i,i < j → a i ≤ p^v) (first : p^v ≤ a j) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  letI : Fact p.Prime:=⟨prime⟩
  let K:=GaloisField p e
  letI : Fintype K:=Fintype.ofFinite _
  obtain ⟨U,us⟩:=WCPJetField.subgroup p e v ve pos
  letI : Fintype U:=Fintype.ofFinite _
  have field : Fintype.card K=p^e := (Fintype.card_eq_nat_card).trans (GaloisField.card p e pos)
  rw [Nat.card_eq_fintype_card] at us
  exact op1056_subgroup_prefix_through_recursive_tail t a j hj lo mono fail tail K U
    (by rwa [field]) (by rwa [field]) (by rwa [field]) (by rwa [us]) (by rwa [us])

namespace WCPTwoLiftFinite
open WCPTwoLiftAssembly Finset

theorem pre_le_last {n : ℕ} (a : Fin (n+3) → ℕ) (mo : Monotone a) (i : Fin (n+3))
    (hi : i < headIndex n) : a i ≤ (List.ofFn (pre a)).getLast?.getD 0 := by
  have mem : a i∈List.ofFn (pre a) :=
    List.mem_ofFn.mpr ⟨⟨i.val,show i.val < n from hi⟩,rfl⟩
  have ord : (List.ofFn (pre a)).Pairwise (· ≤ ·) :=
    List.pairwise_ofFn.mpr (fun _ _ h => mo h.le)
  rw [List.getLast?_eq_getLast_of_ne_nil (List.ne_nil_of_mem mem)]
  exact ord.rel_getLast mem

theorem field_cases {n : ℕ} (hn : 4 ≤ n) (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i)
    (mono : Monotone a) (fail : a (headIndex n) ≤ ∑ i∈Iio (headIndex n),(a i-1))
    (tail : ∀ i,headIndex n < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (test : let xs:=List.ofFn (pre a); let d:=a (headIndex n); let B:=WCPLiftCoverage.budget xs
      let q:=B+d; let A:=xs.getLast?.getD 0
      (∃ p∈ordinaryPrimes,max A (n+3) ≤ p ∧ (p ≤ d ∨ 2*p ≤ q)) ∨
      (∃ p∈weightPrimes,d < p ∧ n+3 ≤ p ∧ mass d xs < p ∧ p ≤ q ∧ (B/d+1)*p ≤ 2*q-1) ∨
      (∃ s∈subfields,A ≤ s.2.1 ∧ s.2.1 ≤ d ∧ n+2 ≤ s.2.2 ∧
        (n+3 ≤ s.2.2 ∨ 3 ≤ d) ∧ s.2.2 ≤ q)) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  intro wc
  let j:=headIndex n
  let d:=a j
  let B:=WCPLiftCoverage.budget (List.ofFn (pre a))
  have jn : j.val=n := rfl
  have A (i : Fin (n+3)) (hi : i < j) := pre_le_last a mono i hi
  have Bs : B=∑ i∈Iio j,(a i-1) := budget_pre a
  have dl : 2 ≤ d := lo j
  have g : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) ((n+3)-j.val)) :=
    wc _ (by omega)
  rcases test with ⟨p,mem,enough,hp|room⟩|⟨p,mem,gt,length,massOK,room,twice⟩|⟨s,mem,hA,hd,len,edge,room⟩
  · letI : Fact p.Prime:=⟨ordinary_prime p mem⟩
    apply op1056_prime_power_prefix_through_recursive_tail _ a j lo mono (by omega) fail tail (ZMod p) _ _ _ g
    · rw [ZMod.card]; have h: n+3 ≤ p := (le_max_right _ _).trans enough; omega
    · intro i hi; rw [ZMod.card]; exact (A i hi).trans ((le_max_left _ _).trans enough)
    · rwa [ZMod.card]
  · have pr:=ordinary_prime p mem
    have length : n+3 ≤ p := (le_max_right _ _).trans enough
    apply op1056_unit_locator_prefix_obstruction _ a j p lo mono (by omega) pr.two_le
      (fun k hk ht => (pr.coprime_iff_not_dvd.mpr (fun dv => (Nat.le_of_dvd hk dv).not_gt (ht.trans_le length))).symm)
      (fun i hi => (A i hi).trans ((le_max_left _ _).trans enough)) fail _ g
    apply op1056_recursive_tail_tag_capacity _ a j tail
    change 2*p ≤ B+d at room
    change 2*p ≤ _+(d-1)+1
    omega
  · let c:=B/d+1
    have cap : B < c*d := by simpa only [c,Nat.mul_comm] using Nat.lt_mul_div_succ B (show 0 < d by omega)
    apply op1056_numeric_first_untagged_prefix_obstruction _ a j p c (weight_prime _ mem)
      (by omega) lo mono fail tail gt length (Bs ▸ cap) _ _ _ g
    · dsimp only
      intro i
      have h:=mass_bound d (pre a) i
      have rewriteCost (k : Fin n) : (pre a i-1)+(pre a k-1)+1-d=pre a i+pre a k-1-d := by
        have li:=lo i.castSucc.castSucc.castSucc; have lk:=lo k.castSucc.castSucc.castSucc
        dsimp [pre]; omega
      change (Ioi i).card+(∑ k∈Ioi i,((pre a i-1)+(pre a k-1)+1-d))+1 < p
      simp_rw [rewriteCost]
      change mass d (List.ofFn (pre a)) < p at massOK
      calc _ = (Ioi i).card+1+(∑ k∈Ioi i,(pre a i+pre a k-1-d)) := by ac_rfl
           _ < _ := h.trans_lt massOK
    · change p ≤ B+d at room
      change p ≤ _+(d-1)+1
      omega
    · change c*p ≤ 2*(B+d)-1 at twice
      change c*p ≤ 2*(_+(d-1))+1
      omega
  · obtain ⟨e,v,pr,ve,ep,U,Q⟩:=realize_sub s mem
    apply op1056_prime_power_subgroup_recursive_obstruction _ a j (by omega) lo mono fail tail
      s.1 e v pr ve ep _ _ _ _ _ g
    · rwa [Q,jn]
    · rwa [Q,jn]
    · rw [Q,←Bs]; exact room
    · intro i hi; rw [U]; exact (A i hi).trans hA
    · rwa [U]

end WCPTwoLiftFinite

namespace WCPDiagonalWitness
theorem prefix_distance_split {t n : ℕ} (hn : n ≤ t) {a : Fin t → ℕ}
    (x y : (i : Fin t) → Fin (a i)) :
    hammingDist x y =
      hammingDist (fun i : Fin n => x (i.castLE hn)) (fun i : Fin n => y (i.castLE hn)) +
      ((Finset.univ.filter (fun i : Fin t => n ≤ i.val)).filter (fun i => x i ≠ y i)).card := by
  classical
  let E : Fin n ↪ Fin t := ⟨Fin.castLE hn,fun _ _ e => Fin.ext (congrArg (fun z : Fin t => z.val) e)⟩
  let D := Finset.univ.filter (fun i => x i ≠ y i)
  let S := Finset.univ.filter (fun i : Fin t => n ≤ i.val)
  let T := Finset.univ.filter (fun i : Fin n => x (i.castLE hn) ≠ y (i.castLE hn))
  have split : D\S=T.map E := by
    ext i
    constructor
    · intro hi
      obtain ⟨hd,hs⟩ := Finset.mem_sdiff.mp hi
      have lt : i.val < n := by simpa [S] using hs
      exact Finset.mem_map.mpr ⟨⟨i.val,lt⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hd).2⟩,rfl⟩
    · intro hi
      obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2⟩,
        fun h => k.isLt.not_ge (Finset.mem_filter.mp h).2⟩
  have inter : D∩S=S.filter (fun i => x i ≠ y i) := by ext; simp [D,S]; tauto
  have H := Finset.card_inter_add_card_sdiff D S
  rw [inter,split,Finset.card_map] at H
  change D.card=T.card+(S.filter (fun i => x i ≠ y i)).card
  omega

theorem prefix_tail_card (n t : ℕ) (hn : n ≤ t) :
    (Finset.univ.filter (fun i : Fin t => n ≤ i.val)).card=t-n := by
  classical
  let E : Fin (t-n) ↪ Fin t := ⟨fun k => ⟨n+k.val,by have := k.isLt; omega⟩,
    fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have eq : Finset.univ.filter (fun i : Fin t => n ≤ i.val)=Finset.univ.map E := by
    ext i; constructor
    · intro hi
      have h := (Finset.mem_filter.mp hi).2
      exact Finset.mem_map.mpr ⟨⟨i.val-n,by have := i.isLt; omega⟩,Finset.mem_univ _,
        Fin.ext (by change n+(i.val-n)=i.val; omega)⟩
    · intro hi; obtain ⟨k,_,rfl⟩ := Finset.mem_map.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Nat.le_add_right _ _⟩
  simp [eq]

end WCPDiagonalWitness

open WCPDiagonalWitness in
theorem op1056_diagonal_lift_packing_witnesses {t n r k l : ℕ} (hn : n ≤ t) (a : Fin t → ℕ)
    (hr : 0 < r) (kl : k < l) (late : ∀ i : Fin t,n ≤ i.val → l ≤ a i)
    (C : Fin k → (i : Fin n) → Fin (a (i.castLE hn))) (D : Fin l → (i : Fin n) → Fin (a (i.castLE hn)))
    (sC : ∀ u v,u ≠ v → r < hammingDist (C u) (C v))
    (cover : ∀ x,∃ u,hammingDist x (C u) ≤ r) (sD : ∀ u v,u ≠ v → r < hammingDist (D u) (D v)) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let V:=(i : Fin n) → Fin (a (i.castLE hn))
  let W:=(i : Fin t) → Fin (a i)
  let A:=Finset.univ.filter (fun i : Fin t => n ≤ i.val)
  have cardA : A.card=t-n := prefix_tail_card _ _ hn
  have lift {m : ℕ} (bound : m ≤ l) (S : Fin m → V) :
      ∃ F : Fin m → W,(∀ u v,u ≠ v → hammingDist (F u) (F v)=hammingDist (S u) (S v)+(t-n)) ∧
      ∀ x u,hammingDist x (F u) ≤ hammingDist (fun i : Fin n => x (i.castLE hn)) (S u)+(t-n) := by
    let F (u : Fin m) (i : Fin t) : Fin (a i) :=
      if h : i.val < n then S u ⟨i.val,h⟩ else ⟨u.val,u.isLt.trans_le (bound.trans (late i (by omega)))⟩
    have pre (u : Fin m) : (fun i : Fin n => F u (i.castLE hn))=S u := by
      funext i; simp [F,Fin.val_castLE,i.isLt]
    refine ⟨F,?_,?_⟩
    · intro u v ne
      have eq : A.filter (fun i => F u i ≠ F v i)=A := by
        apply Finset.filter_true_of_mem
        intro i hi e
        have le : n ≤ i.val := (Finset.mem_filter.mp hi).2
        exact ne (Fin.ext (by simpa [F,Nat.not_lt_of_ge le] using congrArg Fin.val e))
      have h:=prefix_distance_split hn (F u) (F v)
      rw [pre,pre] at h
      change hammingDist (F u) (F v)=_+(A.filter _).card at h
      simpa [eq,cardA] using h
    · intro x u
      have h:=prefix_distance_split hn x (F u)
      rw [pre] at h
      have le:=Finset.card_le_card (Finset.filter_subset (fun i => x i ≠ F u i) A)
      rw [cardA] at le
      change hammingDist x (F u)=_+(A.filter _).card at h
      omega
  obtain ⟨U,us,uc⟩:=lift kl.le C
  obtain ⟨Z,zs,_⟩:=lift le_rfl D
  intro wc
  apply op1056_packing_larger_than_cover a kl U Z _ _ _ (wc (r+(t-n)) (by omega))
  · intro u v ne; rw [us _ _ ne]; exact Nat.add_lt_add_right (sC _ _ ne) _
  · intro x
    obtain ⟨u,hu⟩:=cover (fun i : Fin n => x (i.castLE hn))
    exact ⟨u,(uc x u).trans (Nat.add_le_add_right hu _)⟩
  · intro u v ne; rw [zs _ _ ne]; exact Nat.add_lt_add_right (sD _ _ ne) _

namespace WCPFiniteRows
open Finset

structure Certificate where
  sizes : Array ℕ
  radius : ℕ
  cover : Array (Array ℕ)
  pack : Array (Array ℕ)

abbrev digits (c : Certificate) (i : Fin c.sizes.size) := c.sizes[i]
abbrev Word (c : Certificate) := (i : Fin c.sizes.size) → Fin (digits c i)
def symbol (c : Certificate) (R : Array (Array ℕ)) (u : Fin R.size) (i : Fin c.sizes.size) :=
  R[u][i.val]?.getD 0

def legal (c : Certificate) (R : Array (Array ℕ)) : Prop :=
  ∀ u : Fin R.size,∀ i : Fin c.sizes.size,symbol c R u i < digits c i

def apart (c : Certificate) (R : Array (Array ℕ)) : Prop :=
  ∀ u v : Fin R.size,u≠v → c.radius <
    (univ.filter (fun i : Fin c.sizes.size => symbol c R u i ≠ symbol c R v i)).card

def dom (c : Certificate) : Prop :=
  ∀ x : Word c,∃ u : Fin c.cover.size,
    (univ.filter (fun i => (x i).val≠symbol c c.cover u i)).card ≤ c.radius

def valid (c : Certificate) : Prop :=
  0 < c.radius ∧ c.cover.size < c.pack.size ∧ legal c c.cover ∧ legal c c.pack ∧
  apart c c.cover ∧ apart c c.pack ∧ dom c

instance (c : Certificate) : Decidable (valid c) := by unfold valid legal apart dom; infer_instance

theorem sound (c : Certificate) (ok : valid c) {t : ℕ} (fit : c.sizes.size ≤ t)
    (a : Fin t → ℕ) (head : (fun i : Fin c.sizes.size => a (i.castLE fit))=digits c)
    (tail : ∀ i : Fin t,c.sizes.size ≤ i.val → c.pack.size ≤ a i) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  rcases ok with ⟨pos,kl,lc,ld,sc,sd,cov⟩
  let make (R : Array (Array ℕ)) (good : legal c R) (u : Fin R.size) (i : Fin c.sizes.size) :
      Fin (a (i.castLE fit)) := ⟨symbol c R u i,(congrFun head i).symm ▸ good u i⟩
  apply op1056_diagonal_lift_packing_witnesses fit a pos kl tail (make c.cover lc) (make c.pack ld)
  · intro u v ne
    simpa only [hammingDist,make,ne_eq,Fin.mk.injEq] using sc u v ne
  · intro x
    let z : Word c := fun i => ⟨(x i).val,(congrFun head i) ▸ (x i).isLt⟩
    obtain ⟨u,dist⟩:=cov z
    refine ⟨u,?_⟩
    simpa only [hammingDist,make,ne_eq,Fin.ext_iff,z] using dist
  · intro u v ne
    simpa only [hammingDist,make,ne_eq,Fin.mk.injEq] using sd u v ne

end WCPFiniteRows

namespace WCPFiniteRows
open Finset

def loadCertificate (c : Certificate) (m : ℕ) (load : Array ℕ) : Prop :=
  0 < c.radius ∧ c.cover.size < c.pack.size ∧ legal c c.cover ∧ legal c c.pack ∧
  apart c c.cover ∧ apart c c.pack ∧ c.radius + m + 1 = c.sizes.size ∧
  c.cover.size*m < ∑ i : Fin c.sizes.size,load[i.val]?.getD 0 ∧
  ∀ (i : Fin c.sizes.size) (s : Fin (digits c i)), load[i.val]?.getD 0 ≤
    (univ.filter (fun u : Fin c.cover.size => symbol c c.cover u i=s.val)).card

instance (c : Certificate) (m : ℕ) (load : Array ℕ) : Decidable (loadCertificate c m load) := by
  unfold loadCertificate legal apart
  infer_instance

theorem valid_of_load (c : Certificate) (m : ℕ) (load : Array ℕ)
    (ok : loadCertificate c m load) : valid c := by
  classical
  obtain ⟨rad,more,lc,ld,sc,sd,eq,total,lower⟩:=ok
  refine ⟨rad,more,lc,ld,sc,sd,?_⟩
  intro x
  let hits (u : Fin c.cover.size) := (univ.filter (fun i => symbol c c.cover u i=(x i).val)).card
  have swap : (∑ i,(univ.filter (fun u => symbol c c.cover u i=(x i).val)).card)=∑ u,hits u := by
    simp only [hits,card_filter]
    rw [sum_comm]
  have many : c.cover.size*m < ∑ u,hits u :=
    swap ▸ total.trans_le (sum_le_sum (fun i _ => lower i (x i)))
  obtain ⟨u,hu⟩ : ∃ u,m < hits u := by
    by_contra! h
    have le:=sum_le_sum (s:=(univ : Finset (Fin c.cover.size))) (fun u _ => h u)
    exact (not_le_of_gt many) (by simpa using le)
  refine ⟨u,?_⟩
  have sum:=card_filter_add_card_filter_not (s:=(univ : Finset (Fin c.sizes.size)))
    (fun i => symbol c c.cover u i=(x i).val)
  simp only [card_univ,Fintype.card_fin] at sum
  change (univ.filter (fun i => (x i).val ≠ symbol c c.cover u i)).card ≤ c.radius
  have sym : (univ.filter (fun i => (x i).val ≠ symbol c c.cover u i))=
      univ.filter (fun i => ¬symbol c c.cover u i=(x i).val) := by ext i; simp [eq_comm]
  rw [sym]
  dsimp [hits] at hu
  omega
end WCPFiniteRows

namespace WCPFiniteRows.Box

def c000 : Certificate := ⟨#[2,2,2,2,3],2,#[#[0,0,0,0,0],#[0,1,1,1,1],#[1,0,0,1,2],#[1,1,1,0,2]],#[#[0,0,0,0,0],#[0,0,1,1,1],#[0,1,0,1,2],#[1,0,1,0,2],#[1,1,0,0,1]]⟩

def c002 : Certificate := ⟨#[4,4,4,4,5,5],4,#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[1,0,1,2,2,2],#[2,2,2,0,3,3],#[3,3,3,3,4,4]],#[#[0,0,0,0,0,0],#[1,1,1,1,1,1],#[2,2,2,2,1,2],#[2,3,3,3,2,3],#[3,1,2,3,3,4],#[0,3,1,2,4,4]]⟩

def c003 : Certificate := ⟨#[3,4,4,4,5,5],4,#[#[0,0,0,0,0,0],#[1,0,1,1,1,1],#[2,1,0,1,2,2],#[2,2,2,2,3,3],#[1,3,3,3,4,4]],#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[1,2,2,2,0,2],#[1,3,3,3,2,0],#[2,0,1,2,3,3],#[2,1,0,3,4,4]]⟩

def c004 : Certificate := ⟨#[3,4,4,5,5,5],4,#[#[0,0,0,0,0,0],#[1,0,1,1,1,1],#[2,1,0,2,2,2],#[2,2,2,3,3,3],#[1,3,3,4,4,4]],#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[1,1,2,2,2,2],#[1,0,3,3,3,3],#[2,2,1,0,2,3],#[2,3,0,4,4,4]]⟩

def c006 : Certificate := ⟨#[3,3,4,5,5,5],4,#[#[0,0,0,0,0,0],#[1,1,0,1,1,1],#[2,2,1,2,2,2],#[0,1,2,3,3,3],#[2,0,3,4,4,4]],#[#[0,0,0,0,0,0],#[1,1,1,0,1,1],#[1,2,2,1,0,2],#[0,2,3,2,2,3],#[2,1,3,3,3,4],#[2,0,2,4,4,1]]⟩

def c007 : Certificate := ⟨#[3,3,5,5,5,5],4,#[#[0,0,0,0,0,0],#[1,1,1,1,1,1],#[2,2,2,2,2,2],#[1,2,3,3,3,3],#[2,1,4,4,4,4]],#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[1,2,0,1,2,2],#[2,2,2,2,0,1],#[1,1,3,3,3,3],#[2,0,4,4,4,4]]⟩

def c010 : Certificate := ⟨#[2,4,4,4,5,5],4,#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[1,2,2,2,2,2],#[1,3,3,3,3,3]],#[#[0,0,0,0,0,0],#[1,0,1,1,1,1],#[1,1,0,2,2,2],#[1,2,2,0,3,3],#[0,3,3,3,4,4]]⟩

def c011 : Certificate := ⟨#[2,4,4,5,5,5],4,#[#[0,0,0,0,0,0],#[1,0,1,1,1,1],#[1,1,0,2,2,2],#[1,2,2,3,3,3],#[0,3,3,4,4,4]],#[#[0,0,0,0,0,0],#[1,1,1,0,1,1],#[1,2,2,1,0,2],#[0,2,3,2,2,1],#[1,3,3,3,3,3],#[0,3,2,4,4,4]]⟩

def c012 : Certificate := ⟨#[2,4,5,5,5,5],4,#[#[0,0,0,0,0,0],#[1,0,1,1,1,1],#[1,1,2,2,2,2],#[1,2,3,3,3,3],#[0,3,4,4,4,4]],#[#[0,0,0,0,0,0],#[1,1,0,1,1,1],#[0,2,1,1,2,2],#[0,3,2,2,1,3],#[1,3,3,3,3,0],#[1,2,4,4,4,4]]⟩

def c015 : Certificate := ⟨#[2,3,5,5,5,5],4,#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[0,2,2,2,2,2],#[1,2,3,3,3,3],#[1,1,4,4,4,4]],#[#[0,0,0,0,0,0],#[0,1,1,1,1,1],#[0,2,2,2,2,2],#[1,2,0,1,3,3],#[1,1,3,3,0,2],#[1,0,4,4,4,4]]⟩

def c020 : Certificate := ⟨#[2,2,5,5,5,5],3,#[#[1,0,3,2,2,1],#[1,1,1,0,3,2],#[0,1,2,1,1,0],#[0,0,0,1,4,2],#[1,1,4,3,4,3],#[0,0,2,4,0,3],#[0,0,3,0,3,4],#[1,0,4,4,1,0],#[1,1,0,2,0,4],#[0,1,1,3,2,1]],#[#[1,0,4,1,4,4],#[0,1,2,1,3,3],#[1,1,0,0,2,3],#[0,0,3,3,2,1],#[0,1,3,4,1,0],#[0,0,1,2,3,0],#[1,0,2,0,0,0],#[0,1,1,0,4,4],#[1,1,4,3,0,2],#[0,0,0,4,0,2],#[1,0,0,2,1,1]]⟩

def c021 : Certificate := ⟨#[2,2,3,4,5,5],3,#[#[1,0,0,2,0,2],#[0,1,1,3,1,2],#[1,1,0,3,3,0],#[0,0,1,0,0,3],#[0,0,0,1,1,1],#[1,1,1,0,2,1],#[0,1,2,2,2,4],#[1,0,2,1,4,0]],#[#[1,0,2,0,3,0],#[1,0,0,2,1,3],#[1,1,1,1,0,3],#[0,1,0,3,3,2],#[0,0,0,0,2,4],#[1,1,2,3,2,1],#[0,1,1,0,1,0],#[0,0,2,2,0,1],#[0,0,1,1,4,2]]⟩

def c059 : Certificate := ⟨#[3,3,3,4,4,5,5],5,#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[1,0,1,2,2,2,2],#[2,2,2,3,3,3,3]],#[#[0,0,0,0,0,0,0],#[1,1,1,0,1,1,1],#[1,2,2,1,0,2,2],#[0,1,2,2,2,3,3],#[2,0,1,3,3,4,4]]⟩

def c060 : Certificate := ⟨#[2,3,4,4,4,5,5],5,#[#[0,0,0,0,0,0,0],#[1,1,1,1,1,1,1],#[1,2,2,2,2,2,2],#[0,2,3,3,3,3,3]],#[#[0,0,0,0,0,0,0],#[1,1,0,1,1,1,1],#[1,2,1,0,2,2,2],#[0,2,2,2,1,3,3],#[0,1,3,3,3,4,4]]⟩

def c061 : Certificate := ⟨#[2,3,3,4,4,5,5],5,#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[1,0,1,2,2,2,2],#[1,2,2,3,3,3,3]],#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[0,2,2,2,2,2,2],#[1,1,2,0,3,3,3],#[1,2,1,3,0,4,4]]⟩

def c062 : Certificate := ⟨#[2,3,3,4,5,5,5],5,#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[1,0,1,2,2,2,2],#[1,2,2,3,3,3,3]],#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[0,2,2,2,2,2,2],#[1,1,2,0,3,3,3],#[1,2,1,3,4,4,4]]⟩

def c063 : Certificate := ⟨#[2,2,4,4,4,5,5],4,#[#[0,0,0,0,0,0,0],#[1,1,1,0,0,1,1],#[1,0,0,1,1,2,1],#[0,1,2,2,2,3,2],#[1,0,3,3,3,4,3],#[0,1,1,1,1,0,4]],#[#[0,0,0,0,0,0,0],#[0,0,1,1,1,1,1],#[0,0,2,2,2,2,2],#[1,1,2,3,3,2,3],#[0,0,3,3,3,3,4],#[1,1,1,2,2,4,0],#[1,1,3,0,0,3,1]]⟩

def c064 : Certificate := ⟨#[2,2,4,4,5,5,5],4,#[#[0,0,0,0,0,0,0],#[1,0,1,0,1,1,1],#[1,0,2,1,2,2,2],#[1,1,2,2,1,0,3],#[1,1,3,1,3,3,4],#[0,1,1,2,0,2,2],#[0,1,0,3,4,3,1],#[0,0,3,3,2,4,4]],#[#[0,0,0,0,0,0,0],#[1,1,1,1,1,1,1],#[1,1,2,2,2,2,2],#[0,1,1,3,0,2,3],#[0,0,1,2,1,3,4],#[1,0,2,0,3,3,3],#[1,0,3,1,2,4,4],#[0,0,3,3,3,1,1],#[0,1,0,1,4,4,2]]⟩

def c066 : Certificate := ⟨#[2,2,3,4,5,5,5],4,#[#[0,0,0,0,0,0,0],#[0,0,1,1,1,1,1],#[1,0,0,2,1,2,2],#[1,0,2,3,2,3,0],#[1,1,1,0,0,4,3],#[0,1,0,2,3,1,4],#[0,1,2,3,4,0,1]],#[#[0,0,0,0,0,0,0],#[0,1,0,1,1,1,1],#[1,1,0,2,0,2,2],#[1,1,1,0,2,3,3],#[0,0,1,1,2,4,4],#[1,0,1,2,3,1,1],#[0,0,2,3,1,3,3],#[1,1,2,3,4,4,4]]⟩

def c067 : Certificate := ⟨#[2,2,3,5,5,5,5],4,#[#[0,0,0,0,0,0,0],#[0,1,0,1,1,1,1],#[1,0,1,2,2,1,0],#[0,1,1,3,3,2,2],#[1,1,2,2,1,3,3],#[1,1,1,1,4,0,4],#[1,0,0,4,3,4,1],#[0,0,2,4,2,2,3]],#[#[0,0,0,0,0,0,0],#[1,1,0,1,1,1,1],#[0,1,0,2,2,2,2],#[0,0,1,1,1,2,3],#[0,1,1,3,3,1,0],#[1,0,1,0,4,3,4],#[0,0,2,3,2,3,1],#[1,1,2,2,0,4,4],#[1,0,2,4,3,0,2]]⟩

def c069 : Certificate := ⟨#[2,2,2,2,4,5,5],4,#[#[0,0,0,0,0,0,0],#[0,0,1,1,1,1,1],#[1,1,0,0,2,2,2],#[1,1,1,1,3,3,3]],#[#[0,0,0,0,0,0,0],#[1,1,1,1,0,1,1],#[0,0,1,1,1,2,2],#[0,1,0,1,2,3,3],#[1,0,1,0,3,4,4]]⟩

def c071 : Certificate := ⟨#[2,2,2,2,3,5,5],4,#[#[0,0,0,0,0,0,0],#[0,1,1,1,1,1,1],#[1,0,0,1,2,2,2],#[1,1,1,0,2,3,3]],#[#[0,0,0,0,0,0,0],#[0,0,1,1,1,1,1],#[0,1,0,1,2,2,2],#[1,0,1,0,2,3,3],#[1,1,0,0,1,4,4]]⟩

def c101 : Certificate := ⟨#[2,2,2,2,3,3,4,4],4,#[#[0,0,1,1,0,1,2,2],#[0,1,1,0,2,1,0,3],#[1,0,1,0,1,1,3,0],#[1,1,0,0,1,0,0,1],#[0,1,0,1,1,2,2,0],#[1,0,0,1,0,2,1,1],#[0,0,0,0,2,0,1,2],#[1,1,1,1,0,0,3,3]],#[#[0,0,0,0,2,2,1,1],#[1,1,1,0,2,2,3,0],#[0,0,1,1,1,2,0,3],#[0,1,0,0,1,0,2,2],#[0,0,0,1,0,1,3,2],#[1,0,0,1,2,0,0,0],#[1,0,1,0,1,1,2,1],#[1,1,0,0,0,1,0,3],#[0,1,1,1,0,0,1,0]]⟩

def c102 : Certificate := ⟨#[2,3,3,3,3,3,5,5],5,#[#[0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1],#[0,2,2,2,2,2,2,2],#[1,0,1,1,2,2,0,3],#[1,2,0,0,1,1,3,2],#[1,1,2,2,0,0,4,4]],#[#[0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1],#[0,1,0,1,2,2,2,2],#[0,1,2,2,0,1,3,3],#[1,2,0,2,2,0,3,4],#[1,2,1,0,0,1,4,2],#[1,2,2,1,1,2,0,0]]⟩

def c103 : Certificate := ⟨#[2,2,3,3,3,4,5,5],5,#[#[0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,0,1],#[0,0,1,1,2,2,1,2],#[0,0,2,2,1,3,2,3],#[1,1,0,0,2,3,3,4],#[1,1,2,2,0,2,4,0]],#[#[0,0,0,0,0,0,0,0],#[1,1,1,1,1,0,1,1],#[0,1,0,1,2,1,2,2],#[1,0,2,2,0,1,1,2],#[0,1,1,2,0,2,3,3],#[0,0,2,1,1,2,4,4],#[1,1,2,0,2,3,3,0]]⟩

def c104 : Certificate := ⟨#[2,2,3,3,3,5,5,5],5,#[#[0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1],#[1,1,1,1,2,2,2,2],#[0,0,2,2,2,2,3,3],#[1,1,2,2,0,3,1,1],#[1,1,0,0,1,4,4,4]],#[#[0,0,0,0,0,0,0,0],#[1,1,0,1,1,0,1,1],#[0,1,1,0,1,1,2,2],#[1,0,2,0,2,2,2,3],#[0,0,1,2,2,3,1,1],#[1,1,1,2,0,4,3,0],#[0,1,2,1,0,3,4,4]]⟩

def c107 : Certificate := ⟨#[2,2,2,2,4,5,5,5],5,#[#[0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1],#[1,1,0,0,2,2,2,2],#[1,1,1,1,3,3,3,3]],#[#[0,0,0,0,0,0,0,0],#[1,1,1,1,0,1,1,1],#[0,0,1,1,1,2,2,2],#[0,1,0,1,2,3,3,3],#[1,0,1,0,3,4,4,4]]⟩

def c108 : Certificate := ⟨#[2,2,2,2,5,5,5,5],5,#[#[0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1],#[1,1,1,1,2,2,2,2],#[1,1,0,0,3,3,3,3],#[0,1,0,1,4,4,4,4]],#[#[0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1],#[0,0,1,1,2,2,2,2],#[1,1,0,0,2,2,3,3],#[0,1,0,1,3,3,4,4],#[1,0,1,0,4,4,4,4]]⟩

def c133 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3],5,#[#[0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2],#[1,1,1,0,2,2,0,0,2]],#[#[0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2],#[0,1,1,1,1,2,2,0,0],#[1,1,1,0,2,1,2,1,1]]⟩

def c134 : Certificate := ⟨#[2,2,2,2,3,4,4,5,5],6,#[#[0,0,0,0,0,0,0,0,0],#[0,1,1,1,1,1,1,1,1],#[1,0,0,1,2,2,2,2,2],#[1,1,1,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1],#[0,1,0,1,2,2,2,2,2],#[1,0,1,0,2,2,3,3,3],#[1,1,0,0,1,3,1,4,4]]⟩

def c135 : Certificate := ⟨#[2,2,2,2,3,3,4,5,5],5,#[#[0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1],#[1,1,0,1,2,2,2,1,2],#[1,1,1,1,0,0,3,2,3],#[1,1,0,0,1,1,3,3,1],#[0,0,1,0,2,2,2,4,4]],#[#[0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,0,1,1],#[0,1,1,1,0,0,1,2,2],#[1,0,0,1,0,2,1,1,3],#[1,0,1,0,2,0,2,3,1],#[1,1,0,0,1,2,2,2,0],#[0,0,0,1,2,1,3,4,4]]⟩

def c136 : Certificate := ⟨#[2,2,2,2,3,3,5,5,5],6,#[#[0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1],#[0,0,1,1,2,2,2,2,2],#[1,1,0,0,2,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0],#[1,1,1,1,0,0,1,1,1],#[0,0,1,1,1,1,2,2,2],#[1,1,0,0,1,1,3,3,3],#[0,1,0,1,2,2,4,4,4]]⟩

def c138 : Certificate := ⟨#[2,2,2,2,3,4,4,4,5,5],6,#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,0,1,1,1,1,1],#[1,1,0,1,1,0,0,2,2,2],#[0,0,1,0,1,2,2,2,3,3],#[1,1,1,1,2,2,2,1,0,0],#[1,1,0,0,2,3,3,3,4,4]],#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,0,1],#[0,0,0,1,2,2,2,2,1,2],#[1,1,1,1,2,0,0,3,2,0],#[0,0,1,0,2,3,3,3,3,3],#[1,1,1,0,1,2,2,0,4,4],#[1,1,0,1,0,3,3,1,4,3]]⟩

def c139 : Certificate := ⟨#[2,2,2,2,3,3,4,4,5,5],6,#[#[0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,0,0,1,1,1,1],#[0,1,1,1,1,1,0,2,2,2],#[1,0,0,0,1,1,2,3,3,3],#[1,0,0,1,2,2,3,0,1,4],#[0,1,1,0,2,2,2,3,4,0]],#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1],#[1,1,1,1,0,1,2,2,2,2],#[1,1,0,1,1,0,3,3,0,1],#[0,1,1,0,2,2,1,2,3,3],#[1,1,0,0,2,1,0,1,1,4],#[1,0,0,1,2,2,2,0,4,3]]⟩

def c140 : Certificate := ⟨#[2,2,2,2,3,3,4,5,5,5],6,#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1],#[1,1,1,1,1,1,2,0,0,2],#[0,0,1,1,2,2,3,2,2,0],#[1,1,1,0,0,2,3,3,3,3],#[1,1,0,0,2,0,2,4,4,4]],#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,0,1,1,1],#[0,1,1,1,0,0,1,2,2,2],#[1,1,0,1,2,2,1,0,3,3],#[1,0,1,1,0,2,2,3,0,4],#[1,1,0,0,1,0,2,4,1,4],#[1,1,1,0,2,1,3,2,4,1]]⟩

def c141 : Certificate := ⟨#[2,2,2,2,3,3,4,4,5,6],6,#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,0,1],#[1,1,0,0,0,2,1,2,1,2],#[1,1,1,1,2,1,2,0,2,3],#[1,1,0,1,1,0,3,3,3,4],#[0,0,1,0,2,2,3,2,4,5]],#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,0,1],#[1,1,1,1,1,2,0,2,1,2],#[0,1,0,0,2,1,2,1,1,3],#[0,1,1,1,2,0,3,3,2,0],#[1,0,0,1,2,1,3,0,3,4],#[1,0,1,0,0,2,1,3,4,5]]⟩

def c142 : Certificate := ⟨#[2,2,2,2,3,3,4,4,6,6],6,#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1],#[1,1,0,0,1,1,2,2,2,2],#[1,1,1,1,2,2,0,0,3,3],#[1,1,0,1,0,0,3,3,4,4],#[0,0,1,0,2,2,2,2,5,5]],#[#[0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,0,1,1,1,1,1],#[1,1,0,1,1,1,0,1,2,2],#[0,0,0,1,2,2,2,2,3,3],#[1,1,1,0,2,2,2,0,2,4],#[0,0,1,0,1,2,3,3,4,5],#[1,1,1,1,0,0,3,2,5,0]]⟩

def c143 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,5],7,#[#[0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3],#[1,1,1,0,2,1,2,1,1,4,4]]⟩

def c144 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,6],7,#[#[0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3],#[1,1,1,0,2,1,2,1,1,4,4]]⟩

def c145 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,6,6],7,#[#[0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3],#[1,1,1,0,2,1,2,1,1,4,4]]⟩

def c146 : Certificate := ⟨#[2,2,3,3,3,3,4,4,4,4,6,6],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,1,1,2,2,2,2,2,2,2,2],#[1,1,2,2,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,0,0,1,1,1,1,1,1,1,1],#[0,0,1,1,1,1,2,2,2,2,2,2],#[1,1,2,2,0,0,2,2,3,3,3,3],#[0,0,2,2,2,2,3,3,1,1,4,4]]⟩

def c147 : Certificate := ⟨#[2,2,2,2,4,4,4,4,4,4,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,0,2,2,2,2,2,2,2,2],#[1,1,1,1,3,3,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,0,2,2,2,2,2,2,2,2],#[0,1,1,1,0,0,1,3,3,3,3,3],#[1,1,1,1,3,3,3,0,0,0,4,4]]⟩

def c148 : Certificate := ⟨#[2,2,2,2,3,4,4,4,4,4,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1,1,1],#[1,1,0,0,2,2,2,2,2,2,2,2],#[1,1,1,1,2,3,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,2,0,0,0,2,2,2,2],#[0,0,1,0,2,2,2,2,2,3,3,3],#[1,1,0,0,1,3,3,3,3,2,4,4]]⟩

def c149 : Certificate := ⟨#[2,2,2,2,3,4,4,4,4,5,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1,1,1],#[1,1,0,0,2,2,2,2,2,2,2,2],#[1,1,1,1,2,3,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1,1,1],#[1,1,0,1,2,0,0,2,2,2,2,2],#[0,0,1,0,2,2,2,2,2,3,3,3],#[1,1,1,0,1,3,3,3,3,4,4,4]]⟩

def c150 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,4,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,0,1,1,1,1,1,1,1],#[0,1,0,0,1,2,2,2,2,2,2,2],#[1,1,1,1,2,1,0,0,0,3,3,3],#[1,0,1,1,1,2,3,3,3,0,4,4]]⟩

def c151 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,5,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,0,0,2,2,2,2],#[0,1,1,1,2,2,2,2,3,3,3,3],#[1,1,1,0,0,0,3,3,3,4,4,4]]⟩

def c152 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,6,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,0,0,2,2,2,2],#[0,1,1,1,2,2,2,2,3,3,3,3],#[1,1,1,0,0,0,3,3,3,4,4,4]]⟩

def c153 : Certificate := ⟨#[2,2,2,2,3,3,4,4,5,5,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,0,0,1,1,1,1,1,1],#[0,1,1,1,1,1,0,2,2,2,2,2],#[1,0,0,0,1,1,2,3,3,3,3,3],#[1,0,0,1,2,2,3,0,1,4,4,4],#[0,1,1,0,2,2,2,3,4,0,5,5]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,0,1,1,1,0,1,1,1],#[1,0,0,1,1,1,1,2,1,2,0,2],#[1,0,1,0,2,1,2,1,2,3,2,3],#[0,0,0,1,2,2,2,3,3,4,3,4],#[1,1,1,1,2,0,3,0,4,0,4,5],#[1,1,1,0,1,2,0,2,3,1,5,4]]⟩

def c154 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4]]⟩

def c155 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c156 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,6,6,6],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c157 : Certificate := ⟨#[2,2,2,2,3,4,4,4,4,4,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,1,1,1],#[1,1,0,0,2,2,2,2,2,2,2,2],#[1,1,1,1,2,3,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,2,0,0,0,2,2,2,2],#[0,0,1,0,2,2,2,2,2,3,3,3],#[1,1,0,0,1,3,3,3,3,2,4,4]]⟩

def c158 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,4,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,0,1,1,1,1,1,1,1],#[0,1,0,0,1,2,2,2,2,2,2,2],#[1,1,1,1,2,1,0,0,0,3,3,3],#[1,0,1,1,1,2,3,3,3,0,4,4]]⟩

def c159 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,4,7,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,0,1,1,1,1,1,1,1],#[0,1,0,0,1,2,2,2,2,2,2,2],#[1,1,1,1,2,1,0,0,0,3,3,3],#[1,0,1,1,1,2,3,3,3,0,4,4]]⟩

def c160 : Certificate := ⟨#[2,2,2,2,3,3,4,4,4,5,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,1,1,1,0,0,2,2,2,2,2,2],#[1,0,0,0,2,2,3,3,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,1,1,0,0,2,2,2,2],#[0,1,1,1,2,2,2,2,3,3,3,3],#[1,1,1,0,0,0,3,3,3,4,4,4]]⟩

def c161 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4]]⟩

def c162 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,7,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4]]⟩

def c163 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c164 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,7,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c165 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,6,6,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c166 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,6,7,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c167 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,7,7,7],8,#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4]]⟩

def c168 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,4,6,6],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,0,0,1,1,1,1,1,1,1],#[0,0,1,1,1,1,0,2,2,2,2,2,2],#[1,1,0,1,2,2,2,0,1,0,3,3,3],#[1,1,0,0,1,1,1,2,0,3,1,4,4]]⟩

def c169 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,5,6,6],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4,4]]⟩

def c170 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,6,6,6],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4,4]]⟩

def c171 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,5,5,6,6],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,0,1,1,1,1,1,1,1,1,1,1],#[1,1,1,1,0,0,1,2,2,2,2,2,2],#[0,1,1,1,1,2,2,0,0,3,3,3,3],#[1,1,1,0,2,1,2,1,1,4,4,4,4]]⟩

def c172 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,4,6,7],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,0,0,1,1,1,1,1,1,1],#[0,0,1,1,1,1,0,2,2,2,2,2,2],#[1,1,0,1,2,2,2,0,1,0,3,3,3],#[1,1,0,0,1,1,1,2,0,3,1,4,4]]⟩

def c173 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,4,7,7],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,1,1,1,0,0,1,1,1,1,1,1,1],#[0,0,1,1,1,1,0,2,2,2,2,2,2],#[1,1,0,1,2,2,2,0,1,0,3,3,3],#[1,1,0,0,1,1,1,2,0,3,1,4,4]]⟩

def c174 : Certificate := ⟨#[2,2,2,2,3,3,3,3,3,4,5,6,7],9,#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[1,1,1,1,1,1,1,1,1,1,1,1,1],#[0,0,0,1,1,1,2,2,2,2,2,2,2],#[1,1,1,0,2,2,0,0,2,3,3,3,3]],#[#[0,0,0,0,0,0,0,0,0,0,0,0,0],#[0,0,1,1,1,1,1,1,1,0,1,1,1],#[1,1,1,1,0,0,0,2,2,1,2,2,2],#[0,0,0,1,2,2,2,2,2,2,3,3,3],#[1,1,0,0,1,2,2,1,1,3,4,4,4]]⟩

def records : List Certificate := [c000,c002,c003,c004,c006,c007,c010,c011,c012,c015,c020,c021,c059,c060,c061,c062,c063,c064,c066,c067,c069,c071,c101,c102,c103,c104,c107,c108,c133,c134,c135,c136,c138,c139,c140,c141,c142,c143,c144,c145,c146,c147,c148,c149,c150,c151,c152,c153,c154,c155,c156,c157,c158,c159,c160,c161,c162,c163,c164,c165,c166,c167,c168,c169,c170,c171,c172,c173,c174]
end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok000 : valid c000 := by
  apply valid_of_load c000 2 #[2,2,2,2,1]
  decide +kernel

theorem ok002 : valid c002 := by
  apply valid_of_load c002 1 #[1,1,1,1,1,1]
  decide +kernel

theorem ok003 : valid c003 := by
  apply valid_of_load c003 1 #[1,1,1,1,1,1]
  decide +kernel

theorem ok004 : valid c004 := by
  apply valid_of_load c004 1 #[1,1,1,1,1,1]
  decide +kernel

theorem ok006 : valid c006 := by
  apply valid_of_load c006 1 #[1,1,1,1,1,1]
  decide +kernel

theorem ok007 : valid c007 := by
  apply valid_of_load c007 1 #[1,1,1,1,1,1]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows
open Finset

inductive CoverTree where
  | leaf (mask : ℕ)
  | split (column : ℕ) (children : List CoverTree)

def selected (c : Certificate) (mask : ℕ) : Finset (Fin c.cover.size) :=
  univ.filter (fun u => mask.testBit u.val)

def matchCount (c : Certificate) (mask : ℕ) (i : Fin c.sizes.size) (s : ℕ) : ℕ :=
  ((selected c mask).filter (fun u => symbol c c.cover u i=s)).card

def cellLoad (c : Certificate) (mask : ℕ) (fixed : ℕ → Option ℕ) (i : Fin c.sizes.size) : ℕ :=
  match fixed i.val with
  | some s => matchCount c mask i s
  | none => ((List.range (digits c i)).map (matchCount c mask i)).foldr min c.cover.size

def setDigit (fixed : ℕ → Option ℕ) (i s j : ℕ) : Option ℕ :=
  if j=i then some s else fixed j

def audit (c : Certificate) : ℕ → CoverTree → (ℕ → Option ℕ) → Bool
  | 0, _, _ => false
  | _+1, .leaf mask, fixed => decide
      ((selected c mask).card * (c.sizes.size-1-c.radius) < ∑ i,cellLoad c mask fixed i)
  | fuel+1, .split i children, fixed =>
      if hi : i < c.sizes.size then
        (List.range (digits c ⟨i,hi⟩)).all (fun s =>
          match children[s]? with
          | some child => audit c fuel child (setDigit fixed i s)
          | none => false)
      else false

private theorem fold_min_le (v z : ℕ) (xs : List ℕ) (mem : v∈xs) : xs.foldr min z ≤ v := by
  induction xs with
  | nil => simp at mem
  | cons a xs ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih tail)

private theorem cell_sound (c : Certificate) (mask : ℕ) (fixed : ℕ → Option ℕ)
    (x : Word c) (agree : ∀ i : Fin c.sizes.size,∀ s, fixed i.val=some s → (x i).val=s)
    (ok : (selected c mask).card * (c.sizes.size-1-c.radius) < ∑ i,cellLoad c mask fixed i) :
    ∃ u : Fin c.cover.size,(univ.filter (fun i => (x i).val ≠ symbol c c.cover u i)).card ≤ c.radius := by
  classical
  let S:=selected c mask
  let hit (u : Fin c.cover.size) := (univ.filter (fun i => symbol c c.cover u i=(x i).val)).card
  have lower (i : Fin c.sizes.size) : cellLoad c mask fixed i ≤ matchCount c mask i (x i).val := by
    cases h : fixed i.val with
    | none =>
      simp only [cellLoad,h]
      apply fold_min_le
      exact List.mem_map.mpr ⟨_,List.mem_range.mpr (x i).isLt,rfl⟩
    | some s => simp [cellLoad,h,agree i s h]
  have swap : (∑ i,matchCount c mask i (x i).val)=∑ u∈S,hit u := by
    unfold matchCount
    simp only [hit,card_filter]
    rw [sum_comm]
  have enough : S.card*(c.sizes.size-1-c.radius) < ∑ u∈S,hit u := by
    rw [←swap]
    exact ok.trans_le (sum_le_sum (fun i _ => lower i))
  obtain ⟨u,_,hu⟩ : ∃ u∈S,c.sizes.size-1-c.radius < hit u := by
    by_contra! no
    have H:=sum_le_sum (s:=S) (fun u hu => no u hu)
    exact (not_le_of_gt enough) (by simpa using H)
  refine ⟨u,?_⟩
  have total:=card_filter_add_card_filter_not (s:=(univ : Finset (Fin c.sizes.size)))
    (fun i => symbol c c.cover u i=(x i).val)
  simp only [card_univ,Fintype.card_fin] at total
  have perm : (univ.filter (fun i => (x i).val ≠ symbol c c.cover u i))=
      univ.filter (fun i => ¬symbol c c.cover u i=(x i).val) := by
    ext i
    simp [eq_comm]
  rw [perm]
  dsimp [hit] at hu
  omega

private theorem audit_sound (c : Certificate) (x : Word c) (fuel : ℕ) (tree : CoverTree)
    (fixed : ℕ → Option ℕ)
    (agree : ∀ i : Fin c.sizes.size,∀ s, fixed i.val=some s → (x i).val=s)
    (ok : audit c fuel tree fixed=true) :
    ∃ u : Fin c.cover.size,(univ.filter (fun i => (x i).val ≠ symbol c c.cover u i)).card ≤ c.radius := by
  induction fuel generalizing tree fixed with
  | zero => simp [audit] at ok
  | succ fuel ih =>
    cases tree with
    | leaf mask => exact cell_sound c mask fixed x agree (of_decide_eq_true ok)
    | split i children =>
      by_cases hi : i < c.sizes.size
      · let j : Fin c.sizes.size:=⟨i,hi⟩
        let s:=(x j).val
        simp only [audit,dif_pos hi,List.all_eq_true] at ok
        have step:=ok s (List.mem_range.mpr (x j).isLt)
        cases pick : children[s]? with
        | none => simp [pick] at step
        | some child =>
          rw [pick] at step
          apply ih child (setDigit fixed i s) _ step
          intro k v h
          by_cases atI : k.val=i
          · have eq : k=j := Fin.ext atI
            subst k
            simpa [setDigit,j,s] using h
          · exact agree k v (by simpa [setDigit,atI] using h)
      · simp [audit,hi] at ok

theorem valid_of_tree (c : Certificate) (fuel : ℕ) (tree : CoverTree)
    (base : 0 < c.radius ∧ c.cover.size < c.pack.size ∧ legal c c.cover ∧ legal c c.pack ∧
      apart c c.cover ∧ apart c c.pack)
    (ok : audit c fuel tree (fun _ => none)=true) : valid c := by
  obtain ⟨a,b,d,e,f,g⟩:=base
  exact ⟨a,b,d,e,f,g, fun x => audit_sound c x fuel tree (fun _ => none) (by simp) ok⟩

end WCPFiniteRows

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok010 : valid c010 := by
  apply valid_of_load c010 1 #[2,1,1,1,0,0]
  decide +kernel

theorem ok011 : valid c011 := by
  apply valid_of_load c011 1 #[2,1,1,1,1,1]
  decide +kernel

theorem ok012 : valid c012 := by
  apply valid_of_load c012 1 #[2,1,1,1,1,1]
  decide +kernel

theorem ok015 : valid c015 := by
  apply valid_of_load c015 1 #[2,1,1,1,1,1]
  decide +kernel

def tree020 : CoverTree := .split 0 [.split 1 [.leaf 744,.split 4 [.leaf 806,.leaf 4,.leaf 512,.split 2 [.leaf 806,.leaf 2,.leaf 4,.leaf 64,.leaf 598],.leaf 604]],.split 1 [.split 4 [.leaf 419,.leaf 128,.leaf 1,.split 2 [.leaf 217,.leaf 2,.leaf 227,.leaf 1,.leaf 128],.leaf 217],.leaf 279]]

theorem ok020 : valid c020 := by
  apply valid_of_tree c020 9 tree020
  · unfold legal apart
    decide +kernel
  · decide +kernel

def tree021 : CoverTree := .split 0 [.split 5 [.leaf 222,.leaf 90,.leaf 90,.leaf 90,.leaf 90],.split 4 [.leaf 165,.split 2 [.leaf 5,.leaf 51,.split 1 [.leaf 128,.leaf 226]],.leaf 165,.leaf 165,.leaf 165]]

theorem ok021 : valid c021 := by
  apply valid_of_tree c021 9 tree021
  · unfold legal apart
    decide +kernel
  · decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok059 : valid c059 := by
  apply valid_of_load c059 1 #[1,1,1,1,1,0,0]
  decide +kernel

theorem ok060 : valid c060 := by
  apply valid_of_load c060 1 #[2,1,1,1,1,0,0]
  decide +kernel

theorem ok061 : valid c061 := by
  apply valid_of_load c061 1 #[2,1,1,1,1,0,0]
  decide +kernel

theorem ok062 : valid c062 := by
  apply valid_of_load c062 1 #[2,1,1,1,0,0,0]
  decide +kernel

def tree063 : CoverTree := .split 0 [.split 6 [.leaf 57,.split 1 [.leaf 31,.leaf 62],.leaf 57,.leaf 57,.leaf 57],.split 5 [.split 1 [.leaf 61,.leaf 59],.leaf 30,.leaf 30,.leaf 30,.leaf 30]]

theorem ok063 : valid c063 := by
  apply valid_of_tree c063 9 tree063
  · unfold legal apart
    decide +kernel
  · decide +kernel

def tree064 : CoverTree := .split 0 [.split 1 [.split 6 [.leaf 1,.leaf 199,.leaf 165,.split 2 [.leaf 1,.split 4 [.leaf 1,.leaf 2,.leaf 128,.leaf 179,.leaf 227],.leaf 141,.leaf 128],.leaf 128],.split 2 [.leaf 64,.leaf 32,.split 4 [.leaf 32,.leaf 8,.leaf 205,.leaf 121,.leaf 64],.leaf 249]],.split 1 [.split 5 [.leaf 31,.leaf 2,.leaf 4,.leaf 95,.leaf 143],.split 2 [.leaf 93,.split 3 [.leaf 2,.leaf 16,.leaf 8,.leaf 250],.leaf 8,.leaf 16]]]

theorem ok064 : valid c064 := by
  apply valid_of_tree c064 9 tree064
  · unfold legal apart
    decide +kernel
  · decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def tree066 : CoverTree := .split 0 [.split 4 [.leaf 99,.leaf 99,.split 1 [.leaf 11,.split 2 [.leaf 32,.leaf 114,.leaf 64]],.leaf 99,.leaf 99],.split 1 [.split 2 [.leaf 4,.leaf 30,.leaf 8],.split 2 [.leaf 124,.leaf 16,.leaf 124]]]

theorem ok066 : valid c066 := by
  apply valid_of_tree c066 9 tree066
  · unfold legal apart
    decide +kernel
  · decide +kernel

def tree067 : CoverTree := .split 0 [.split 1 [.split 2 [.leaf 1,.leaf 175,.leaf 128],.leaf 187],.split 2 [.leaf 125,.leaf 36,.split 5 [.leaf 125,.leaf 20,.leaf 144,.leaf 16,.leaf 80]]]

theorem ok067 : valid c067 := by
  apply valid_of_tree c067 9 tree067
  · unfold legal apart
    decide +kernel
  · decide +kernel

theorem ok069 : valid c069 := by
  apply valid_of_load c069 2 #[2,2,2,2,1,0,0]
  decide +kernel

theorem ok071 : valid c071 := by
  apply valid_of_load c071 2 #[2,2,2,2,1,0,0]
  decide +kernel

def tree101 : CoverTree := .split 4 [.leaf 255,.leaf 255,.split 0 [.leaf 83,.split 1 [.leaf 228,.split 2 [.leaf 216,.leaf 130]]]]

theorem ok101 : valid c101 := by
  apply valid_of_tree c101 9 tree101
  · unfold legal apart
    decide +kernel
  · decide +kernel

theorem ok102 : valid c102 := by
  apply valid_of_load c102 2 #[3,2,2,2,2,2,1,1]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok103 : valid c103 := by
  apply valid_of_load c103 2 #[3,3,2,2,2,1,1,1]
  decide +kernel

theorem ok104 : valid c104 := by
  apply valid_of_load c104 2 #[3,3,2,2,2,1,1,1]
  decide +kernel

theorem ok107 : valid c107 := by
  apply valid_of_load c107 2 #[2,2,2,2,1,0,0,0]
  decide +kernel

theorem ok108 : valid c108 := by
  apply valid_of_load c108 2 #[2,2,2,2,1,1,1,1]
  decide +kernel

theorem ok133 : valid c133 := by
  apply valid_of_load c133 3 #[2,2,2,2,1,1,1,1,1]
  decide +kernel

theorem ok134 : valid c134 := by
  apply valid_of_load c134 2 #[2,2,2,2,1,1,1,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok135 : valid c135 := by
  apply valid_of_load c135 3 #[3,3,3,3,2,2,1,1,1]
  decide +kernel

theorem ok136 : valid c136 := by
  apply valid_of_load c136 2 #[2,2,2,2,1,1,0,0,0]
  decide +kernel

theorem ok138 : valid c138 := by
  apply valid_of_load c138 3 #[3,3,3,3,2,1,1,1,1,1]
  decide +kernel

theorem ok139 : valid c139 := by
  apply valid_of_load c139 3 #[3,3,3,3,2,2,1,1,1,1]
  decide +kernel

theorem ok140 : valid c140 := by
  apply valid_of_load c140 3 #[3,3,3,3,2,2,1,1,1,1]
  decide +kernel

theorem ok141 : valid c141 := by
  apply valid_of_load c141 3 #[3,3,3,3,2,2,1,1,1,1]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok142 : valid c142 := by
  apply valid_of_load c142 3 #[3,3,3,3,2,2,1,1,1,1]
  decide +kernel

theorem ok143 : valid c143 := by
  apply valid_of_load c143 3 #[2,2,2,2,1,1,1,1,1,0,0]
  decide +kernel

theorem ok144 : valid c144 := by
  apply valid_of_load c144 3 #[2,2,2,2,1,1,1,1,1,0,0]
  decide +kernel

theorem ok145 : valid c145 := by
  apply valid_of_load c145 3 #[2,2,2,2,1,1,1,1,1,0,0]
  decide +kernel

theorem ok146 : valid c146 := by
  apply valid_of_load c146 2 #[2,2,1,1,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok147 : valid c147 := by
  apply valid_of_load c147 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok148 : valid c148 := by
  apply valid_of_load c148 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok149 : valid c149 := by
  apply valid_of_load c149 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok150 : valid c150 := by
  apply valid_of_load c150 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok151 : valid c151 := by
  apply valid_of_load c151 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok152 : valid c152 := by
  apply valid_of_load c152 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok153 : valid c153 := by
  apply valid_of_load c153 3 #[3,3,3,3,2,2,1,1,1,1,1,1]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok154 : valid c154 := by
  apply valid_of_load c154 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok155 : valid c155 := by
  apply valid_of_load c155 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok156 : valid c156 := by
  apply valid_of_load c156 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok157 : valid c157 := by
  apply valid_of_load c157 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok158 : valid c158 := by
  apply valid_of_load c158 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok159 : valid c159 := by
  apply valid_of_load c159 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok160 : valid c160 := by
  apply valid_of_load c160 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok161 : valid c161 := by
  apply valid_of_load c161 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok162 : valid c162 := by
  apply valid_of_load c162 3 #[2,2,2,2,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok163 : valid c163 := by
  apply valid_of_load c163 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok164 : valid c164 := by
  apply valid_of_load c164 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok165 : valid c165 := by
  apply valid_of_load c165 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok166 : valid c166 := by
  apply valid_of_load c166 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok167 : valid c167 := by
  apply valid_of_load c167 3 #[2,2,2,2,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok168 : valid c168 := by
  apply valid_of_load c168 3 #[2,2,2,2,1,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok169 : valid c169 := by
  apply valid_of_load c169 3 #[2,2,2,2,1,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok170 : valid c170 := by
  apply valid_of_load c170 3 #[2,2,2,2,1,1,1,1,1,1,0,0,0]
  decide +kernel

theorem ok171 : valid c171 := by
  apply valid_of_load c171 3 #[2,2,2,2,1,1,1,1,1,0,0,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem ok172 : valid c172 := by
  apply valid_of_load c172 3 #[2,2,2,2,1,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok173 : valid c173 := by
  apply valid_of_load c173 3 #[2,2,2,2,1,1,1,1,1,1,1,0,0]
  decide +kernel

theorem ok174 : valid c174 := by
  apply valid_of_load c174 3 #[2,2,2,2,1,1,1,1,1,1,0,0,0]
  decide +kernel

end WCPFiniteRows.Box

namespace WCPFiniteRows.Box
open WCPTwoLiftFinite WCPTwoLiftAssembly Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem all_valid (c : Certificate) (member : c∈records) : valid c := by
  simp only [records,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | exact ok000
    | exact ok002
    | exact ok003
    | exact ok004
    | exact ok006
    | exact ok007
    | exact ok010
    | exact ok011
    | exact ok012
    | exact ok015
    | exact ok020
    | exact ok021
    | exact ok059
    | exact ok060
    | exact ok061
    | exact ok062
    | exact ok063
    | exact ok064
    | exact ok066
    | exact ok067
    | exact ok069
    | exact ok071
    | exact ok101
    | exact ok102
    | exact ok103
    | exact ok104
    | exact ok107
    | exact ok108
    | exact ok133
    | exact ok134
    | exact ok135
    | exact ok136
    | exact ok138
    | exact ok139
    | exact ok140
    | exact ok141
    | exact ok142
    | exact ok143
    | exact ok144
    | exact ok145
    | exact ok146
    | exact ok147
    | exact ok148
    | exact ok149
    | exact ok150
    | exact ok151
    | exact ok152
    | exact ok153
    | exact ok154
    | exact ok155
    | exact ok156
    | exact ok157
    | exact ok158
    | exact ok159
    | exact ok160
    | exact ok161
    | exact ok162
    | exact ok163
    | exact ok164
    | exact ok165
    | exact ok166
    | exact ok167
    | exact ok168
    | exact ok169
    | exact ok170
    | exact ok171
    | exact ok172
    | exact ok173
    | exact ok174

def join (n d : ℕ) : Bool := (rowHeads n d).all fun xs => records.any fun c =>
  c.sizes.toList == xs++[d] && decide (c.pack.size ≤ WCPLiftCoverage.budget xs+d)

theorem join_ok : ∀ n : Fin 31,∀ d : Fin 39,join n.val d.val=true := by decide +kernel

theorem row_case {n : ℕ} (hn : n ≤ 30) (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i)
    (dhi : a (headIndex n) < max 16 (n+8))
    (tail : ∀ i,headIndex n < i → 1+∑ k∈Iio i,(a k-1) ≤ a i)
    (yes : List.ofFn (pre a)∈rowHeads n (a (headIndex n))) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  classical
  let d:=a (headIndex n)
  have dh : d < 39 := by dsimp [d]; omega
  have matchOK:=join_ok ⟨n,by omega⟩ ⟨d,dh⟩
  change join n d=true at matchOK
  rw [join,List.all_eq_true] at matchOK
  obtain ⟨c,cm,ok⟩:=List.any_eq_true.mp (matchOK _ yes)
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨shape,room⟩:=ok
  have full : c.sizes.toList=List.ofFn (fun i : Fin (n+1) => a i.castSucc.castSucc) := by
    rw [List.ofFn_succ' (fun i : Fin (n+1) => a i.castSucc.castSucc)]
    simpa [pre,headIndex,d,List.concat_eq_append] using shape
  have size : c.sizes.size=n+1 := by simpa using congrArg List.length full
  have fit : c.sizes.size ≤ n+3 := by omega
  refine WCPFiniteRows.sound c (all_valid c cm) fit a ?_ ?_
  · funext i
    have len := i.isLt
    let k : Fin (n+1):=⟨i.val,by omega⟩
    have h:=congrArg (fun xs : List ℕ => xs[i.val]!) full
    have v : c.sizes.toList[i.val]! = digits c i := by
      have idx : i.val < c.sizes.toList.length := by simpa only [Array.length_toList] using len
      rw [getElem!_pos c.sizes.toList i.val idx]
      rfl
    have w : (List.ofFn (fun l : Fin (n+1) => a l.castSucc.castSucc))[i.val]! = a k.castSucc.castSucc :=
      WCPLiftCoverage.get_shape _ k
    rw [v,w] at h
    exact h.symm
  · intro i hi
    have after : headIndex n < i := (show n < i.val by omega)
    have grow:=op1056_recursive_tail_growth _ a (headIndex n) tail i after
    let D:=(∑ k∈Iio (headIndex n),(a k-1))+(d-1)
    change 2^(i.val-(headIndex n).val-1)*D+1 ≤ a i at grow
    have pos : 1 ≤ 2^(i.val-(headIndex n).val-1) := Nat.two_pow_pos _
    have gt:=Nat.mul_le_mul_right D pos
    rw [one_mul] at gt
    rw [budget_pre] at room
    have dpos : 2 ≤ d := lo _
    dsimp [D] at *
    omega

end WCPFiniteRows.Box

namespace WCPTwoLiftFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dimension04 : dimension 4=true := by decide +kernel

theorem dimension05 : dimension 5=true := by decide +kernel

theorem dimension06 : dimension 6=true := by decide +kernel

theorem dimension07 : dimension 7=true := by decide +kernel

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dimension08 : dimension 8=true := by decide +kernel

theorem dimension09 : dimension 9=true := by decide +kernel

theorem dimension10 : dimension 10=true := by decide +kernel

theorem dimension11 : dimension 11=true := by decide +kernel

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dimension12 : dimension 12=true := by decide +kernel

theorem dimension13 : dimension 13=true := by decide +kernel

theorem dimension14 : dimension 14=true := by decide +kernel

theorem dimension15 : dimension 15=true := by decide +kernel

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dimension16 : dimension 16=true := by decide +kernel

theorem dimension17 : dimension 17=true := by decide +kernel

theorem dimension18 : dimension 18=true := by decide +kernel

theorem dimension19 : dimension 19=true := by decide +kernel

theorem dimension20 : dimension 20=true := by decide +kernel

theorem dimension21 : dimension 21=true := by decide +kernel

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem dimension22 : dimension 22=true := by decide +kernel

theorem dimension23 : dimension 23=true := by decide +kernel

theorem dimension24 : dimension 24=true := by decide +kernel

theorem dimension25 : dimension 25=true := by decide +kernel

theorem dimension26 : dimension 26=true := by decide +kernel

theorem dimension27 : dimension 27=true := by decide +kernel

theorem dimension28 : dimension 28=true := by decide +kernel

theorem dimension29 : dimension 29=true := by decide +kernel

theorem dimension30 : dimension 30=true := by decide +kernel

end WCPTwoLiftFinite

namespace WCPTwoLiftFinite
open WCPTwoLiftAssembly Finset

theorem all_dimensions (n : ℕ) (low : 4 ≤ n) (high : n ≤ 30) : dimension n=true := by
  interval_cases n
  · exact dimension04
  · exact dimension05
  · exact dimension06
  · exact dimension07
  · exact dimension08
  · exact dimension09
  · exact dimension10
  · exact dimension11
  · exact dimension12
  · exact dimension13
  · exact dimension14
  · exact dimension15
  · exact dimension16
  · exact dimension17
  · exact dimension18
  · exact dimension19
  · exact dimension20
  · exact dimension21
  · exact dimension22
  · exact dimension23
  · exact dimension24
  · exact dimension25
  · exact dimension26
  · exact dimension27
  · exact dimension28
  · exact dimension29
  · exact dimension30

theorem finite_obstruction : FiniteObstruction := by
  intro n n4 n30 a lo mono fail tail dhi tight wc
  have leafOK:=graph_shape n30 a lo mono wc dhi tight (all_dimensions n n4 n30)
  let j:=headIndex n
  let xs:=List.ofFn (pre a)
  let d:=a j
  have beyond:=later_large a lo fail tail
  have bcap : (fullHead a).count 2 ≤ 4 := by
    have B : (univ.filter (fun i => a i=2)).card ≤ 4 := by
      by_contra! tooMany
      exact op1056_repeated_minimum_obstruction (n+3) 2 a (by decide) lo (by omega) (Or.inr (by omega)) wc
    simpa [fullHead,List.count_cons,add_comm] using (prefix_counts a 2).trans B
  have ccap : (fullHead a).count 3 ≤ 5 := by
    simpa [fullHead,List.count_cons,add_comm] using (prefix_counts a 3).trans
      (op1056_ternary_multiplicity_at_most_five _ a lo wc)
  have lowSum : ¬ WCPLiftCoverage.budget xs < d := by
    change ¬ WCPLiftCoverage.budget (List.ofFn (pre a)) < a j
    rw [budget_pre]; exact fail.not_gt
  simp only [leaf,List.length_ofFn,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,
    List.contains_iff_mem,or_assoc] at leafOK
  rcases leafOK with low|manyTwo|manyThree|pack|rep|ord|weighted|subfield|rows
  · exact lowSum low
  · exact bcap.not_gt manyTwo
  · exact ccap.not_gt manyThree
  · exact binary_ternary a lo beyond wc pack
  · obtain ⟨q,mem,kills⟩:=rep
    exact repeated a lo mono beyond q mem kills wc
  · exact field_cases n4 a lo mono fail tail (Or.inl ord) wc
  · exact field_cases n4 a lo mono fail tail (Or.inr (Or.inl weighted)) wc
  · exact field_cases n4 a lo mono fail tail (Or.inr (Or.inr subfield)) wc
  · exact WCPFiniteRows.Box.row_case n30 a lo dhi tail rows wc

end WCPTwoLiftFinite

theorem two_successor_conclusion
    (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a (Fin.last n).castSucc.castSucc ≤ ∑ i∈Finset.Iio (Fin.last n).castSucc.castSucc,(a i-1))
    (tail : ∀ k : Fin (n+3),(Fin.last n).castSucc.castSucc < k →
       1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) :=
  WCPTwoLiftAssembly.assemble WCPTwoLiftFinite.finite_obstruction n hn a lo mono fail tail

end WCPRecursiveAlphabetProof

theorem op1056_antepenultimate_failure_two_lifts_obstruction
    (n : ℕ) (hn : 2 ≤ n) (a : Fin (n+3) → ℕ) (lo : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a (Fin.last n).castSucc.castSucc ≤
      ∑ i∈Finset.Iio (Fin.last n).castSucc.castSucc,(a i-1))
    (tail : ∀ k : Fin (n+3), (Fin.last n).castSucc.castSucc < k →
      1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ¬simple_graph_has_well_covered_powers (cartesian_product_complete_graphs a) := by
  exact WCPRecursiveAlphabetProof.two_successor_conclusion n hn a lo mono fail tail
