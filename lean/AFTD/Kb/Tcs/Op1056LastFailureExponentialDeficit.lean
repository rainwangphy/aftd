import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056FiniteWindowCheckObstruction
import AFTD.Kb.Tcs.Op1056FiniteSupportWindow
import AFTD.Kb.Tcs.Op1056BoundedUnitLocatorModulus
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.Tcs.SimpleGraphPower

/-!
# op1056_last_failure_exponential_deficit

Topic: combinatorics   Node: 689997c719d6

Provenance: helper lemma. OP-1056, arXiv:2611.03956, Sections 5.1 and 5.2. Fit a primorial modulus in the finite window when the sum of the smaller digits is large, and otherwise use the concentrated support estimate to bound the remaining largest digit.

Let a be a nondecreasing list of t natural alphabet sizes each at least two. Suppose j is a zero-based position at least two with a(j)≤sum_{i<j}(a(i)−1). Assume that every position k>j satisfies a(k)≥1+sum_{i<k}(a(i)−1). If the (t−j)-th power of the Cartesian product of complete graphs of these sizes is well-covered, then sum_{i<j}(a(i)−1)+(a(j)−1)≤2^(11j+9).
-/

theorem op1056_primorial_locator_modulus (N c : ℕ) (hc : 2 ≤ c) :
    ∃ m,c ≤ m ∧ m ≤ c+4^N ∧ ∀ k : ℕ,1 ≤ k → k < N → Nat.Coprime k m := by
  let L := primorial N
  have lp : 0 < L := primorial_pos _
  let z := (c-2)/L+1
  have de := Nat.mod_add_div (c-2) L
  have rem := Nat.mod_lt (c-2) lp
  refine ⟨1+L*z,?_,?_,?_⟩
  · dsimp only [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  · have le : L ≤ 4^N := primorial_le_four_pow N
    dsimp only [z]; rw [Nat.mul_add,Nat.mul_one]; omega
  · intro k pos small
    by_contra no
    obtain ⟨p,pr,pk,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have pl : p ∣ L := pr.dvd_primorial_iff.mpr ((Nat.le_of_dvd pos pk).trans small.le)
    have cop : Nat.Coprime L (1+L*z) := by rw [Nat.coprime_add_mul_left_right]; simp
    exact pr.coprime_iff_not_dvd.mp (cop.coprime_dvd_left pl) pm

theorem op1056_concentrated_support_budget (j s : ℕ) (b : Fin j → ℕ) (l : Fin j) (d : ℕ)
    (last : l.val+1=j) (pos : 0 < s) (top : b l ≤ d)
    (large : 2^j*(∑ i∈Finset.univ.erase l,b i) ≤ b l) :
    (∑ i : Fin j,(s+j-1-i.val).choose s*b i) ≤ 2^(s-1)*((∑ i,b i)+d) := by
  classical
  let S := Finset.univ.erase l
  let v (i : Fin j) := (s+j-1-i.val).choose s*b i
  have head : (∑ i∈S,v i) ≤ 2^(s-1)*(b l) := by
    calc _ ≤ ∑ i∈S,2^((s-1)+j)*b i := by
            apply Finset.sum_le_sum; intro i _
            exact Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
              (Nat.pow_le_pow_right (by decide) (by omega)))
         _ = 2^(s-1)*(2^j*(∑ i∈S,b i)) := by rw [←Finset.mul_sum,pow_add,Nat.mul_assoc]
         _ ≤ _ := Nat.mul_le_mul_left _ large
  have eq : v l=b l := by dsimp [v]; rw [show s+j-1-l.val=s by omega,Nat.choose_self,one_mul]
  have sum := Finset.sum_erase_add Finset.univ v (Finset.mem_univ l)
  have total : b l ≤ ∑ i,b i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have h := Nat.mul_le_mul_left (2^(s-1)) total
  have hd := Nat.mul_le_mul (show 1 ≤ 2^(s-1) from Nat.one_le_pow _ _ (by decide)) top
  change (∑ i,v i) ≤ _
  change (∑ i∈S,v i)+v l=∑ i,v i at sum
  rw [eq] at sum
  rw [Nat.mul_add]; omega

theorem op1056_last_failure_exponential_deficit (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (hj : 2 ≤ j.val) (ha : ∀ i,2 ≤ a i) (mono : Monotone a)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (wc : simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val))) :
    (∑ i∈Finset.Iio j,(a i-1))+(a j-1) ≤ 2^(11*j.val+9) := by
  classical
  let b (i : Fin j.val) := a (i.castLE j.isLt.le)-1
  let l : Fin j.val := ⟨j.val-1,by omega⟩
  let c := a (l.castLE j.isLt.le)
  let S := ∑ i∈Finset.univ.erase l,b i
  let D := (∑ i∈Finset.Iio j,(a i-1))+(a j-1)
  let N := 5*j.val+3
  have sum : (∑ i,b i)=∑ i∈Finset.Iio j,(a i-1) := by
    apply Finset.sum_bij (fun k _ => k.castLE j.isLt.le)
    · exact fun k _ => Finset.mem_Iio.mpr (show (k.castLE j.isLt.le) < j from k.isLt)
    · exact fun k _ i _ e => Fin.ext (congrArg (fun z : Fin t => z.val) e)
    · intro i hi; exact ⟨⟨i.val,show i < j from Finset.mem_Iio.mp hi⟩,Finset.mem_univ _,rfl⟩
    · intro k _; rfl
  have split : S+(c-1)=∑ i∈Finset.Iio j,(a i-1) := (Finset.sum_erase_add Finset.univ b (Finset.mem_univ l)).trans sum
  have cp : 2 ≤ c := ha _
  have cd : c ≤ a j := mono (show l.castLE j.isLt.le ≤ j from l.isLt.le)
  have pre (i : Fin t) (hi : i<j) : a i ≤ c := by
    apply mono; change i.val ≤ j.val-1; change i.val < j.val at hi; omega
  have ss : S ≤ 2*4^N := by
    by_contra! no
    obtain ⟨m,cm,top,unit⟩ := op1056_primorial_locator_modulus N c cp
    apply op1056_finite_window_check_obstruction t a j N m hj ha mono fail tail (by dsimp [N]; omega)
      (cp.trans cm) unit (fun i hi => (pre i hi).trans cm) (Or.inl (by omega)) _ wc
    intro s pos nle
    apply op1056_finite_support_window j.val s b D _ (by dsimp [N] at nle; omega)
    dsimp [D]; rw [sum]; omega
  have cs : c ≤ 2^j.val*S := by
    by_contra! no
    obtain ⟨m,cm,_,unit⟩ := op1056_bounded_unit_locator_modulus (j.val+1) c cp
    apply op1056_finite_window_check_obstruction t a j (j.val+1) m hj ha mono fail tail (by omega)
      (cp.trans cm) unit (fun i hi => (pre i hi).trans cm) (Or.inr rfl) _ wc
    intro s pos _
    rw [←sum]
    exact op1056_concentrated_support_budget _ _ b l _ (by dsimp [l]; omega) pos
      (show c-1 ≤ a j-1 from Nat.sub_le_sub_right cd 1) (show 2^j.val*S ≤ c-1 by omega)
  have four : (4:ℕ)^N=2^(10*j.val+6) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]; congr 1; dsimp [N]; omega
  rw [four] at ss
  have cb := cs.trans (Nat.mul_le_mul_left (2^j.val) ss)
  have pow (u v : ℕ) : (2:ℕ)^u*(2*2^v)=2*2^(u+v) := by rw [pow_add]; ring
  rw [pow] at cb
  have exp : j.val+(10*j.val+6)=11*j.val+6 := by omega
  rw [exp] at cb
  have scomp : 2^(10*j.val+6) ≤ 2^(11*j.val+6) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 11*j.val+9=(11*j.val+6)+3 by omega,pow_add]
  change _ ≤ 2^(11*j.val+6)*8
  omega
