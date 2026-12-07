import AFTD.Prelude
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op1056_unit_locator_systematic_template

Topic: combinatorics   Node: 25470eea084b

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; unit-difference polynomial interpolation generalizes the finite-field coding route.

Let j be positive, let m be at least two, and suppose every positive integer below j+s+1 is coprime to m. Let a(i) be at most m for every i<j. There are s m-valued checks on the mixed information words such that, for any two distinct words, fewer than j of the information digits, the digit sum modulo m, and the s checks agree.
-/

open Polynomial
namespace WCPUnitLocators

private theorem unit_prod {R ι : Type*} [CommMonoid R] (s : Finset ι) (f : ι → R)
    (h : ∀ i∈s,IsUnit (f i)) : IsUnit (∏ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem agree {R ι : Type*} [CommRing R] [Nontrivial R] [DecidableEq ι]
    (J : Finset ι) (v : ι → R) (hu : ∀ i∈J,∀ k∈J,i≠k → IsUnit (v i-v k))
    (p : R[X]) (nz : p≠0) (hroot : ∀ i∈J,p.eval (v i)=0) : J.card≤p.natDegree := by
  classical
  let f (i : ι) := X-C (v i)
  have monic (i : ι) : (f i).Monic := monic_X_sub_C _
  have prod_monic : (∏ i∈J,f i).Monic := by exact monic_prod_of_monic _ _ (fun i _ => monic i)
  have dv : (∏ i∈J,f i)∣p := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi k hk ne
      exact isCoprime_X_sub_C_of_isUnit_sub (hu i hi k hk ne)
    · intro i hi; exact dvd_iff_isRoot.mpr (hroot i hi)
  have deg : (∏ i∈J,f i).natDegree=J.card := by
    rw [natDegree_prod_of_monic _ _ (fun i hi => monic i)]
    simp [f]
  obtain ⟨q,eq⟩ := dv
  have n : q ≠ 0 := by rintro rfl; simp_all
  rw [eq,prod_monic.natDegree_mul' n,deg]
  omega

theorem normalized {R : Type*} [CommRing R] [Nontrivial R] {j : ℕ} (v : Fin j → R)
    (u : R) (hd : ∀ i k,i≠k → IsUnit (v i-v k)) (ht : ∀ i,IsUnit (u-v i)) :
    ∃ p : (Fin j → R) → R[X],
      (∀ x,(p x).natDegree≤j-1) ∧ (∀ x,(p x).eval u=∑ i,x i) ∧
      ∀ i,∃ z:Rˣ,∀ x,(p x).eval (v i)=x i*(z:R) := by
  classical
  let J (i : Fin j) := Finset.univ.erase i
  let f (i : Fin j) : R[X] := ∏ k∈J i,(X-C (v k))
  have evalf (i : Fin j) (w : R) : (f i).eval w=∏ k∈J i,(w-v k) := by simp [f,eval_prod]
  have T (i : Fin j) : IsUnit ((f i).eval u) := by
    rw [evalf]; exact unit_prod _ _ (fun k _ => ht k)
  let w (i : Fin j) : Rˣ := (T i).unit⁻¹
  have Tinv (i : Fin j) : (w i:R)*(f i).eval u=1 := by
    rw [←(T i).unit_spec]; exact Units.inv_mul _
  have V (i : Fin j) : IsUnit ((f i).eval (v i)) := by
    rw [evalf]; apply unit_prod; intro k hk
    exact hd i k (Finset.ne_of_mem_erase hk).symm
  have off (i k : Fin j) (ne : i≠k) : (f i).eval (v k)=0 := by
    rw [evalf]; apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ k⟩); simp
  let p (x : Fin j → R) : R[X] := ∑ i,C (x i*(w i:R))*f i
  refine ⟨p,?_,?_,?_⟩
  · intro x
    apply natDegree_sum_le_of_forall_le
    intro i hi
    apply (natDegree_C_mul_le _ _).trans
    dsimp [f]
    rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
    simp [J]
  · intro x
    simp only [p,eval_finsetSum,eval_mul,eval_C,mul_assoc,Tinv,mul_one]
  · intro k
    refine ⟨w k*(V k).unit,?_⟩
    intro x
    simp only [p,eval_finsetSum,eval_mul,eval_C]
    rw [Finset.sum_eq_single k]
    · simp [mul_assoc]
    · intro i hi ne; rw [off i k ne,mul_zero]
    · simp
end WCPUnitLocators


namespace WCPUnitTemplate

def loc (j s : ℕ) : Fin j ⊕ Option (Fin s) → ℕ
  | .inl i => i.val
  | .inr none => j
  | .inr (some k) => j+1+k.val

theorem loc_lt (j s : ℕ) (i : Fin j ⊕ Option (Fin s)) : loc j s i < j+s+1 := by
  rcases i with i | (_ | k)
  · have := i.isLt; simp [loc]; omega
  · simp [loc]
  · have := k.isLt; simp [loc]; omega

theorem loc_injective (j s : ℕ) : Function.Injective (loc j s) := by
  intro x y h
  rcases x with i | (_ | k) <;> rcases y with l | (_ | q)
  · congr 1; apply Fin.ext; simpa [loc] using h
  · have := i.isLt; simp [loc] at h; omega
  · have := i.isLt; simp [loc] at h; omega
  · have := l.isLt; simp [loc] at h; omega
  · rfl
  · simp [loc] at h; omega
  · have := l.isLt; simp [loc] at h; omega
  · simp [loc] at h; omega
  · congr 2; apply Fin.ext; simp [loc] at h; omega

end WCPUnitTemplate

namespace WCPUnitTemplate

theorem loc_units (j s m : ℕ)
    (hu : ∀ k : ℕ, 1 ≤ k → k < j+s+1 → Nat.Coprime k m)
    (i k : Fin j ⊕ Option (Fin s)) (hne : i ≠ k) :
    IsUnit ((loc j s i : ZMod m) - (loc j s k : ZMod m)) := by
  have hn : loc j s i ≠ loc j s k := (loc_injective j s).ne hne
  have hi := loc_lt j s i
  have hk := loc_lt j s k
  rcases lt_or_gt_of_ne hn with lt | gt
  · have hq := hu (loc j s k - loc j s i) (by omega) (by omega)
    have hq' : IsUnit ((loc j s k - loc j s i : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hq
    have eq : ((loc j s k - loc j s i : ℕ) : ZMod m) =
        (loc j s k : ZMod m) - (loc j s i : ZMod m) := by
      rw [Nat.cast_sub (Nat.le_of_lt lt)]
    rw [eq] at hq'
    convert hq'.neg using 1 <;> ring
  · have hq := hu (loc j s i - loc j s k) (by omega) (by omega)
    have hq' : IsUnit ((loc j s i - loc j s k : ℕ) : ZMod m) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hq
    simpa [Nat.cast_sub (Nat.le_of_lt gt)] using hq'

end WCPUnitTemplate

namespace WCPUnitTemplate

def marked {j s : ℕ} (P : Fin j → Prop) (Q : Fin s → Prop) (R : Prop)
    [DecidablePred P] [DecidablePred Q] [Decidable R] : Fin j ⊕ Option (Fin s) → Prop
  | .inl i => P i
  | .inr none => R
  | .inr (some k) => Q k

theorem marked_card (j s : ℕ) (P : Fin j → Prop) (Q : Fin s → Prop) (R : Prop)
    [DecidablePred P] [DecidablePred Q] [Decidable R] [DecidablePred (marked P Q R)] :
    (Finset.univ.filter (marked P Q R)).card =
      (Finset.univ.filter P).card+(Finset.univ.filter Q).card+(if R then 1 else 0) := by
  classical
  have hp : (∑ i : Fin j, if marked P Q R (.inl i) then (1:ℕ) else 0) =
      (Finset.univ.filter P).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : P i <;> simp [marked,h]
  have hq : (∑ k : Fin s, if marked P Q R (.inr (some k)) then (1:ℕ) else 0) =
      (Finset.univ.filter Q).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : Q k <;> simp [marked,h]
  calc
    (Finset.univ.filter (marked P Q R)).card =
        (∑ i : Fin j, if marked P Q R (.inl i) then (1:ℕ) else 0) +
        ((if marked P Q R (.inr none) then 1 else 0) +
          ∑ k : Fin s, if marked P Q R (.inr (some k)) then 1 else 0) := by
      rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_option]
    _ = _ := by
      rw [hp,hq]
      by_cases h : R <;> simp [marked,h,add_assoc,add_comm,add_left_comm]

end WCPUnitTemplate

open Polynomial

theorem op1056_unit_locator_systematic_template (j s m : ℕ) (hj : 0 < j) (hm : 2 ≤ m)
    (hu : ∀ k : ℕ, 1 ≤ k → k < j+s+1 → Nat.Coprime k m)
    (a : Fin j → ℕ) (ha : ∀ i, a i ≤ m) :
    ∃ f : Fin s → ((i : Fin j) → Fin (a i)) → ℕ,
      (∀ k x, f k x < m) ∧ ∀ x y, x ≠ y →
      (Finset.univ.filter (fun i => x i=y i)).card +
      (Finset.univ.filter (fun k => f k x=f k y)).card +
      (if (∑ i,(x i).val)%m=(∑ i,(y i).val)%m then 1 else 0) < j := by
  set_option maxHeartbeats 2000000 in
    classical
    letI : Fact (1 < m) := ⟨by omega⟩
    letI : NeZero m := ⟨by omega⟩
    let v (i : Fin j) : ZMod m := i.val
    let u : ZMod m := j
    have hd (i k : Fin j) (ne : i ≠ k) : IsUnit (v i-v k) := by
      simpa [v,WCPUnitTemplate.loc] using
        WCPUnitTemplate.loc_units j s m hu (Sum.inl i) (Sum.inl k) (by simpa using ne)
    have ht (i : Fin j) : IsUnit (u-v i) := by
      simpa [u,v,WCPUnitTemplate.loc] using
        WCPUnitTemplate.loc_units j s m hu (Sum.inr none) (Sum.inl i) (by simp)
    obtain ⟨p,hdeg,hsum,hval⟩ := WCPUnitLocators.normalized v u hd ht
    let w (x : (i : Fin j) → Fin (a i)) (i : Fin j) : ZMod m := (x i).val
    let f (k : Fin s) (x : (i : Fin j) → Fin (a i)) : ℕ :=
      ((p (w x)).eval (j+1+k.val : ZMod m)).val
    refine ⟨f,?_,?_⟩
    · intro k x; exact ZMod.val_lt _
    · intro x y ne
      let P (i : Fin j) := x i=y i
      let Q (k : Fin s) := f k x=f k y
      let R := (∑ i,(x i).val)%m=(∑ i,(y i).val)%m
      let J : Finset (Fin j ⊕ Option (Fin s)) := Finset.univ.filter (WCPUnitTemplate.marked P Q R)
      have Jcard : J.card=(Finset.univ.filter P).card+(Finset.univ.filter Q).card+(if R then 1 else 0) :=
        WCPUnitTemplate.marked_card j s P Q R
      let V (i : Fin j ⊕ Option (Fin s)) : ZMod m := WCPUnitTemplate.loc j s i
      have unit (i : Fin j ⊕ Option (Fin s)) (_hi : i ∈ J)
          (k : Fin j ⊕ Option (Fin s)) (_hk : k ∈ J) (hne : i ≠ k) : IsUnit (V i - V k) :=
        WCPUnitTemplate.loc_units j s m hu i k hne
      have pne : p (w x)-p (w y) ≠ 0 := by
        intro he
        have hp : p (w x)=p (w y) := sub_eq_zero.mp he
        apply ne
        funext i
        apply Fin.ext
        obtain ⟨z,hz⟩ := hval i
        have heval := congrArg (fun q : (ZMod m)[X] => q.eval (v i)) hp
        rw [hz,hz] at heval
        have hew : w x i = w y i := by
          have h := congrArg (fun q : ZMod m => q * (↑z⁻¹ : ZMod m)) heval
          simpa [mul_assoc] using h
        have hcast := congrArg ZMod.val hew
        simpa [w,ZMod.val_natCast_of_lt ((x i).isLt.trans_le (ha i)),
          ZMod.val_natCast_of_lt ((y i).isLt.trans_le (ha i))] using hcast
      have root (i : Fin j ⊕ Option (Fin s)) (hiJ : i ∈ J) : (p (w x)-p (w y)).eval (V i)=0 := by
        have hi : WCPUnitTemplate.marked P Q R i := (Finset.mem_filter.mp hiJ).2
        rcases i with i | (_ | k)
        · change P i at hi
          obtain ⟨z,hz⟩ := hval i
          simp only [V,WCPUnitTemplate.loc,eval_sub]
          change (p (w x)).eval (v i) - (p (w y)).eval (v i) = 0
          rw [hz,hz]
          simp [w,P] at hi ⊢
          rw [hi]; simp
        · change R at hi
          simp only [V,WCPUnitTemplate.loc,eval_sub]
          change (p (w x)).eval u - (p (w y)).eval u = 0
          rw [hsum,hsum]
          apply sub_eq_zero.mpr
          have hs := (ZMod.natCast_eq_natCast_iff' (∑ i,(x i).val) (∑ i,(y i).val) m).mpr hi
          simpa only [w, Nat.cast_sum] using hs
        · change Q k at hi
          simp only [V,WCPUnitTemplate.loc,eval_sub]
          apply sub_eq_zero.mpr
          apply ZMod.val_injective m
          simpa [Q,f,Nat.cast_add] using hi
      have bound := WCPUnitLocators.agree J V unit _ pne root
      have deg : (p (w x)-p (w y)).natDegree ≤ j-1 :=
        (natDegree_sub_le _ _).trans (max_le (hdeg _) (hdeg _))
      have : J.card < j := lt_of_le_of_lt (bound.trans deg) (by omega)
      simpa [Jcard,P,Q,R] using this
