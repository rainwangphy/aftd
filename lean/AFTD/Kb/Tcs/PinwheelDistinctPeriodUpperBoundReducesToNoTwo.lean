import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.Tcs.PinwheelCoverMergePartialAndIndexedSchedule
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Delta
import AFTD.Kb.Tcs.Rate

/-!
# pinwheel_distinct_period_upper_bound_reduces_to_no_two

Topic: algorithms   Node: 160aa82c0a1c

Provenance: helper lemma. Finite-arity reduction for arXiv:2612.00099, Conjecture 8.1, adapting the dyadic head construction of arXiv:2510.06533v3, Section 2.2. AFTD experiment 49082.

Fix k at least four. Assume the conjectured covering guarantee for each arity j from two through k on instances with minimum period three. Then the conjectured guarantee at k holds for every positive-period instance. Both the hypothesis and conclusion use the threshold proposed for their own number of distinct period values.
-/

section
set_option Elab.async false
set_option autoImplicit false
namespace LargeHead2742
noncomputable def tail (x : ℝ) : ℕ → ℝ
  | 0 => 1/x
  | n+1 => 1/(x+1)+tail (2*x) n
noncomputable def finalRate (x : ℝ) (n : ℕ) := (2*x+1)/3*tail x n

theorem one_loss (x y : ℝ) (hx : 2≤x) (hy : 1≤y) :
    1/(y+1) ≤ (2*x+1)/3*(1/(x*y+1))+(x-1)/(3*x*y) := by
  obtain ⟨t,ht,rfl⟩ : ∃ t : ℝ,0≤t ∧ x=t+2 := ⟨x-2,by linarith,by ring⟩
  obtain ⟨u,hu,rfl⟩ : ∃ u : ℝ,0≤u ∧ y=u+1 := ⟨y-1,by linarith,by ring⟩
  apply sub_nonneg.mp
  field_simp
  ring_nf; positivity

theorem tail_loss (x y : ℝ) (hx : 2≤x) (hy : 1≤y) (n : ℕ) :
    tail y n ≤ (2*x+1)/3*tail (x*y) n + 2*(x-1)/(3*x*y) := by
  induction n generalizing y with
  | zero =>
    simp only [tail]
    have xp : 0<x := by linarith
    have yp : 0<y := by linarith
    field_simp; nlinarith
  | succ n ih =>
    have h:=ih (2*y) (by linarith)
    have w:=one_loss x y hx hy
    simp only [tail]
    rw [show 2*(x*y)=x*(2*y) by ring]
    have c : 2*(x-1)/(3*x*(2*y))=(x-1)/(3*x*y) := by ring
    rw [c] at h
    calc
      _ ≤ ((2*x+1)/3*(1/(x*y+1))+(x-1)/(3*x*y)) +
          ((2*x+1)/3*tail (x*(2*y)) n+(x-1)/(3*x*y)) := add_le_add w h
      _ = _ := by ring

theorem finite_tail_margin (x : ℝ) (hx : 2≤x) (n : ℕ) (hn : 2≤n) :
    tail 1 n ≤ finalRate x n := by
  obtain ⟨t,ht,rfl⟩ : ∃t : ℝ,0≤t ∧ x=t+2 := ⟨x-2,by linarith,by ring⟩
  by_cases n2 : n=2
  · subst n; apply sub_nonneg.mp; simp only [finalRate,tail]; field_simp; ring_nf; positivity
  by_cases n3 : n=3
  · subst n; apply sub_nonneg.mp; simp only [finalRate,tail]; field_simp; ring_nf; positivity
  obtain ⟨m,rfl⟩ : ∃m,n=m+4 := ⟨n-4,by omega⟩
  let x:=t+2
  let α:=(2*x+1)/3
  have front : (1:ℝ)/2+1/3+1/5+1/9+2*(x-1)/(3*x*16) ≤
      α*(1/(x+1)+1/(2*x+1)+1/(4*x+1)+1/(8*x+1)) := by
    dsimp [α,x]; apply sub_nonneg.mp; field_simp; ring_nf; positivity
  have loss := tail_loss x 16 (by dsimp [x];linarith) (by norm_num) m
  have expand (z : ℝ) :
      tail z (m+4)=1/(z+1)+1/(2*z+1)+1/(4*z+1)+1/(8*z+1)+tail (16*z) m := by
    simp only [tail]
    ring_nf
  change tail 1 (m+4) ≤ α*tail x (m+4)
  rw [expand,expand]
  norm_num only [mul_one, one_add_one_eq_two] at *
  rw [mul_comm x 16] at loss
  change tail 16 m ≤ α*tail (16*x) m + 2*(x-1)/(3*x*16) at loss
  rw [mul_add]
  linarith only [front,loss]

theorem two_raw (x : ℝ) (hx : 4≤x) :
    2/(2*x+1)+4/(3*(3*x+1)) ≤ tail x 1 := by
  obtain ⟨t,ht,rfl⟩ : ∃t : ℝ,0≤t ∧ x=t+4 := ⟨x-4,by linarith,by ring⟩
  apply sub_nonneg.mp; simp only [tail]; field_simp; ring_nf; positivity
end LargeHead2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace DyadicSchedule2742
def assign : (p : ℕ) → ℕ → Option (Fin p)
  | 0,_ => none
  | p+1,t => if t%2=1 then some 0 else (assign p (t/2)).map Fin.succ
theorem unused (p t : ℕ) : assign p t=none ↔ ∃j,2^p*j=t := by
  induction p generalizing t with
  | zero => simp [assign]
  | succ p ih =>
    by_cases odd : t%2=1
    · simp only [assign,odd,if_true,Option.some_ne_none,false_iff,not_exists]
      intro j h
      rw [pow_succ] at h
      have eq : 2*(2^p*j)=t := by convert h using 1 <;> ac_rfl
      omega
    · simp only [assign,odd,if_false,Option.map_eq_none_iff,ih]
      constructor
      · rintro ⟨j,h⟩
        refine ⟨j,?_⟩
        rw [pow_succ,show 2^p*2*j=2*(2^p*j) by ac_rfl,h]
        omega
      · rintro ⟨j,h⟩
        have eq : 2*(2^p*j)=t := by rw [←h,pow_succ]; ac_rfl
        exact ⟨j,by omega⟩
theorem spacing (p : ℕ) : ∀ t u (i : Fin p), t < u → assign p t=some i → assign p u=some i →
    2^(i.val+1) ≤ u-t := by
  induction p with
  | zero => intro t u i; exact Fin.elim0 i
  | succ p ih =>
    intro t u i tu ht hu
    by_cases ot : t%2=1 <;> by_cases ou : u%2=1
    · simp only [assign,ot,if_true,Option.some.injEq] at ht
      subst i; simp; omega
    · simp only [assign,ot,if_true,Option.some.injEq] at ht
      subst i
      simp [assign,ou,Option.map_eq_some_iff] at hu
    · simp only [assign,ou,if_true,Option.some.injEq] at hu
      subst i
      simp [assign,ot,Option.map_eq_some_iff] at ht
    · simp only [assign,ot,ou,if_false,Option.map_eq_some_iff] at ht hu
      obtain ⟨j,hj,je⟩:=ht
      obtain ⟨l,hl,le⟩:=hu
      have eq : j=l := Fin.succ_injective _ (je.trans le.symm)
      subst l; subst i
      have b:=ih (t/2) (u/2) j (by omega) hj hl
      change 2^(j.val+1+1) ≤ u-t
      rw [pow_succ]; omega
theorem uniform (z q : ℕ) (hz : 0 < z) (hq : q ≤ z) : pinwheel_cover_schedulable (fun _ : Fin z => q) := by
  let f (t : ℕ) : Fin z := ⟨t%z,Nat.mod_lt _ hz⟩
  refine ⟨f,?_⟩
  intro t u tu eq
  have rem : t%z=u%z := congrArg Fin.val eq
  have tt:=Nat.mod_add_div t z
  have uu:=Nat.mod_add_div u z
  have lt : t/z < u/z := by
    by_contra! h
    have := Nat.mul_le_mul_left z h; omega
  have delta:=Nat.mul_le_mul_left z (Nat.succ_le_of_lt lt)
  rw [Nat.mul_succ] at delta
  change q ≤ u-t
  omega
theorem last_team (p c z : ℕ) (period : Fin p → ℕ) (hs : ∀ i, period i ≤ 2^(i.val+1))
    (hz : 0 < z) (tail : c ≤ 2^p*z) :
    pinwheel_cover_schedulable (Fin.append period (fun _ : Fin z=>c)) := by
  have positive : 0 < 2^p := by positivity
  apply pinwheel_cover_merge_partial_and_indexed_schedule period (fun _ : Fin z=>z) (fun _=>c)
    (fun j=>2^p*j) (fun _ _ h=>Nat.mul_lt_mul_of_pos_left h positive) (assign p)
  · exact unused p
  · intro t u i tu ht hu; exact (hs i).trans (spacing p t u i tu ht hu)
  · intro i j l jl hzj
    have h:=Nat.mul_le_mul_left (2^p) hzj
    rw [Nat.mul_sub_left_distrib] at h
    exact tail.trans h
  · exact uniform z z hz le_rfl
end DyadicSchedule2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace DyadicCut2742
theorem cut {m : ℕ} (a : Fin m→ℕ) (ord : Monotone a) :
    ∃ p : ℕ, ∃ h : p ≤ m,
      (∀ i : Fin p, a (Fin.castLE h i) ≤ 2^(i.val+1)) ∧
      (∀ i : Fin m, p ≤ i.val → 2^(p+1) < a i) := by
  classical
  let fails (j : ℕ) : Prop := m ≤ j ∨ ∃hj : j < m, 2^(j+1) < a ⟨j,hj⟩
  have hem : fails m := Or.inl le_rfl
  let p := Nat.find (show ∃j,fails j from ⟨m,hem⟩)
  have pm : p ≤ m := Nat.find_min' _ hem
  have found : fails p := Nat.find_spec _
  refine ⟨p,pm,?_,?_⟩
  · intro i; by_contra! viol
    exact Nat.find_min _ i.isLt (Or.inr ⟨i.isLt.trans_le pm,viol⟩)
  · intro i hi
    rcases found with e|⟨h,hr⟩
    · omega
    · exact hr.trans_le (ord (show (⟨p,h⟩ : Fin m) ≤ i from hi))

theorem bands_strict {p : ℕ} (a : Fin p→ℕ) (low : ∀i,2^i.val < a i) (high : ∀i,a i ≤ 2^(i.val+1)) :
    StrictMono a := by
  intro i j h
  have q : 2^(i.val+1) ≤ (2:ℕ)^j.val := Nat.pow_le_pow_right (by decide) h
  exact (high i).trans_lt (q.trans_lt (low j))
theorem distinct_count {p n : ℕ} (a : Fin p→ℕ) (b : Fin n→ℕ)
    (low : ∀i,2^i.val < a i) (high : ∀i,a i ≤ 2^(i.val+1)) (later : ∀j,2^p < b j) :
    p+(Finset.univ.image b).card ≤ (Finset.univ.image (Fin.append a b)).card := by
  classical
  let H:=Finset.univ.image a
  let S:=Finset.univ.image b
  have dis : Disjoint H S := by
    apply Finset.disjoint_left.mpr
    intro v hv hw
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨j,_,e⟩:=Finset.mem_image.mp hw
    have edge := (high i).trans (Nat.pow_le_pow_right (by decide) i.isLt)
    exact (not_lt_of_ge edge) (e ▸ later j)
  have eq : Finset.univ.image (Fin.append a b)=H∪S := by
    ext v
    simp only [Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,H,S]
    constructor
    · rintro ⟨i,rfl⟩
      refine Fin.addCases ?_ ?_ i
      · intro j; exact Or.inl ⟨j,by simp⟩
      · intro j; exact Or.inr ⟨j,by simp⟩
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩)
      · exact ⟨Fin.castAdd n i,by simp⟩
      · exact ⟨Fin.natAdd p j,by simp⟩
  have hc : H.card=p := by
    change (Finset.univ.image a).card=p
    rw [Finset.card_image_of_injective _ (bands_strict a low high).injective,Finset.card_univ,Fintype.card_fin]
  rw [eq,Finset.card_union_of_disjoint dis,hc]
noncomputable def pref (p : ℕ) : ℝ := ∑j∈Finset.range p, 1/((2:ℝ)^j+1)
theorem pref_succ (p : ℕ) : pref (p+1)=pref p+1/((2:ℝ)^p+1) := Finset.sum_range_succ ..
noncomputable def target (k : ℕ) : ℝ := pref (k-1)+1/(2:ℝ)^(k-1)
theorem tail_split (p n : ℕ) :
    pref p + LargeHead2742.tail ((2:ℝ)^p) n = target (p+n+1) := by
  induction n generalizing p with
  | zero => simp [LargeHead2742.tail,target]
  | succ n ih =>
    rw [LargeHead2742.tail,←add_assoc,←pref_succ,show 2*(2:ℝ)^p=2^(p+1) by ring,ih]
    congr 1; omega
theorem max_head {p : ℕ} (a : Fin p→ℕ) (sparse : ∀i,2^i.val < a i) :
    (∑i,(1:ℝ)/a i) ≤ pref p := by
  unfold pref; rw [←Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum; intro i _
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast (sparse i)
theorem empty_impossible {p k : ℕ} (pk : p ≤ k) (hk : 1 ≤ k) : pref p < target k := by
  have pre : Monotone pref := by
    apply monotone_nat_of_le_succ; intro i; rw [pref_succ]
    have h : (0:ℝ) ≤ 1/(2^i+1) := by positivity
    linarith only [h]
  apply (pre pk).trans_lt
  have ek : k=k-1+1 := by omega
  conv_lhs => rw [ek,pref_succ]
  unfold target
  have h : 1/((2:ℝ)^(k-1)+1) < 1/(2:ℝ)^(k-1) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  linarith only [h]
end DyadicCut2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace LargeHead2742
def quotient (x a : ℕ) := (a+x-1)/x
theorem at_least_three {x a : ℕ} (hx : 0 < x) (ha : 2*x+1 ≤ a) : 3 ≤ quotient x a := by
  change 3 ≤ (a+x-1)/x
  apply (Nat.le_div_iff_mul_le hx).mpr
  omega
theorem point {x a j : ℕ} (hx : 0 < x) (ha : 0 < a) (hj : 1 ≤ j) (hq : j ≤ quotient x a) :
    (((j:ℝ)-1)*x+1)/j * (1/(a:ℝ)) ≤ 1/(quotient x a:ℝ) := by
  let q:=quotient x a
  have qpos : 0 < q := Nat.zero_lt_one.trans_le (hj.trans hq)
  have posq : (0:ℝ) < q := by exact_mod_cast qpos
  have posa : (0:ℝ) < a := by exact_mod_cast ha
  have posj : (0:ℝ) < j := by exact_mod_cast Nat.zero_lt_one.trans_le hj
  have rx : (1:ℝ) ≤ x := by exact_mod_cast hx
  have jq : (j:ℝ) ≤ q := by exact_mod_cast hq
  have h := Nat.div_mul_le_self (a+x-1) x
  have natBound : q*x+1 ≤ a+x := by change (a+x-1)/x*x+1 ≤ a+x; omega
  have bound : (q:ℝ)*x+1 ≤ (a:ℝ)+x := by exact_mod_cast natBound
  have cross : (((j:ℝ)-1)*x+1)*q ≤ j*a := by
    have step:=mul_le_mul_of_nonneg_left bound posj.le
    nlinarith only [step,mul_nonneg (sub_nonneg.mpr rx) (sub_nonneg.mpr jq)]
  rw [div_mul_div_comm, mul_one]
  apply (div_le_div_iff₀ (mul_pos posj posa) posq).mpr
  simpa only [one_mul] using cross
theorem bound_all {n x : ℕ} (a : Fin n→ℕ) (hx : 0 < x) (large : ∀i,2*x+1 ≤ a i) :
    ((2*(x:ℝ)+1)/3)*(∑i,(1:ℝ)/a i) ≤ ∑i,(1:ℝ)/quotient x (a i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h:=point hx (by have := large i; omega : 0 < a i) (by decide : 1 ≤ 3) (at_least_three hx (large i))
  norm_num at h ⊢; exact h
theorem two_bound {n x : ℕ} (a : Fin n→ℕ) (hx : 4 ≤ x) (large : ∀i,2*x+1 ≤ a i)
    (raw : tail x 1 ≤ ∑ i,(1:ℝ)/a i) :
    (1:ℝ) ≤ ∑i,(1:ℝ)/quotient x (a i) := by
  classical
  by_contra! short
  let q:=fun i=>quotient x (a i)
  let s:=Finset.univ.filter fun i=>q i=3
  have xp : 0 < x := by omega
  have xr : (0:ℝ) < x := by exact_mod_cast xp
  have qpos i : 0 < q i := by have := at_least_three xp (large i); dsimp [q]; omega
  have ineq : (s.card:ℝ)/3 ≤ ∑i,(1:ℝ)/q i := by
    calc
      _ = ∑i∈s,(1:ℝ)/q i := by
        trans ∑ _i∈s,(1:ℝ)/3
        · simp [div_eq_mul_inv]
        · apply Finset.sum_congr rfl; intro i hi; have hit := (Finset.mem_filter.mp hi).2; rw [hit]; norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have count : (s.card:ℝ) ≤ 2 := by
    have lt : (s.card:ℝ) < 3 := by change (∑i,(1:ℝ)/q i) < 1 at short; linarith
    have lim : s.card < 3 := by exact_mod_cast lt
    exact_mod_cast (show s.card ≤ 2 by omega)
  let K : ℝ := 4/(3*x+1)
  let delta : ℝ := 1/(2*x+1)-K/3
  have kp : 0 < K := by dsimp [K]; positivity
  have dp : 0 ≤ delta := by
    dsimp [delta,K]
    rw [sub_nonneg,div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [show (1:ℝ) ≤ x by exact_mod_cast xp]
  have each (i) : (1:ℝ)/a i ≤ K*(1/(q i:ℝ))+(if q i=3 then delta else 0) := by
    have ap : (0:ℝ) < a i := by exact_mod_cast (show 0 < a i by have := large i; omega)
    by_cases h : q i=3
    · rw [if_pos h,h]; dsimp [delta]
      have A : (2*(x:ℝ)+1) ≤ a i := by exact_mod_cast large i
      have rate := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 2*x+1) A
      calc
        _ ≤ _ := rate
        _ = _ := by push_cast; ring
    · rw [if_neg h,add_zero]
      have four : 4 ≤ q i := by have z:=at_least_three xp (large i); change 3 ≤ q i at z; omega
      have w := point xp (by exact_mod_cast ap) (by decide : 1 ≤ 4) four
      have Kinv : K*((3*(x:ℝ)+1)/4)=1 := by dsimp [K]; field_simp <;> ring
      have mult:=mul_le_mul_of_nonneg_left w kp.le
      norm_num at mult
      rw [←mul_assoc,Kinv,one_mul] at mult
      simpa [one_div,q] using mult
  have total := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (Fin n)))=>each i)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter] at total
  have qshort : K*(∑i,(1:ℝ)/q i) < K := by simpa using mul_lt_mul_of_pos_left short kp
  have inc:=mul_le_mul_of_nonneg_right count dp
  have eq : K+2*delta=2/(2*(x:ℝ)+1)+4/(3*(3*x+1)) := by dsimp [K,delta]; field_simp <;> ring
  have finish := two_raw (x:ℝ) (by exact_mod_cast hx)
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  change _ ≤ _+(s.card:ℝ)*delta at total
  linarith
end LargeHead2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace LargeHead2742
theorem lift_compressed {p n : ℕ} (head : Fin p→ℕ) (a : Fin n→ℕ) (hs : ∀i,head i ≤ 2^(i.val+1))
    (schedule : pinwheel_cover_schedulable (fun i=>quotient (2^p) (a i))) :
    pinwheel_cover_schedulable (Fin.append head a) := by
  let x : ℕ := 2^p
  have xp : 0 < x := by dsimp [x]; positivity
  apply pinwheel_cover_merge_partial_and_indexed_schedule head (fun i=>quotient x (a i)) a
    (fun j=>x*j) (fun _ _ h=>Nat.mul_lt_mul_of_pos_left h xp) (DyadicSchedule2742.assign p)
  · exact DyadicSchedule2742.unused p
  · intro t u i tu ht hu; exact (hs i).trans (DyadicSchedule2742.spacing p t u i tu ht hu)
  · intro i j l jl step
    have m:=Nat.mod_add_div (a i+x-1) x
    have rem:=Nat.mod_lt (a i+x-1) xp
    have ub : a i ≤ x*quotient x (a i) := by unfold quotient; omega
    have h:=Nat.mul_le_mul_left x step
    rw [Nat.mul_sub_left_distrib] at h; exact ub.trans h
  · exact schedule

end LargeHead2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace DyadicCut2742
noncomputable def density {n : ℕ} (a : Fin n→ℕ) : ℝ := ∑i,(1:ℝ)/a i
def Guarantee (k : ℕ) (t : ℝ) : Prop := ∀ n (a : Fin n→ℕ), (∀i,0 < a i) →
    (Finset.univ.image a).card ≤ k → t ≤ density a → pinwheel_cover_schedulable a
def NoTwo (k : ℕ) : Prop := ∀ n (a : Fin n→ℕ), (∀i,3 ≤ a i) → (Finset.univ.image a).card≤k → target k ≤ density a → pinwheel_cover_schedulable a
theorem embed {n m : ℕ} (a : Fin n→ℕ) (b : Fin m→ℕ) (e : Fin n→Fin m)
    (inj : Function.Injective e) (cond : ∀i,b (e i) ≤ a i) (sc : pinwheel_cover_schedulable a) :
    pinwheel_cover_schedulable b := by
  obtain ⟨f,h⟩:=sc
  exact ⟨fun t=>e (f t),fun t u lt eq=>(cond (f t)).trans (h t u lt (inj eq))⟩
theorem miss_head {p n : ℕ} (head : Fin p→ℕ) (a : Fin n→ℕ) (hs : ∀i,head i ≤ 2^(i.val+1))
    (j : Fin p) (dense : head j ≤ 2^j.val) : pinwheel_cover_schedulable (Fin.append head a) := by
  let h : j.val ≤ p := j.isLt.le
  let first := fun i : Fin j.val => head (Fin.castLE h i)
  have sc:= DyadicSchedule2742.last_team j.val (head j) 1 first
    (fun i=>hs (Fin.castLE h i)) (by decide) (by simpa using dense)
  let e : Fin (j.val+1)→Fin (p+n) := Fin.castLE (by omega)
  apply embed _ _ e (by intro l m eq; exact Fin.ext (congrArg (fun j : Fin (p+n)=>j.val) eq)) _ sc
  intro i; refine Fin.addCases ?_ ?_ i
  · intro v
    have eq : e (v.castAdd 1)=(Fin.castLE h v).castAdd n := Fin.ext rfl
    simp [eq,first]
  · intro v; have vz : v=0 := Subsingleton.elim ..; subst v
    have eq : e (Fin.natAdd j.val 0)=j.castAdd n := by apply Fin.ext; simp [e]
    simp [eq]
theorem one_tail {p n : ℕ} (head : Fin p→ℕ) (a : Fin n→ℕ) (hs : ∀i,head i ≤ 2^(i.val+1))
    (ap : ∀i,0 < a i) (k : (Finset.univ.image a).card ≤ 1) (D : (1:ℝ)/(2^p) ≤ density a) :
    pinwheel_cover_schedulable (Fin.append head a) := by
  classical
  have nn : 0 < n := by
    by_contra! h
    have e : n=0 := by omega
    subst n
    simp [density] at D
    exact (not_le_of_gt (by positivity)) D
  let c:=a ⟨0,nn⟩
  have const (i) : a i=c := Finset.card_le_one.mp k _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) _
    (Finset.mem_image_of_mem _ (Finset.mem_univ (⟨0,nn⟩ : Fin n)))
  have ce : a=(fun _=>c) := funext const
  have cp : 0 < c := ap _
  have bound : c ≤ 2^p*n := by
    have rr : (0:ℝ) < c := by exact_mod_cast cp
    have pp : (0:ℝ) < (2:ℝ)^p := by positivity
    have den : (1:ℝ)/(2^p) ≤ (n:ℝ)/c := by simpa [density,ce,div_eq_mul_inv] using D
    have h:= (div_le_div_iff₀ pp rr).mp den
    simp only [one_mul] at h
    rw [mul_comm] at h; exact_mod_cast h
  rw [ce]; exact DyadicSchedule2742.last_team p c n head hs nn bound
theorem sparse {p n k : ℕ} (hp : 1 ≤ p) (hk : 4 ≤ k) (head : Fin p→ℕ) (a : Fin n→ℕ)
    (hs : ∀i,head i ≤ 2^(i.val+1)) (lo : ∀i,2^i.val < head i) (large : ∀i,2*(2^p)+1 ≤ a i)
    (card : (Finset.univ.image (Fin.append head a)).card ≤ k)
    (D : target k ≤ density (Fin.append head a))
    (noTwo : ∀ j,2≤j → j≤k → NoTwo j) :
    pinwheel_cover_schedulable (Fin.append head a) := by
  classical
  have apert (i) : 0 < a i := by have :=large i; omega
  have counts := (distinct_count head a lo hs (fun i=>by have :=large i; omega)).trans card
  have pk : p ≤ k := by omega
  have D' : target k ≤ density head+density a := by simpa [density,Fin.sum_univ_add] using D
  have front : density head ≤ pref p := max_head head lo
  have nn : 0 < n := by
    by_contra! h
    have e : n=0 := by omega
    subst n
    have z : density a=0 := by simp [density]
    have bad:=empty_impossible pk (by omega); linarith
  have nz : 0 < (Finset.univ.image a).card := Finset.card_pos.mpr
    ⟨_,Finset.mem_image_of_mem a (Finset.mem_univ (⟨0,nn⟩ : Fin n))⟩
  let r:=k-p
  have rpos : 0 < r := by dsimp [r]; omega
  have pr : p+r=k := by dsimp [r]; omega
  have rd := tail_split p (r-1)
  rw [show p+(r-1)+1=k by omega] at rd
  have tailD : LargeHead2742.tail ((2:ℝ)^p) (r-1) ≤ density a := by linarith
  by_cases one : r=1
  · apply one_tail head a hs apert (by omega)
    simpa [one,LargeHead2742.tail] using tailD
  have qr : 2 ≤ r := by omega
  let X : ℕ := 2^p
  have xp : 0 < X := by dsimp [X]; positivity
  have largeX (i) : 2*X+1≤a i := large i
  let q:=fun i=>LargeHead2742.quotient X (a i)
  have cq (i) : 3≤q i := LargeHead2742.at_least_three xp (largeX i)
  have sub : (Finset.univ.image q).card ≤ r := by
    have eq : Finset.univ.image q=(Finset.univ.image a).image (LargeHead2742.quotient X) := by
      rw [Finset.image_image]; rfl
    rw [eq]; exact Finset.card_image_le.trans (by omega)
  have twoX : 2≤X := Nat.pow_le_pow_right (by decide : 0<2) hp
  have castX : (X:ℝ)=(2:ℝ)^p := by simp [X]
  have tailX : LargeHead2742.tail X (r-1) ≤ density a := by rwa [castX]
  apply LargeHead2742.lift_compressed head a hs
  apply noTwo r qr (by omega) n q cq sub
  by_cases e : r=2
  · have pp : 2≤p := by omega
    have four : 4≤X := Nat.pow_le_pow_right (by decide : 0<2) pp
    have h1 : LargeHead2742.tail X 1 ≤ density a := by simpa [e] using tailX
    have h2 := LargeHead2742.two_bound a four largeX h1
    norm_num [target,pref,e,Finset.sum_range_succ,density,q] at h2 ⊢
    exact h2
  have rn : 2≤r-1 := by omega
  have ds:=LargeHead2742.bound_all a xp largeX
  have X2 : (2:ℝ)≤X := by exact_mod_cast twoX
  have Kpos : 0≤(2*(X:ℝ)+1)/3 := by positivity
  have cmp:=LargeHead2742.finite_tail_margin (X:ℝ) X2 (r-1) rn
  have eq : LargeHead2742.tail 1 (r-1)=target r := by
    have s:=tail_split 0 (r-1)
    simp only [zero_add] at s
    rw [show r-1+1=r by omega] at s
    simpa [pref] using s
  rw [←eq]
  exact cmp.trans ((mul_le_mul_of_nonneg_left tailX Kpos).trans ds)
end DyadicCut2742
end
section
set_option Elab.async false
set_option autoImplicit false
namespace DyadicCut2742
theorem sorted_reduction (k : ℕ) (hk : 4 ≤ k) (noTwo : ∀j,2≤j → j≤k → NoTwo j)
    {m : ℕ} (a : Fin m→ℕ) (ord : Monotone a) (hc : (Finset.univ.image a).card ≤ k)
    (hd : target k ≤ density a) : pinwheel_cover_schedulable a := by
  classical
  obtain ⟨p,pm,headOK,tailOK⟩:=cut a ord
  by_cases p0 : p=0
  · apply noTwo k (by omega) le_rfl m a _ hc hd
    intro i
    have h : 2<a i := by simpa [p0] using tailOK i (by omega)
    omega
  obtain ⟨n,rfl⟩:=Nat.exists_eq_add_of_le pm
  let head (i : Fin p) := a (i.castAdd n)
  let tail (i : Fin n) := a (i.natAdd p)
  have eq : Fin.append head tail=a := by
    funext i; refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [head,tail]
  have hs (i) : head i ≤ 2^(i.val+1) := headOK i
  have later (j : Fin n) : 2*2^p+1 ≤ tail j := by
    have h:= tailOK (j.natAdd p) (by simp)
    simpa [tail,pow_succ,Nat.mul_comm] using h
  rw [←eq] at hd hc ⊢
  by_cases short : ∃j, head j ≤ 2^j.val
  · obtain ⟨j,h⟩:=short; exact miss_head head tail hs j h
  push Not at short
  exact sparse (by omega) hk head tail hs short later hc hd noTwo
theorem reduction (k : ℕ) (hk : 4 ≤ k) (noTwo : ∀j,2≤j → j≤k → NoTwo j) :
    Guarantee k (target k) := by
  classical
  intro m a _ hc hd
  let e:=Tuple.sort a
  let b := a ∘ e
  apply embed b a e e.injective (fun _=>le_rfl)
  apply sorted_reduction k hk noTwo b (Tuple.monotone_sort a)
  · have eq : Finset.univ.image b=Finset.univ.image a := by
      change Finset.univ.image (a ∘ e)=_
      rw [←Finset.image_image, Finset.image_univ_of_surjective e.surjective]
    rwa [eq]
  · have he := Equiv.sum_comp e (fun j=>(1:ℝ)/a j)
    change target k ≤ ∑ j,(1:ℝ)/a (e j)
    rw [he]
    exact hd

end DyadicCut2742
end

theorem pinwheel_distinct_period_upper_bound_reduces_to_no_two (k : ℕ) (hk : 4 ≤ k)
    (noTwo : ∀ j : ℕ, 2 ≤ j → j ≤ k → ∀ n (a : Fin n → ℕ), (∀ i, 3 ≤ a i) →
      (Finset.univ.image a).card ≤ j →
      (∑ l ∈ Finset.range (j-1), 1/((2 : ℝ)^l+1)) + 1/(2 : ℝ)^(j-1) ≤
        ∑ i, (1 : ℝ)/a i → pinwheel_cover_schedulable a)
    (n : ℕ) (a : Fin n → ℕ) (hp : ∀ i, 0 < a i) (hc : (Finset.univ.image a).card ≤ k)
    (hd : (∑ l ∈ Finset.range (k-1), 1/((2 : ℝ)^l+1)) + 1/(2 : ℝ)^(k-1) ≤
      ∑ i, (1 : ℝ)/a i) : pinwheel_cover_schedulable a := by
  exact DyadicCut2742.reduction k hk noTwo n a hp hc hd
