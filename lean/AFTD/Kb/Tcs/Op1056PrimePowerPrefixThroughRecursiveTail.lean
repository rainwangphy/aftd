import AFTD.Prelude
import AFTD.Kb.Tcs.Op1056SystematicBlockedFibre
import AFTD.Kb.Tcs.SimpleGraphPower
import AFTD.Kb.Tcs.SimpleGraphIsWellCovered
import AFTD.Kb.Tcs.CartesianProductCompleteGraphs
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.CslibSKIPolynomialEval

/-!
# op1056_prime_power_prefix_through_recursive_tail

Topic: combinatorics   Node: 6828a0ea0950

Provenance: original. Related work: Polynomial evaluations with derivative data and the multiplicity bound are standard; see https://theoryofcomputing.org/articles/v011a005/. OP-1056, https://arxiv.org/html/2611.03956 §5.2.

In a nondecreasing mixed product of length t with all alphabets at least two, let j be a zero-based index at least two. Assume a(j) ≤ Σ_{i<j}(a(i)−1), and for every k>j assume a(k) ≥ 1+Σ_{i<k}(a(i)−1). If there is a finite field of order Q such that j+2 ≤ Q ≤ a(j) and a(i) ≤ Q for every i<j, then the power at t minus j is not well-covered.
-/

open Polynomial in
private theorem op1056_polynomial_jet_systematic_code (t : ℕ) (a : Fin t → ℕ) (I : Finset (Fin t))
    (K : Type*) [Field K] [Fintype K] (v : Fin t → K) (m : Fin t → ℕ)
    (inj : Function.Injective (fun i => (v i,m i)))
    (hin : ∀ i∈I,m i=0 ∧ a i ≤ Fintype.card K)
    (hout : ∀ i∉I,Fintype.card K^(m i+1) ≤ a i ∨
      ∃ u∈I,v u=v i ∧ a u*Fintype.card K^(m i) ≤ a i) :
    ∃ F : ((i : I) → Fin (a i.val)) → ((i : Fin t) → Fin (a i)),
      (∀ x (i : I),F x i.val=x i) ∧ ∀ x y,x ≠ y → t-I.card < hammingDist (F x) (F y) := by
  classical
  let u := Fintype.equivFin K
  let P := (i : I) → Fin (a i.val)
  let val (x : P) (i : Fin t) : K := if hi : i∈I then u.symm (Fin.castLE (hin _ hi).2 (x ⟨i,hi⟩)) else 0
  have hv : Set.InjOn v I := by
    intro i hi j hj h; apply inj; exact Prod.ext h ((hin i hi).1.trans (hin j hj).1.symm)
  let p (x : P) := Lagrange.interpolate I v (val x)
  have interp (x : P) (i : Fin t) (hi : i∈I) : (p x).eval (v i)=val x i :=
    Lagrange.eval_interpolate_at_node _ hv hi
  let jet (w : Polynomial K) (i : Fin t) (d : Fin (m i+1)) := (w.comp (X+C (v i))).coeff d.val
  have zero (w : Polynomial K) (i : Fin t) : (w.comp (X+C (v i))).coeff 0=w.eval (v i) := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp]; simp
  have pack (i : Fin t) (hi : i∉I) :
      ∃ f : P → Fin (a i),∀ x y,f x=f y → jet (p x) i=jet (p y) i := by
    rcases hout i hi with cap|⟨w,hw,hv',cap⟩
    · let enc := Fintype.equivFin (Fin (m i+1) → K)
      have fit : Fintype.card (Fin (m i+1) → K) ≤ a i := by simpa using cap
      refine ⟨fun x => Fin.castLE fit (enc (jet (p x) i)),?_⟩
      intro x y e; exact enc.injective (Fin.ext (congrArg (fun z : Fin (a i) => z.val) e))
    · let enc := Fintype.equivFin (Fin (a w) × (Fin (m i) → K))
      let g (x : P) : Fin (a w) × (Fin (m i) → K) := (x ⟨w,hw⟩,fun d => jet (p x) i d.succ)
      have fit : Fintype.card (Fin (a w) × (Fin (m i) → K)) ≤ a i := by simpa using cap
      refine ⟨fun x => Fin.castLE fit (enc (g x)),?_⟩
      intro x y e
      have H : g x=g y := enc.injective (Fin.ext (congrArg (fun z : Fin (a i) => z.val) e))
      funext d; refine Fin.cases ?_ (fun l => ?_) d
      · have h : x ⟨w,hw⟩=y ⟨w,hw⟩ := congrArg Prod.fst H
        change ((p x).comp _).coeff 0=((p y).comp _).coeff 0
        rw [zero,zero,←hv',interp _ _ hw,interp _ _ hw]; simp [val,hw,h]
      · exact congrFun (congrArg Prod.snd H) l
  let F (x : P) (i : Fin t) : Fin (a i) := if hi : i∈I then x ⟨i,hi⟩ else (pack i hi).choose x
  have hF (x : P) (i : I) : F x i.val=x i := by simp [F,i.property]
  have agree (x y : P) (i : Fin t) (he : F x i=F y i) : jet (p x) i=jet (p y) i := by
    by_cases hi : i∈I
    · have h : x ⟨i,hi⟩=y ⟨i,hi⟩ := by simpa [F,hi] using he
      funext d; have hd : d.val=0 := by have h' := d.isLt; have hm := (hin i hi).1; omega
      dsimp [jet]; rw [hd,zero,zero,interp _ _ hi,interp _ _ hi]
      simp [val,hi,h]
    · exact (pack i hi).choose_spec x y (by simpa [F,hi] using he)
  refine ⟨F,hF,?_⟩
  intro x y ne
  let D := p x-p y
  have nz : D ≠ 0 := by
    intro h; apply ne; funext i
    have e := sub_eq_zero.mp (show p x-p y=0 from h)
    have hh := congrArg (fun w : Polynomial K => w.eval (v i.val)) e
    change (p x).eval _=(p y).eval _ at hh
    rw [interp _ _ i.property,interp _ _ i.property] at hh
    simp only [val,dif_pos i.property,Equiv.apply_eq_iff_eq] at hh
    apply Fin.ext; exact congrArg (fun z : Fin (Fintype.card K) => z.val) hh
  let J := Finset.univ.filter (fun i => F x i=F y i)
  have mult (i : J) : m i.val < D.roots.count (v i.val) := by
    have he := agree _ _ i.val (Finset.mem_filter.mp i.property).2
    rw [Polynomial.count_roots]
    apply (Polynomial.le_rootMultiplicity_iff nz).mpr
    apply Polynomial.X_sub_C_pow_dvd_iff.mpr
    apply Polynomial.X_pow_dvd_iff.mpr
    intro n hn
    have hh := congrFun he (⟨n,hn⟩ : Fin (m i.val+1))
    change ((p x-p y).comp _).coeff _=0
    rw [Polynomial.sub_comp,Polynomial.coeff_sub]; exact sub_eq_zero.mpr hh
  let R := D.roots.toFinset
  have mem (i : J) : v i.val∈R := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt (mult i)))
  let S := (Σ z : R,Fin (D.roots.count z.val))
  let g (i : J) : S := ⟨⟨v i.val,mem i⟩,⟨m i.val,mult i⟩⟩
  have gi : Function.Injective g := by
    intro i j h; apply Subtype.ext; apply inj
    exact Prod.ext (congrArg (fun z : S => z.1.val) h) (congrArg (fun z : S => z.2.val) h)
  have card : Fintype.card S=D.roots.card := by
    change Fintype.card (Σ z : R,Fin (D.roots.count z.val))=_
    rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
    rw [R.sum_coe_sort (fun z => D.roots.count z)]; exact D.roots.toFinset_sum_count_eq
  have lc := Fintype.card_le_of_injective g gi
  rw [card,Fintype.card_coe] at lc
  have deg : D.natDegree < I.card := (Polynomial.natDegree_lt_iff_degree_lt nz).mpr
    ((Polynomial.degree_sub_le _ _).trans_lt (max_lt (Lagrange.degree_interpolate_lt _ hv) (Lagrange.degree_interpolate_lt _ hv)))
  have small := (lc.trans (Polynomial.card_roots' D)).trans_lt deg
  have sum := Finset.card_filter_add_card_filter_not (s:=(Finset.univ : Finset (Fin t))) (fun i => F x i=F y i)
  change J.card+hammingDist (F x) (F y)=_ at sum
  simp only [Finset.card_univ,Fintype.card_fin] at sum
  have boundI := Finset.card_le_univ I
  simp only [Fintype.card_fin] at boundI
  omega

namespace WCPJetTail
private theorem growth (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k) :
    ∀ k,j < k → 2^(k.val-j.val-1)*((∑ i∈Finset.Iio j,(a i-1))+(a j-1))+1 ≤ a k := by
  let S (i : Fin t) := ∑ l∈Finset.Iio i,(a l-1)
  have sum (i k : Fin t) (h : k.val=i.val+1) : S k=S i+(a i-1) := by
    have he : Finset.Iio k=insert i (Finset.Iio i) := by
      ext l; simp only [Finset.mem_Iio,Finset.mem_insert]; change (l.val < k.val) ↔ l=i ∨ l.val < i.val; rw [←Fin.val_inj]; omega
    dsimp [S]; rw [he,Finset.sum_insert (by simp),add_comm]
  have H : ∀ s (k : Fin t),k.val=j.val+1+s → 2^s*(S j+(a j-1)) ≤ S k := by
    intro s; induction s with
    | zero => intro k hk; simpa [sum j k (by omega)]
    | succ s ih =>
      intro k hk; let i : Fin t := ⟨j.val+1+s,by omega⟩
      have hi : j < i := by change j.val < j.val+1+s; omega
      have h1 := ih i rfl; have h2 : 1+S i ≤ a i := tail i hi
      rw [sum i k (by dsimp [i]; omega),pow_succ]; nlinarith [show S i ≤ a i-1 by omega]
  intro k hk
  have e : k.val=j.val+1+(k.val-j.val-1) := by change j.val < k.val at hk; omega
  have h := H _ _ e; have bound := tail k hk; dsimp only [S] at h; omega

private theorem geometric (j Q r : ℕ) (hj : 2 ≤ j) (hq : j+2 ≤ Q) (hr : r < j) :
    Q ≤ 2^(Q-j-1+r)*(j-r) := by
  have h1 (k : ℕ) (hk : 1 ≤ k) : j+k+1 ≤ 2^k*j := by
    induction k,hk using Nat.le_induction with
    | base => norm_num; omega
    | succ k hk ih => rw [pow_succ]; nlinarith [ih]
  have h2 : ∀ r u : ℕ,1 ≤ u → r+u ≤ 2^r*u := by
    intro r; induction r with
    | zero => simp
    | succ r ih => intro u hu; have h := ih u hu; rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n:=r)]
  have t1 := h1 (Q-j-1) (by omega)
  have t2 := h2 r (j-r) (by omega)
  have h3 := Nat.mul_le_mul_left (2^(Q-j-1)) t2
  rw [show r+(j-r)=j by omega] at h3
  rw [pow_add,mul_assoc]; omega

private theorem cost (j Q D r m b : ℕ) (hq : j+2 ≤ Q) (hj : 2 ≤ j) (hD : Q ≤ D)
    (hb : if r < j then (j-r)*b ≤ D else True) :
    (if r < j then b else Q)*Q^(m+1) ≤ 2^(Q*(m+1)+r-j-1)*D := by
  have base : (if r < j then b else Q)*Q ≤ 2^(Q-j-1+r)*D := by
    by_cases h : r < j
    · simp only [if_pos h] at hb ⊢
      have h1 := Nat.mul_le_mul_left b (geometric j Q r hj hq h)
      calc b*Q ≤ b*(2^(Q-j-1+r)*(j-r)) := h1
           _ = 2^(Q-j-1+r)*((j-r)*b) := by ring
           _ ≤ _ := Nat.mul_le_mul_left _ hb
    · simp only [if_neg h]; have e : Q-1 ≤ Q-j-1+r := by omega
      have h1 : Q ≤ 2^(Q-1) := by have := (Q-1).lt_two_pow_self; omega
      exact Nat.mul_le_mul (h1.trans (Nat.pow_le_pow_right (by decide) e)) hD
  have pm : Q^m ≤ 2^(Q*m) := by rw [pow_mul]; exact Nat.pow_le_pow_left (Q.lt_two_pow_self.le) _
  have exp : Q*(m+1)+r-j-1=(Q-j-1+r)+Q*m := by rw [Nat.mul_add,Nat.mul_one]; omega
  rw [exp,pow_add (2:ℕ) (Q-j-1+r) (Q*m),pow_succ Q m]
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul base pm

end WCPJetTail

theorem op1056_prime_power_prefix_through_recursive_tail (t : ℕ) (a : Fin t → ℕ) (j : Fin t)
    (ha : ∀ i,2 ≤ a i) (mono : Monotone a) (hj : 2 ≤ j.val)
    (fail : a j ≤ ∑ i∈Finset.Iio j,(a i-1))
    (tail : ∀ k,j < k → 1+∑ i∈Finset.Iio k,(a i-1) ≤ a k)
    (K : Type*) [Field K] [Fintype K] (size : j.val+2 ≤ Fintype.card K)
    (hin : ∀ i,i < j → a i ≤ Fintype.card K) (hout : Fintype.card K ≤ a j) :
    ¬simple_graph_is_well_covered (simple_graph_power (cartesian_product_complete_graphs a) (t-j.val)) := by
  classical
  let Q := Fintype.card K
  have Qpos : 0 < Q := Fintype.card_pos
  let u := Fintype.equivFin K
  let v (i : Fin t) := u.symm (⟨i.val%Q,Nat.mod_lt _ Qpos⟩ : Fin Q)
  let m (i : Fin t) := i.val/Q
  have inj : Function.Injective (fun i => (v i,m i)) := by
    intro i k e
    have h1 := congrArg Fin.val (u.symm.injective (congrArg Prod.fst e))
    have h2 := congrArg Prod.snd e
    change i.val%Q=k.val%Q at h1; change i.val/Q=k.val/Q at h2
    apply Fin.ext
    calc i.val = i.val%Q+Q*(i.val/Q) := (Nat.mod_add_div _ _).symm
         _ = k.val%Q+Q*(k.val/Q) := by rw [h1,h2]
         _ = k.val := Nat.mod_add_div _ _
  let D := (∑ i∈Finset.Iio j,(a i-1))+(a j-1)
  have Qle : Q ≤ D := by dsimp [D,Q]; have := ha j; omega
  have ge (i : Fin t) (hi : i∉Finset.Iio j) : a j ≤ a i := mono (le_of_not_gt (by simpa using hi))
  have cap (i : Fin t) (hi : i∉Finset.Iio j) : Q^(m i+1) ≤ a i ∨
      ∃ w∈Finset.Iio j,v w=v i ∧ a w*Q^(m i) ≤ a i := by
    by_cases low : i.val < Q
    · left; have he : m i=0 := Nat.div_eq_of_lt low; simpa [he] using hout.trans (ge i hi)
    let r := i.val%Q
    have hr : r < Q := Nat.mod_lt _ Qpos
    have mp : 0 < m i := Nat.div_pos (by omega) Qpos
    let z := m i-1
    have mz : m i=z+1 := by dsimp [z]; omega
    have ie : i.val=Q*(z+1)+r := by rw [←mz]; exact (Nat.div_add_mod _ _).symm
    have ji : j < i := by change j.val < i.val; change j.val+2 ≤ Q at size; omega
    have grow := WCPJetTail.growth t a j tail i ji
    change 2^(i.val-j.val-1)*D+1 ≤ a i at grow
    by_cases small : r < j.val
    · right; let w : Fin t := ⟨r,by omega⟩
      have wj : w < j := small
      have g : (j.val-r)*(a w-1) ≤ ∑ i∈Finset.Iio j,(a i-1) := by
        calc (j.val-r)*(a w-1) = ∑ _∈Finset.Ico w j,(a w-1) := by simp [Fin.card_Ico,w]
             _ ≤ ∑ l∈Finset.Ico w j,(a l-1) := Finset.sum_le_sum (fun l hl => Nat.sub_le_sub_right (mono (Finset.mem_Ico.mp hl).1) _)
             _ ≤ _ := Finset.sum_le_sum_of_subset (fun l hl => Finset.mem_Iio.mpr (Finset.mem_Ico.mp hl).2)
      have hsum : (j.val-r)*a w ≤ D := by
        have e : a w=(a w-1)+1 := by have := ha w; omega
        conv_lhs => rw [e,Nat.mul_add,Nat.mul_one]
        dsimp [D]; change j.val+2 ≤ Q at size; change Q ≤ a j at hout; omega
      have h := WCPJetTail.cost j.val Q D r z (a w) size hj Qle (by simpa [small])
      simp only [if_pos small] at h
      rw [←ie,←mz] at h
      refine ⟨w,Finset.mem_Iio.mpr wj,?_,by omega⟩
      apply congrArg u.symm; apply Fin.ext; exact Nat.mod_eq_of_lt hr
    · left
      have h := WCPJetTail.cost j.val Q D r z 0 size hj Qle (by simp [small])
      simp only [if_neg small] at h
      rw [←ie,←mz] at h
      rw [pow_succ,mul_comm]; omega
  obtain ⟨F,hF,hs⟩ := op1056_polynomial_jet_systematic_code t a (Finset.Iio j) K v m inj
    (by intro i hi; have h := Finset.mem_Iio.mp hi; change i.val < j.val at h
        exact ⟨Nat.div_eq_of_lt (by change j.val+2 ≤ Q at size; omega),hin i h⟩) cap
  simpa using op1056_systematic_blocked_fibre t a ha (Finset.Iio j) j (by simp) ge fail F hF hs
