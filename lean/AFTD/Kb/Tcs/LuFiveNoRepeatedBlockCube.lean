import AFTD.Prelude
import AFTD.Kb.Tcs.LuReflectedHalvesIff
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.LuExactSplitWindows
import AFTD.Kb.Tcs.LuInterpolationData

/-!
# lu_five_no_repeated_block_cube

Topic: graphs   Node: 5c54ef50e961

Provenance: helper lemma. OP-3475, Conjecture 1 of arXiv:2612.15984. Obstruction on the route to lu_five_ternary_runs. Experiment 66073, extending the equal-determinant obstruction after 65112. Uses the leading bounds from lu_reflected_halves_iff.

Let w be a pure nonzero Jacobi word over the field of order five of length n at least three. For any word z of the same length, concatenating w,w,z never gives a pure nonzero word. This rules out a ternary substitution even with arbitrary determinant and arbitrary third block. Lengths one and two admit exceptions in experiment 66073.
-/

set_option maxHeartbeats 450000
set_option maxRecDepth 4600
local instance luRepeatFive : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace LURepeat
open LUEnds Polynomial Matrix LUCurve LUHeads
noncomputable section
abbrev K := ZMod 5
abbrev T (l : List K) := prod X C l
abbrev Mat := Two K[X]
variable {w z : List K} {n : ℕ}

lemma diff (A B : Mat) :
    (A*A*B).trace = (A.trace^2-A.det)*B.trace -
      A.trace*(A.det+B.det-(A-B).det) := by
  simp only [trace_fin_two,det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  ring

def cond (w z : List K) := (T w-T z).det=C (2*w.prod+z.prod)

lemma necessary (hn : 0<n) (hw : w.length=n) (hz : z.length=n) (nw : w.prod≠0)
    (u : (T w).trace=X^n) (h : (T w*T w*T z).trace=X^(3*n)) :
    (T z).trace=X^n ∧ cond w z := by
  have a : (T w).det=C w.prod := LUTight.determinant w
  have b : (T z).det=C z.prod := LUTight.determinant z
  rw [diff,u,a,b,Nat.mul_comm 3,pow_mul] at h
  have d : X^n ∣ C w.prod*((T z).trace-X^n) := by
    refine ⟨X^n*(T z).trace-2*C w.prod-C z.prod+(T w-T z).det-(X^n)^2,?_⟩
    linear_combination -h
  have d' := (prime_X (R:=K)).pow_dvd_of_dvd_mul_left n
    (show ¬ X ∣ C w.prod by simp [X_dvd_iff,nw]) d
  obtain ⟨l,_,_,g,_⟩ := LUTight.top (w:=z) (by intro e;simp [e] at hz;omega)
  rw [hz] at l g
  have tr : (T z).trace=X^n := by
    apply sub_eq_zero.mp
    apply from_low _ (degree_X_pow n) d'
    rw [trace_fin_two,add_sub_right_comm]
    exact (add_low l g).mono (by omega)
  refine ⟨tr,?_⟩
  rw [tr] at h
  unfold cond
  apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (R:=K)))
  rw [map_add,map_mul,map_ofNat]
  linear_combination h

lemma bounds (e : w.length=n) (p : 0<n) :
    let A := T w
    Low (A 0 0-X^n) (n-1) ∧ Low (A 0 1) n ∧ Low (A 1 0) n ∧
    Low (A 1 1) (n-1) ∧ Low (X*A 1 0-X^n) (n-1) := by
  subst n
  exact LUTight.top (List.length_pos_iff.mp p)

lemma peak {p : K[X]} {c : K} (u : Low (p-C c * X^n) n) :
    p.natDegree  ≤  n ∧ p.coeff n=c := by
  have q (i : ℕ) (hi : n ≤ i) := u i hi
  constructor
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simpa only [coeff_sub,coeff_C_mul,coeff_X_pow,if_neg (by omega : i≠n),mul_zero,
      sub_zero] using q i (by omega)
  simpa [coeff_sub,coeff_C_mul,coeff_X_pow,sub_eq_zero] using q n le_rfl

lemma low_scale {p : K[X]} (h : Low p n) (a : K) : Low (C a * p) n := by
  intro i hi;rw [coeff_C_mul,h _ hi,mul_zero]

lemma rise {p : K[X]} (h : Low p n) : Low (X*p) (n+1) := by
  rintro (_|i) hi
  · omega
  rw [coeff_X_mul,h _ (by omega)]

def peel (a b : K) (A : Mat) : Mat :=
  !![-C a*(X*A 1 0 + A 1 1), C a*C b*A 1 0; X*A 0 0 + A 0 1, -C b*A 0 0]

lemma peeled (a b c d : K) (A B : Mat) :
    (gen X (C a)*A*gen X (C b)-gen X (C c)*B*gen X (C d)).det =
      (peel a b A - peel c d B).det := by
  simp only [peel,gen,det_fin_two,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two]
  simp
  ring

lemma outer (a b : K) (e : w.length=n) (p : 0<n) :
    let A := peel a b (T w)
    Low (A 0 0-C (-a)*X^n) n ∧ Low (A 0 1) n ∧
    Low (A 1 0-X^(n+1)) n ∧ Low (A 1 1-C (-b)*X^n) n := by
  obtain ⟨l,r,s,t,f⟩ := bounds e p
  simp only [peel,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  refine ⟨?_,by rw [mul_assoc];exact low_scale (low_scale s b) a,?_,?_⟩
  · rw [map_neg,←mul_sub,add_sub_right_comm,←map_neg]
    exact low_scale ((add_low f t).mono (by omega)) _
  · rw [pow_succ',add_sub_right_comm,←mul_sub]
    exact add_low ((rise l).mono (by omega)) r
  rw [map_neg,←mul_sub,←map_neg]
  exact low_scale (l.mono (by omega)) _

lemma apart {a b c d : K} (e : w.length=n) (f : z.length=n) (p : 0<n)
    (u : cond (a::(w++[b])) (c::(z++[d]))) : a=c ∨ b=d := by
  unfold cond T at u
  simp only [prod,cat,mul_one,←mul_assoc] at u
  rw [peeled] at u
  obtain ⟨l,r,s,t⟩ := outer a b e p
  obtain ⟨l',r',s',t'⟩ := outer c d f p
  let A := peel a b (T w)-peel c d (T z)
  have q : ∀ (i : Fin 2) (α β : K), Low (peel a b (T w) i i - C α * X^n) n →
      Low (peel c d (T z) i i - C β * X^n) n →
      (A i i).natDegree  ≤  n ∧ (A i i).coeff n = α-β := by
    intro i α β q₁ q₂
    apply peak
    simp only [A,Matrix.sub_apply,map_sub,sub_mul]
    rw [sub_sub_sub_comm]
    exact sub_low q₁ q₂
  obtain ⟨dl,cl⟩ := q 0 _ _ l l'
  obtain ⟨dt,ct⟩ := q 1 _ _ t t'
  have r0 : Low (A 0 1) n := sub_low r r'
  have s0 : Low (A 1 0) n := by
    have y := sub_low s s'
    rw [sub_sub_sub_cancel_right] at y
    exact y
  have bound {v : K[X]} (g : Low v n) : v.natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i hi => g i (by omega))
  have h : A.det.coeff (n+n)=0 := by
    unfold A T
    rw [u,coeff_C,if_neg (by omega)]
  rw [det_fin_two,coeff_sub,coeff_mul_add_eq_of_natDegree_le dl dt,
    coeff_mul_add_eq_of_natDegree_le (bound r0) (bound s0),cl,ct,r0 n le_rfl,zero_mul,
    sub_zero,mul_eq_zero] at h
  simpa only [sub_eq_zero,neg_inj] using h
lemma peel_left {a : K} (ha : a≠0) (h : cond (a::w) (a::z)) : cond w z := by
  unfold cond T at h ⊢
  rw [prod,prod,←mul_sub,det_mul,show (gen X (C a)).det=C a by simp [gen,det_fin_two],
    List.prod_cons,List.prod_cons,mul_left_comm (2:K),←mul_add,map_mul] at h
  exact mul_left_cancel₀ (C_ne_zero.mpr ha) h

lemma peel_right {a : K} (ha : a≠0) (h : cond (w++[a]) (z++[a])) : cond w z := by
  unfold cond T at h ⊢
  rw [cat,cat,←sub_mul,det_mul,prod,prod,mul_one,show (gen X (C a)).det=C a by simp [gen,det_fin_two],
    List.prod_append,List.prod_append,List.prod_singleton,←mul_assoc,←add_mul,map_mul] at h
  exact mul_right_cancel₀ (C_ne_zero.mpr ha) h

lemma unconsLast {l : List K} (h : l≠[]) : ∃ w b, l=w++[b] := by
  induction l using List.reverseRecOn with
  | nil => contradiction
  | append_singleton x a _ => exact ⟨x,a,rfl⟩

set_option maxHeartbeats 1200000 in
lemma cut (n : ℕ) (hn : 2 ≤ n) (hw : w.length=n) (hz : z.length=n)
    (nw : w.prod≠0) (u : cond w z) :
    ∃ (l r : List K) (a b c d : K), w=l++a::b::r ∧ z=l++c::d::r ∧ cond [a,b] [c,d] := by
  induction n using Nat.strong_induction_on generalizing w z with
  | h n ih =>
    rcases w with _|⟨a,x⟩
    · simp at hw;omega
    rcases z with _|⟨c,y⟩
    · simp at hz;omega
    simp only [List.length_cons] at hw hz
    obtain ⟨x,b,rfl⟩ := unconsLast (show x≠[] by
      intro e;simp [e] at hw;omega)
    obtain ⟨y,d,rfl⟩ := unconsLast (show y≠[] by
      intro e;simp [e] at hz;omega)
    simp only [List.length_append,List.length_cons,List.length_nil] at hw hz
    by_cases small : n=2
    · have xx : x=[] := List.length_eq_zero_iff.mp (by omega)
      have yy : y=[] := List.length_eq_zero_iff.mp (by omega)
      subst x;subst y
      exact ⟨[],[],a,b,c,d,rfl,rfl,u⟩
    rcases apart (w:=x) (z:=y) (n:=n-2) (by omega) (by omega) (by omega) u with e|e
    · subst c
      rw [List.prod_cons] at nw
      obtain ⟨l,r,h,j,k,q,xx,yy,cc⟩ := ih (n-1) (by omega) (by omega)
        (w:=x++[b]) (z:=y++[d]) (by simp;omega) (by simp;omega)
        (right_ne_zero_of_mul nw) (peel_left (left_ne_zero_of_mul nw) u)
      exact ⟨a::l,r,h,j,k,q,by simp [xx],by simp [yy],cc⟩
    · subst d
      change ((a::x)++[b]).prod≠0 at nw
      rw [List.prod_append,List.prod_singleton] at nw
      obtain ⟨l,r,h,j,k,q,xx,yy,cc⟩ := ih (n-1) (by omega) (by omega)
        (w:=a::x) (z:=c::y) (by simp;omega) (by simp;omega)
        (left_ne_zero_of_mul nw) (peel_right (right_ne_zero_of_mul nw) u)
      change ∃ l r h j k q, (a::x)++[b]=l++h::j::r ∧
        (c::y)++[b]=l++k::q::r ∧ cond [h,j] [k,q]
      exact ⟨l,r++[b],h,j,k,q,by simp [xx],by simp [yy],cc⟩

lemma thin (hw : w.length=n) (hn : 0<n) (nw : w.prod≠0) (a b c d : K)
    (na : a≠0) (nb : b≠0) (nc : c≠0) (nd : d≠0) (u : cond [a,b] [c,d])
    (l : (T (a::b::w)).trace=X^(n+2)) (r : (T (c::d::w)).trace=X^(n+2)) : False := by
  obtain ⟨p,q,s,t,f⟩ := bounds hw hn
  let A := T w
  obtain ⟨pd,pc⟩ := peak (p:=A 0 0) (c:=1) (n:=n) (by simpa only [map_one,one_mul] using
    (p.mono (show n-1 ≤ n by omega)))
  have aux {x y : K} (e : (T (x::y::w)).trace=X^(n+2)) :
      X*(X*A 0 0 + A 0 1)-C x*A 0 0-C y*(X*A 1 0+A 1 1)=X^(n+2) := by
    simp only [A,T,prod,trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,gen,
      Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at e ⊢
    linear_combination e
  have l' := aux l
  have r' := aux r
  have h : (C a-C c)*A 0 0+(C b-C d)*(X*A 1 0+A 1 1)=0 := by linear_combination r'-l'
  have qc : (X*A 1 0+A 1 1).coeff n = 1 := by
    have v := f n (by omega)
    rw [coeff_sub,coeff_X_pow,if_pos rfl,sub_eq_zero] at v
    rw [coeff_add,t n (by omega),add_zero];exact v
  have sum : a+b=c+d := by
    have e := congrArg (fun p : K[X] => p.coeff n) h
    simp only [sub_mul,coeff_add,coeff_sub,coeff_C_mul,pc,qc,coeff_zero,mul_one] at e
    linear_combination e
  have cross : a*d+c*b= -(a*b) := by
    have e : C ((a-c)*(b-d))=C (2*(a*b)+c*d) := by
      unfold cond T at u
      simp only [prod,gen,mul_one,det_fin_two,Matrix.sub_apply,Matrix.mul_apply,
        Fin.sum_univ_two,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
        List.prod_cons,List.prod_nil,map_add,map_mul,map_ofNat] at u
      simp only [map_sub,map_mul,map_add,map_ofNat]
      linear_combination u
    linear_combination -C_injective e
  have chk : ∀ i j k l : ZMod 5, i≠0 → j≠0 → k≠0 → l≠0 → i+j=k+l →
      i*l+k*j= -(i*j) → i≠k ∧ j= -i ∧ l= -k := by decide +kernel
  obtain ⟨ne,rfl,rfl⟩ := chk a b c d na nb nc nd sum cross
  have eq : A 0 0=X*A 1 0+A 1 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (show C a≠C c from C_injective.ne ne))
    rw [map_neg,map_neg] at h
    linear_combination h
  have first : X*A 0 0+A 0 1=X^(n+1) := by
    apply mul_left_cancel₀ (X_ne_zero (R:=K))
    rw [map_neg,←eq] at l'
    rw [show n+2=n+1+1 by omega,pow_succ'] at l'
    linear_combination l'
  have det : (A 0 0)^2-X^(n+1)*A 1 0=C w.prod := by
    have d : A.det=C w.prod := LUTight.determinant w
    rw [det_fin_two] at d
    linear_combination d + A 0 0 * eq + A 1 0 * first
  let v := (A 0 0).coeff 0
  have sq : v^2=w.prod := by
    have e := congrArg (fun p : K[X] => p.coeff 0) det
    simpa [pow_two,coeff_sub,coeff_X_pow_mul',v] using e
  have vn : v≠0 := by intro e;apply nw;rw [←sq,e];simp
  have nod : ¬X ∣ A 0 0+C v := by
    rw [X_dvd_iff,coeff_add,coeff_C_zero]
    change v+v ≠ 0
    rw [←two_mul]
    exact mul_ne_zero (by decide : (2:K)≠0) vn
  have dv : X^(n+1) ∣ (A 0 0+C v)*(A 0 0-C v) := by
    refine ⟨A 1 0,?_⟩
    rw [show (A 0 0+C v)*(A 0 0-C v)=(A 0 0)^2-(C v)^2 by ring,←map_pow,sq]
    linear_combination det
  have same := from_low (sub_low (low_of_deg (show (A 0 0).natDegree<n+1 by omega))
    (low_of_deg (show (C v).natDegree<n+1 by simp))) (degree_X_pow _)
    (prime_X.pow_dvd_of_dvd_mul_left _ nod dv)
  rw [sub_eq_zero] at same
  simp [same,coeff_C,hn.ne'] at pc

lemma noCube (hn : 3 ≤ n) (hw : w.length=n) (hz : z.length=n) (nw : w.prod≠0) (nz : z.prod≠0)
    (u : (T w).trace=X^n) (h : (T w*T w*T z).trace=X^(3*n)) : False := by
  obtain ⟨v,condw⟩ := necessary (by omega) hw hz nw u h
  obtain ⟨l,r,a,b,c,d,rfl,rfl,e⟩ := cut n (by omega) hw hz nw condw
  simp only [List.length_append,List.length_cons] at hw
  simp only [List.prod_append,List.prod_cons,mul_ne_zero_iff] at nw nz
  have rot (x y : K) (t : (T (l++x::y::r)).trace=X^n) : (T (x::y::(r++l))).trace=X^n := by
    unfold T at t ⊢
    rw [cat,Matrix.trace_mul_comm,←cat,List.cons_append,List.cons_append] at t
    exact t
  apply thin (w:=r++l) (n:=n-2) (by simp;omega) (by omega)
    (by rw [List.prod_append]; exact mul_ne_zero nw.2.2.2 nw.1) a b c d
    nw.2.1 nw.2.2.1 nz.2.1 nz.2.2.1 e
  · rw [Nat.sub_add_cancel (by omega : 2 ≤ n)];exact rot a b u
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)]
  exact rot c d v
end
end LURepeat

theorem lu_five_no_repeated_block_cube (w z : List (ZMod 5)) (hn : 3 ≤ w.length)
    (hz : z.length=w.length) (h : LUJac.Valid w) : ¬ LUJac.Valid (w++w++z) := by
  intro g
  have hw : w.prod≠0 := List.prod_ne_zero (fun ht => h.1 _ ht rfl)
  have nz : z.prod≠0 := List.prod_ne_zero (fun ht => g.1 _ (List.mem_append_right _ ht) rfl)
  apply LURepeat.noCube (w:=w.reverse) (z:=z.reverse) hn (by simp) (by simp [hz])
    (by simpa using hw) (by simpa using nz)
  · unfold LURepeat.T
    rw [←LUEnds.transfer_eq,List.reverse_reverse]
    exact h.2 Polynomial.X (by simp)
  have t := g.2 Polynomial.X (by simp)
  conv_lhs at t => rw [show w++w++z=(w++w++z).reverse.reverse by simp]
  rw [LUEnds.transfer_eq,
    List.reverse_append,List.reverse_append,LUEnds.cat,LUEnds.cat,Matrix.trace_mul_comm] at t
  rw [show (w++w++z).length=3*w.length by simp [hz];omega] at t
  exact t
