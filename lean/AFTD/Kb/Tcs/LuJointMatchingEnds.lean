import AFTD.Prelude
import AFTD.Kb.Tcs.LuMatchingPermutationWindows
import AFTD.Kb.Tcs.LuPowerReflection
import AFTD.Kb.Tcs.LuCyclicPhaseSetup
import AFTD.Kb.Tcs.LuWeightedWord
import AFTD.Kb.Tcs.C
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.G

/-!
# lu_joint_matching_ends

Topic: graphs   Node: 29c610052af3

Provenance: helper lemma. OP-3475, arXiv:2612.15984, Conjecture 1. Matching coefficients and weighted Jacobi transfers. Experiments 65011, 65028, 65033, 65052.

Over a finite field F of odd characteristic p and size q≥5, write d=p^j. Take b=10 or 11, K nonzero (a negative square for b=10), r≥1, L≥max(2,r−1) with q^(L+r+1+2(4d+1))<(q−1)^(2(L−r+1)). At length 2L+4d+b one can simultaneously prescribe the product K of the nonzero weights and the first r coefficients following 1 in the matching trace, and force the trace of the corresponding Jacobi matrix product to be divisible by X^d.
-/

set_option maxHeartbeats 4200000
namespace LUEnds
open Polynomial Matrix Finset LUPhase
variable {F : Type} [Field F] [Fintype F] {d : ℕ}
open scoped Classical

lemma cardinal (F : Type) [Field F] [Fintype F] (d : ℕ) :
    Nat.card (Res F d) = Nat.card F^d := by
  letI : Module.Finite F (Res F d) := (monic_X_pow d).finite_adjoinRoot
  rw [Module.natCard_eq_pow_finrank (K:=F)]
  have h : Module.finrank F (Res F d)=d := by
    exact (finrank_quotient_span_eq_natDegree (f:=(X:F[X])^d)).trans (natDegree_X_pow _)
  rw [h]

lemma dimensions (F : Type) [Field F] [Fintype F] (d : ℕ) :
    Nat.card (Two (Res F d) × F)=Nat.card F^(4*d+1) := by
  rw [Nat.card_prod]
  change Nat.card (Fin 2 → Fin 2 → Res F d)*Nat.card F=_
  rw [Nat.card_fun,Nat.card_fun,cardinal,Nat.card_fin,←pow_mul,←pow_mul,←pow_succ,
    show d*(2*2)=4*d by omega]

lemma action {a : F} (na : a ≠ 0) (hd : 1 ≤ d) :
    Function.Injective (fun y : Two (Res F d) × F =>
      (gen (point F d) (embed F d a)*y.1,a+y.2)) := by
  letI : Nontrivial (Res F d) := AdjoinRoot.nontrivial _ (by
    rw [degree_X_pow];exact_mod_cast (by omega : d≠0))
  let c := embed F d
  let x := point F d
  let B : Two (Res F d) := !![0,1; -c a⁻¹,x*c a⁻¹]
  have ba : B * gen x (c a) = 1 := by
    have e : c a⁻¹*c a=1 := by rw [←map_mul,inv_mul_cancel₀ na,map_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B,gen,Matrix.mul_apply,Fin.sum_univ_two,e] <;> ring
  rintro ⟨u,r⟩ ⟨v,s⟩ h
  change (gen x (c a)*u,a+r)=(gen x (c a)*v,a+s) at h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have eq := congrArg (B * ·) h1
  rw [←mul_assoc,←mul_assoc,ba,one_mul,one_mul] at eq
  exact Prod.ext eq (add_left_cancel h2)

lemma summands (hq : 5 ≤ Nat.card F) (a b z : F) (ha : a≠0) (hb : b≠0) :
    ∃ u v : F, u≠0 ∧ v≠0 ∧ a*u+b*v=z := by
  have hd : ({0,z/a} : Finset F).card < Fintype.card F := by
    rw [←Nat.card_eq_fintype_card]
    exact lt_of_le_of_lt (card_insert_le _ _) (by rw [card_singleton];omega)
  rw [←card_univ] at hd
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hd
  simp only [mem_insert,mem_singleton,not_or] at hu
  have t : z-a*u≠0 := sub_ne_zero.mpr (by
    intro e
    exact hu.2 (by rw [e,mul_comm,mul_div_cancel_right₀ _ ha]))
  exact ⟨u,(z-a*u)/b,hu.1,div_ne_zero t hb,by rw [mul_div_cancel₀ _ hb];ring⟩

lemma five (hq : 5 ≤ Nat.card F) (h2 : (2:F)≠0) (z K : F) (hk : K≠0) :
    ∃ l : List F, l.length=5 ∧ l.sum=z ∧ l.prod=K := by
  obtain ⟨a,s,ha,hs,e⟩ := summands hq 1 1 z one_ne_zero one_ne_zero
  simp only [one_mul] at e
  let r := K/a
  have hr : r≠0 := div_ne_zero hk ha
  obtain ⟨c,hc,h⟩ : ∃ c : F, c≠0 ∧ 1-r*c^2≠0 := by
    by_cases h : r=1
    · have u : ({0,1,-1} : Finset F).card < Fintype.card F := by
        have h1 := card_insert_le (0:F) {1,-1}
        have h3 := card_insert_le (1:F) {-1}
        rw [card_singleton] at h3
        rw [←Nat.card_eq_fintype_card];omega
      rw [←card_univ] at u
      obtain ⟨x,_,nx⟩ := exists_mem_notMem_of_card_lt_card u
      simp only [mem_insert,mem_singleton,not_or] at nx
      refine ⟨x,nx.1,?_⟩
      rw [h,one_mul,←one_pow (n:=2) (M:=F),sq_sub_sq]
      exact mul_ne_zero (by intro t;exact nx.2.2 (by linear_combination t))
        (sub_ne_zero.mpr (Ne.symm nx.2.1))
    exact ⟨1,one_ne_zero,by rw [one_pow,mul_one];exact sub_ne_zero.mpr (Ne.symm h)⟩
  let t := 1-r*c^2
  let g := t/(s*c)
  let u := -(r*c^2)*s/t
  let v := s/t
  have tn : t≠0 := h
  have plus : u+v=s := by
    unfold u v
    rw [←add_div,div_eq_iff tn]
    unfold t
    ring
  have times : u*v*g*(-g)=r := by
    unfold u v g
    field_simp
    <;> ring
  refine ⟨[a,u,v,g,-g],rfl,?_,?_⟩
  · simp only [List.sum_cons,List.sum_nil]
    linear_combination e+plus
  simp only [List.prod_cons,List.prod_nil,mul_one]
  rw [←mul_assoc u,←mul_assoc (u*v),times]
  exact mul_div_cancel₀ _ ha

lemma det_word (d : ℕ) (w : List F) : (word d w).det=embed F d w.prod := by
  unfold word
  induction w with
  | nil => simp [prod]
  | cons a w ih => rw [prod,Matrix.det_mul,ih,List.prod_cons,map_mul];simp [gen,det_fin_two]

lemma close (hq : 5 ≤ Nat.card F) (h2 : (2:F)≠0) (d b : ℕ) (z K y : F)
    (hk : K≠0) (hy : y≠0) (hb : (b=10 ∧ ∃ c, K= -(c^2)) ∨ b=11) :
    ∃ t : List F, t.length=b ∧ t.sum=z ∧ -y^2*t.prod=K ∧
      (rev (point F d)*word d t).trace=0 := by
  have zero (l v : List F) (h : (rev (point F d)*word d v).trace=0) :
      (rev (point F d)*word d (l++v++l.reverse)).trace=0 := by
    unfold word at *
    have q := pal (point F d) (embed F d) l.reverse
    rw [List.reverse_reverse] at q
    rw [cat,cat,←mul_assoc,←mul_assoc,Matrix.trace_mul_comm,
      ←mul_assoc,←mul_assoc,q,Matrix.smul_mul,Matrix.trace_smul,h,smul_zero]
  rcases hb with (⟨rfl,c,he⟩|rfl)
  · have cn : c≠0 := by intro h;apply hk;simp [h,he]
    obtain ⟨l,len,sum,p⟩ := five hq h2 (z/2) (c/y) (div_ne_zero cn hy)
    refine ⟨l++[]++l.reverse,by simp [len],?_,?_,zero l [] ?_⟩
    · simp only [List.sum_append,List.sum_nil,List.sum_reverse,sum]
      field_simp
      <;> ring
    · simp only [List.prod_append,List.prod_nil,List.prod_reverse,p]
      rw [he];field_simp
    simp [word,prod,rev,trace_fin_two]
  let t := -K/y^2
  obtain ⟨l,len,sum,p⟩ := five hq h2 ((z-t)/2) 1 one_ne_zero
  refine ⟨l++[t]++l.reverse,by simp [len],?_,?_,zero l [t] ?_⟩
  · simp only [List.sum_append,List.sum_singleton,List.sum_reverse,sum]
    field_simp
    <;> ring
  · simp only [List.prod_append,List.prod_singleton,List.prod_reverse,p,one_mul,mul_one]
    unfold t;field_simp
  simp [word,prod,rev,gen,Matrix.mul_apply,trace_fin_two,Fin.sum_univ_two]

lemma largest {α Y : Type} [Fintype Y] (S : Finset α) (f : α → Y)
    (hn : S.Nonempty) : ∃ v ∈ S, S.card ≤ Nat.card Y * (S.filter (fun u => f u=f v)).card := by
  classical
  obtain ⟨v,hv,best⟩ := S.exists_max_image (fun v => (S.filter (fun u => f u=f v)).card) hn
  refine ⟨v,hv,?_⟩
  have h : ∑ y : Y, (S.filter (fun u => f u=y)).card=S.card :=
    Finset.card_eq_sum_card_fiberwise (fun x _ => Finset.mem_univ (f x)) |>.symm
  rw [←h,Nat.card_eq_fintype_card,←card_univ]
  apply le_trans (Finset.sum_le_card_nsmul _ _ _ ?_) (by rw [smul_eq_mul])
  intro y _
  by_cases n : (S.filter (fun u => f u=y)).Nonempty
  · obtain ⟨u,hu⟩ := n
    obtain ⟨a,rfl⟩ := mem_filter.mp hu
    exact best _ a
  simp [not_nonempty_iff_eq_empty.mp n]

end LUEnds

open Polynomial LUPhase LUEnds in
theorem lu_joint_matching_ends {F : Type} [Field F] [Fintype F] (h2 : (2:F)≠0)
    (hq : 5 ≤ Nat.card F) (p j : ℕ) [Fact p.Prime] [CharP F p]
    {L r b : ℕ} (K : F) (hk : K≠0)
    (hb : (b=10 ∧ ∃ c : F, K= -(c^2)) ∨ b=11) (hr : 1 ≤ r) (len : 2 ≤ L) (hl : r-1 ≤ L)
    (room : Nat.card F^(L+r+1+2*(4*p^j+1)) < (Nat.card F-1)^(2*(L-(r-1))))
    (P : F[X]) (hp : eval 0 P=1) :
    ∃ w ∈ words F (2*L+4*p^j+b), w.prod=K ∧ X^(r+1) ∣ cycle w-P ∧
      X^(p^j) ∣ (LUJac.P X w.reverse).trace := by
  classical
  let d := p^j
  have hd : 1 ≤ d := pow_pos (Fact.out : Nat.Prime p).pos _
  have cr : 0 < Nat.card (Res F d) := by rw [cardinal];exact pow_pos (by omega) _
  letI : Finite (Res F d) := Nat.finite_of_card_ne_zero cr.ne'
  letI : Fintype (Res F d) := Fintype.ofFinite _
  let label := fun w : List F => (word d w,w.sum)
  have hn : (words F L).Nonempty :=
    Finset.card_pos.mp (by rw [size];exact pow_pos (by omega) _)
  obtain ⟨v,hv,big⟩ := largest (words F L) label hn
  rw [dimensions,size] at big
  obtain ⟨s,ls,ns,hs,result⟩ := lu_power_reflection h2 p j
  obtain ⟨lv,nv⟩ := mem.mp hv
  have vn : v.prod≠0 := List.prod_ne_zero (fun e => nv 0 e rfl)
  obtain ⟨t,lt,st,kt,tt⟩ := close hq h2 d b (P.coeff 1 - v.sum - s.sum - v.sum)
    K v.prod hk vn hb
  have nt (a : F) (ha : a ∈ t) : a≠0 := by
    intro h
    subst a
    apply hk
    rw [←kt,List.prod_eq_zero ha,mul_zero]
  let fixed := s++v.reverse++t
  let act := fun a (y : Two (Res F d) × F) => (gen (point F d) (embed F d a)*y.1,a+y.2)
  have step (a : F) (w : List F) : label (a::w)=act a (label w) := by
    simp only [label,act,word,prod,List.sum_cons]
  have lf : fixed.length=4*p^j+L+b := by simp [fixed,ls,lv,lt,Nat.add_assoc]
  have first (u : List F) (_ : u ∈ words F L) (e : label u=label v) :
      (u++fixed).sum=P.coeff 1 := by
    have hu : u.sum=v.sum := congrArg Prod.snd e
    rw [List.sum_append,hu]
    simp only [fixed,List.sum_append,List.sum_reverse,st]
    ring
  obtain ⟨u,hu,same,head⟩ := lu_matching_permutation_windows hq hr len hl room label act
    (fun _ ha => action ha hd) step (label v) big fixed (by omega) P hp first
  obtain ⟨lu,nu⟩ := mem.mp hu
  have eq : word d u=word d v := congrArg Prod.fst same
  refine ⟨u++fixed,mem.mpr ⟨?_,?_⟩,?_,head,?_⟩
  · rw [List.length_append,lf,lu];omega
  · intro a ha
    simp only [fixed,List.mem_append,List.mem_reverse] at ha
    rcases ha with h | ((h|h)|h)
    · exact nu _ h
    · exact ns _ h
    · exact nv _ h
    exact nt _ h
  · letI : Nontrivial (Res F d) := AdjoinRoot.nontrivial _ (by
      rw [degree_X_pow];exact_mod_cast (by omega : d≠0))
    have ps : s.prod= -1 := by
      apply (embed F d).injective
      rw [←det_word]
      change word d s= -rev (point F d) at hs
      rw [hs]
      simp [LUEnds.rev,Matrix.det_fin_two]
    have pv : u.prod=v.prod := by
      apply (embed F d).injective
      rw [←det_word,←det_word,eq]
    simp only [fixed,List.prod_append,List.prod_reverse,pv,ps]
    linear_combination kt
  simpa only [fixed,List.append_assoc] using result u v t eq tt
