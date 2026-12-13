import AFTD.Prelude
import AFTD.Kb.NumberTheory.PlanarFrequentCoreSquareLengthBound
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.NumberTheory.LengthOfASquareAtomWithFewOccurrencesOffALineThroughZero
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.C
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# square_atom_fixed_support_asymptotic_upper_bound

Topic: elementary_number_theory   Node: faedbb5a6c93

Provenance: original. Related work: AFTD research on arXiv:2610.16562, Conjecture 1. Theorem 1 treats support size three, giving both the sharp three-site bound and the asymptotic lower bound at every fixed support cap at least three.

For every natural support bound n and rational 0 < ε ≤ 1/3 there exists a natural threshold M such that, at every natural radius m ≥ M, every nonempty minimal zero-sum multiset S of integer pairs in the closed square of radius m with at most n distinct sites satisfies (1−ε)|S| < 4m².
-/

open scoped BigOperators
namespace BoxBridge
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
variable {n : ℕ}

private theorem neg_sum (O : Multiset (ℤ×ℤ)) :
    (O.map Neg.neg).sum= -O.sum := by
  induction O using Multiset.induction_on with
  | empty => simp
  | cons a T ih => simp only [Multiset.map_cons,Multiset.sum_cons,ih,neg_add]

private theorem abs_box {m : ℕ} (p : ℤ×ℤ) (hp : p∈int_box_two m) :
    |p.1|≤ m ∧ |p.2|≤ m := by
  simpa only [int_box_two,Finset.mem_product,Finset.mem_Icc,abs_le] using hp

private theorem counts {m h N : ℕ} {ε : ℚ}
    (hm : 0< m) (v : Fin n → ℤ×ℤ) (x : Fin n → ℕ)
    (span : ∃ i j,davenport_det (v i) (v j)≠0)
    (vb : ∀ i,v i ∈ int_box_two m) (xl : ∀ i, N< x i)
    (S O : Multiset (ℤ×ℤ)) (e : S=∑ i, Multiset.replicate (x i) (v i))
    (hs : multiset_is_minimal_zero_sum (S+O))
    (small : O.card≤ h) (box : ∀ p∈O,p∈int_box_two m)
    (long : m^2 ≤ S.card)
    (resolve : ∀ (m : ℕ) (P : Fin n → ℤ×ℤ) (x : Fin n → ℤ) (T : Multiset (ℤ×ℤ)), 0< m →
      (∀ i,|(P i).1|≤ m ∧ |(P i).2|≤ m) → (∀ i,(N:ℤ)< x i) →
      (∃ i j,davenport_det (P i) (P j)≠0) → (m:ℤ)^2≤∑ i,x i →
      T.card≤ h → (∀ p ∈ T, |p.1|≤ m ∧ |p.2|≤ m) →
      (∑ i,(P i).1*x i)=T.sum.1 → (∑ i,(P i).2*x i)=T.sum.2 →
      (∀ y : Fin n → ℤ,(∀ i,0≤ y i ∧ y i< x i) →
        (∑ i,(P i).1*y i)=0 → (∑ i,(P i).2*y i)=0 → y=0) →
      (∀ U ≤ T,∀ y : Fin n → ℤ,(∀ i,0< y i ∧ y i< x i) →
        (∑ i,(P i).1*y i)=U.sum.1 → (∑ i,(P i).2*y i)=U.sum.2 → False) →
      (1-ε)*(∑ i,(x i:ℚ))<4*(m:ℚ)^2) :
    (1-ε)*(S.card:ℚ)<4*(m:ℚ)^2 := by
  classical
  obtain ⟨a,b,ab⟩:=span
  let M (z : Fin n → ℕ) := ∑ i, Multiset.replicate (z i) (v i)
  have sumM (z : Fin n → ℕ) : (M z).sum = ∑ i, (z i) • v i := by
    change Multiset.sumAddMonoidHom _ = _
    rw [map_sum]
    simp [Multiset.coe_sumAddMonoidHom]
  have components (z : Fin n → ℕ) :
      (M z).sum = (∑ i,(v i).1*(z i:ℤ), ∑ i,(v i).2*(z i:ℤ)) := by
    rw [sumM]
    ext <;> simp [Prod.fst_sum,Prod.snd_sum,nsmul_eq_mul,mul_comm]
  have cards (t : Fin n → ℕ) : (M t).card = ∑ i,t i:=by simp [M,Multiset.card_sum]
  have hM : S=M x:=e
  have len : S.card=∑ i,x i:=by rw [hM,cards]
  have eq : S.sum=(O.map Neg.neg).sum:=by
    have total:=hs.2.1
    rw [Multiset.sum_add] at total
    rw [neg_sum];exact eq_neg_of_add_eq_zero_left total
  rw [hM,components] at eq
  have avoid (U : Multiset (ℤ×ℤ)) (ut : U≤ O.map Neg.neg) (y : Fin n → ℤ)
      (hy : ∀ i,0≤ y i ∧ y i< x i)
      (p : (∑ i,(v i).1*y i)=U.sum.1) (q : (∑ i,(v i).2*y i)=U.sum.2) : y=0:=by
    obtain ⟨R,ro,rfl⟩:=submultiset_lifts_through_map Neg.neg O U ut
    let z := fun i => (y i).toNat
    have zcast (i) : (z i:ℤ)=y i := Int.toNat_of_nonneg (hy i).1
    have lt (i) : z i< x i:=by have:=hy i;dsimp [z];omega
    have sub : M z ≤ S:=by
      rw [hM]
      exact Finset.sum_le_sum (fun i _=>(Multiset.replicate_le_replicate _).mpr (lt i).le)
    have free : (M z+R).sum=0:=by
      rw [Multiset.sum_add,components]
      simp only [zcast,p,q,neg_sum,Prod.mk.eta,neg_add_cancel]
    by_cases zero : M z+R=0
    · have sz:=congrArg Multiset.card zero
      rw [Multiset.card_add,cards,Multiset.card_zero] at sz
      funext i
      have hi : z i=0:=Finset.sum_eq_zero_iff.mp (by omega : (∑ i,z i)=0) i (Finset.mem_univ i)
      have:=zcast i
      change y i=(0:ℤ)
      omega
    · have full:=hs.2.2 _ (add_le_add sub ro) zero free
      have sizes:=congrArg Multiset.card full
      rw [Multiset.card_add,Multiset.card_add,cards,len] at sizes
      have smaller : (∑ i,z i)<∑ i,x i:=Finset.sum_lt_sum
        (fun i _=>(lt i).le) ⟨a,Finset.mem_univ _,lt a⟩
      have:=Multiset.card_le_card ro
      omega
  have large : (m:ℤ)^2 ≤ ∑ i,(x i:ℤ):=by rw [len] at long;exact_mod_cast long
  have result:=resolve m v (fun i=> x i) (O.map Neg.neg) hm (fun i=> abs_box _ (vb i))
    (fun i=> by exact_mod_cast xl i) ⟨a,b,ab⟩ large (by rwa [Multiset.card_map])
    (by
      intro p hp
      obtain ⟨q,hq,rfl⟩:=Multiset.mem_map.mp hp
      simpa using abs_box _ (box q hq))
    (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    (fun y hy py qy=> avoid 0 (Multiset.zero_le _) y hy (by simpa using py) (by simpa using qy))
    (by
      intro U ut y hy py qy
      have z:=avoid U ut y (fun i=>⟨(hy i).1.le,(hy i).2⟩) py qy
      have:= (hy a).1
      simp [z] at this)
  rw [len]
  simpa using result
end BoxBridge

open scoped BigOperators
open Multiset
namespace BoxBridge
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

private theorem small_site (S : Multiset (ℤ×ℤ)) (p : ℤ×ℤ) (mem : p∈S) :
    ∃ A B : Multiset (ℤ×ℤ), S=A+B ∧ A.toFinset.card < S.toFinset.card ∧ B.card=S.count p := by
  let A:=S.filter (fun x=>¬x=p)
  let B:=S.filter (·=p)
  have eq : S=A+B:=by rw [add_comm];exact (filter_add_not (·=p) S).symm
  have sub : A.toFinset ⊂ S.toFinset := by
    constructor
    · intro a ha;exact mem_toFinset.mpr (mem_filter.mp (mem_toFinset.mp ha)).1
    · intro le;exact (mem_filter.mp (mem_toFinset.mp (le (mem_toFinset.mpr mem)))).2 rfl
  refine ⟨A,B,eq,Finset.card_lt_card sub,?_⟩
  simp [B,filter_eq']

private theorem line_or_pair (S : Multiset (ℤ×ℤ)) :
    (∃ v : ℤ×ℤ,v≠0 ∧ ∀ p∈S,davenport_det v p=0) ∨
      ∃ a∈S,∃ b∈S,davenport_det a b≠0:=by
  by_cases exists_ne : ∃ v∈S,v≠0
  · obtain ⟨v,hv,ne⟩:=exists_ne
    by_cases line : ∀ p∈S,davenport_det v p=0
    · exact Or.inl ⟨v,ne,line⟩
    push Not at line
    exact Or.inr ⟨v,hv,line⟩
  push Not at exists_ne
  exact Or.inl ⟨(1,0),by simp,by intros p hp;simp [exists_ne p hp,davenport_det]⟩

private theorem frequent_bound (n h : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ N : ℕ,∀ m : ℕ, 0< m → ∀ S O : Multiset (ℤ×ℤ),
      multiset_is_minimal_zero_sum (S+O) → (∀ p ∈ S+O,p ∈ int_box_two m) → S.toFinset.card=n →
      (∀ p∈S,N< S.count p) → m^2≤ S.card → O.card≤ h →
      (∃ a∈S,∃ b∈S,davenport_det a b≠0) → (1-ε)*(S.card:ℚ)<4*(m:ℚ)^2:=by
  classical
  obtain ⟨N,resolve⟩:=planar_frequent_core_square_length_bound (ι:=Fin n) h ε ep el
  refine ⟨N,?_⟩
  rintro m mp S O atom box size large long small ⟨a,ha,b,hb,ind⟩
  let e : Fin n ≃ S.toFinset := (Finset.equivFinOfCardEq size).symm
  let P : Fin n → ℤ×ℤ := fun i => (e i).val
  let c : Fin n → ℕ := fun i => S.count (P i)
  have mem (i) : P i ∈ S := Multiset.mem_toFinset.mp (e i).property
  have orig : S=∑ i,Multiset.replicate (c i) (P i) := by
    conv_lhs => rw [← Multiset.toFinset_sum_count_nsmul_eq S]
    rw [← Finset.sum_coe_sort]
    simpa only [Multiset.nsmul_singleton,c,P] using
      (e.sum_comp (fun p : S.toFinset => S.count p.val • ({p.val} : Multiset (ℤ×ℤ)))).symm
  let i := e.symm ⟨a,Multiset.mem_toFinset.mpr ha⟩
  let j := e.symm ⟨b,Multiset.mem_toFinset.mpr hb⟩
  have det : davenport_det (P i) (P j) ≠ 0:=by simpa [P,i,j] using ind
  exact counts mp P c ⟨i,j,det⟩ (fun k=> box _ (mem_add.mpr (Or.inl (mem k))))
    (fun k=> large _ (mem k)) S O orig atom small (fun p hp=> box _ (mem_add.mpr (Or.inr hp))) long resolve

private theorem fixed (n h : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ M : ℕ,∀ m≥ M,∀ S O : Multiset (ℤ×ℤ),multiset_is_minimal_zero_sum (S+O) →
      (∀ p ∈ S+O,p ∈ int_box_two m) → S.toFinset.card≤ n → 2≤ O.card → O.card≤ h →
      (1-ε)*((S+O).card:ℚ) < 4*(m:ℚ)^2 := by
  induction n generalizing h with
  | zero =>
    refine ⟨h+2,?_⟩
    intro m hm S O _ _ size _ small
    have z : S=0:=by simpa using size
    have le : (O.card:ℚ)≤ m:=by exact_mod_cast (by omega : O.card≤ m)
    have one : (1:ℚ)≤ m:=by exact_mod_cast (by omega : 1≤ m)
    rw [z,zero_add]
    nlinarith [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℚ) O.card)]
  | succ n ih =>
    obtain ⟨N,finish⟩:=frequent_bound (n+1) h (ε/2) (by linarith) (by linarith)
    obtain ⟨R,step⟩:=ih (h+N)
    obtain ⟨B,bl⟩:=exists_nat_gt (2*(h:ℚ)/ε)
    refine ⟨R+h+B+2,?_⟩
    intro m hm S O atom box size two small
    have mp : 0< m:=by omega
    have hm' : R≤ m:=by omega
    by_cases fewer : S.toFinset.card≤ n
    · exact step m hm' S O atom box fewer two (by omega)
    by_cases low : ∃ p∈S,S.count p≤ N
    · obtain ⟨p,hp,low⟩:=low
      obtain ⟨A,C,eq,sub,ct⟩:=small_site S p hp
      have eq' : S+O=A+(C+O):=by rw [eq,add_assoc]
      rw [eq'] at atom box ⊢
      exact step m hm' A (C+O) atom box (by omega) (by rw [card_add];omega) (by rw [card_add];omega)
    push Not at low
    have sq : (m:ℚ)≤(m:ℚ)^2:=by
      have : (1:ℚ)≤ m:=by exact_mod_cast mp
      nlinarith
    have easy (small' : (S+O).card ≤ 2*m^2) : (1-ε)*((S+O).card:ℚ)<4*(m:ℚ)^2:=by
      have c : ((S+O).card:ℚ) ≤ 2*(m:ℚ)^2:=by exact_mod_cast small'
      have d : (0:ℚ)< m:=by exact_mod_cast mp
      nlinarith [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℚ) (S+O).card)]
    by_cases short : S.card< m^2
    · apply easy;rw [card_add];have : h< m:=by omega
      nlinarith
    rcases line_or_pair S with ⟨v,nv,line⟩|pair
    · have b:=length_of_a_square_atom_with_few_occurrences_off_a_line_through_zero m mp v nv S O box atom line two
      have t : O.card≤ m:=by omega
      exact easy (b.trans ((Nat.mul_le_mul_left _ t).trans (by nlinarith)))
    have enough : m^2≤ S.card:=by omega
    have strict:=finish m mp S O atom box (by omega) low enough small pair
    have cost : 2*(O.card:ℚ) ≤ ε*S.card:=by
      have less : (B:ℚ)≤ m:=by exact_mod_cast (by omega : B≤ m)
      have more : (m:ℚ)^2≤ S.card:=by exact_mod_cast enough
      have rem : (O.card:ℚ)≤ h:=by exact_mod_cast small
      have lim:=(div_lt_iff₀ ep).mp (bl.trans_le (less.trans (sq.trans more)))
      linarith only [lim,rem]
    rw [card_add,Nat.cast_add]
    linarith only [strict,cost,mul_nonneg ep.le (Nat.cast_nonneg (α:=ℚ) O.card)]
end BoxBridge
open BoxBridge

theorem square_atom_fixed_support_asymptotic_upper_bound
    (n : ℕ) (ε : ℚ) (ep : 0<ε) (el : 3*ε≤1) :
    ∃ M : ℕ,∀ m≥ M,∀ S : Multiset (ℤ×ℤ),multiset_is_minimal_zero_sum S →
      (∀ p∈S,p∈int_box_two m) → S.toFinset.card≤ n → (1-ε)*(S.card:ℚ) < 4*(m:ℚ)^2 := by
  obtain ⟨R,good⟩:=BoxBridge.fixed n 2 ε ep el
  refine ⟨R+1,?_⟩
  intro m hm S atom box size
  by_cases few : S.card<2
  · have len : (S.card:ℚ)<2:=by exact_mod_cast few
    have pos : (1:ℚ)≤ m:=by exact_mod_cast (by omega : 1≤ m)
    nlinarith [mul_nonneg ep.le (Nat.cast_nonneg (α:=ℚ) S.card)]
  have chunk : ∃ O≤ S,O.card=2:=by
    obtain ⟨a,ha⟩:=card_pos_iff_exists_mem.mp (by omega : 0< S.card)
    obtain ⟨T,et⟩:=exists_cons_of_mem ha
    rw [et,card_cons] at few
    obtain ⟨b,hb⟩:=card_pos_iff_exists_mem.mp (by omega : 0< T.card)
    obtain ⟨R,er⟩:=exists_cons_of_mem hb
    refine ⟨a ::ₘ {b},?_,by simp⟩
    rw [et,er,← singleton_add,←singleton_add,←singleton_add]
    exact add_le_add le_rfl (le_add_right _ _)
  obtain ⟨O,sub,eq⟩:=chunk
  have total : S=S-O+O:=(tsub_add_cancel_of_le sub).symm
  have le : (S-O).toFinset ⊆ S.toFinset := fun _ h=> mem_toFinset.mpr
    (mem_of_le (tsub_le_self : S-O≤ S) (mem_toFinset.mp h))
  rw [total] at atom box ⊢
  exact good m (by omega) (S-O) O atom box ((Finset.card_le_card le).trans size) eq.ge eq.le
