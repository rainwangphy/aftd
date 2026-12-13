import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# length_of_a_square_atom_with_few_occurrences_off_a_line_through_zero

Topic: elementary_number_theory   Node: 058c5a4089da

Provenance: helper lemma. OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

Let m be a natural number at least one, v a nonzero integer pair, and R and O multisets of integer pairs in [−m,m]². Suppose R+O is minimal zero-sum, every term of R is collinear with v through the origin, and O has at least two terms. Then the length of R+O is at most (m+1) times the number of terms of O.
-/

open Multiset

open scoped BigOperators

set_option maxHeartbeats 2500000

set_option maxRecDepth 16000

namespace AftdLineOccurrenceBound

private theorem line_partial_sums (m K : ℤ) (hm : 0 < m) (width : 2*m-1 ≤ K)
    (s : Multiset ℤ) (free : ∀ t ≤ s,t.sum=0 → t=0) (box : ∀ a ∈ s,|a| ≤ m)
    (total : 0 ≤ s.sum ∧ s.sum ≤ K) :
    ∃ U : Finset ℤ,U.card=s.card+1 ∧ U ⊆ Finset.Icc 0 K ∧ ∀ z ∈ U,∃ t ≤ s,t.sum=z := by
  classical
  by_cases h0 : s=0
  · subst s;exact ⟨{0},by simp,by simp;omega,by simp⟩
  have pos : 0 < s.sum := lt_of_le_of_ne total.1 (fun h => h0 (free s le_rfl h.symm))
  have xp : ∃ a ∈ s,0 < a := by
    by_contra! bad
    have b:=Multiset.sum_le_card_nsmul s 0 bad
    simp at b;omega
  obtain ⟨a,ha,good⟩ : ∃ a ∈ s,0 ≤ s.sum-a ∧ s.sum-a ≤ K := by
    by_cases big : m ≤ s.sum
    · obtain ⟨a,ha,pa⟩:=xp
      have av:=abs_le.mp (box a ha)
      exact ⟨a,ha,by omega,by omega⟩
    by_cases neg : ∃ a ∈ s,a < 0
    · obtain ⟨a,ha,na⟩:=neg
      have av:=abs_le.mp (box a ha)
      exact ⟨a,ha,by omega,by omega⟩
    push_neg at neg
    obtain ⟨a,ha,pa⟩:=xp
    have n:=Multiset.sum_nonneg (fun x (h : x ∈ s.erase a) => neg x (mem_of_le (erase_le _ _) h))
    have es:=congrArg Multiset.sum (cons_erase ha)
    rw [sum_cons] at es
    exact ⟨a,ha,by omega,by omega⟩
  let r:=s.erase a
  have less : r < s:=erase_lt.mpr ha
  have eq : a ::ₘ r=s:=cons_erase ha
  have sum : a+r.sum=s.sum:=by rw [←sum_cons,eq]
  obtain ⟨U,card,inside,wit⟩:=line_partial_sums m K hm width r
    (fun t ht => free t (ht.trans less.le)) (fun a h => box a (mem_of_le less.le h)) (by constructor  <;> omega)
  have fresh : s.sum∉U := by
    intro h
    obtain ⟨t,sub,z⟩:=wit _ h
    obtain ⟨u,part⟩:=Multiset.le_iff_exists_add.mp (sub.trans less.le)
    have zero : u.sum=0 := by have e:=congrArg Multiset.sum part;rw [sum_add] at e;omega
    have emp:=free u (part ▸ Multiset.le_add_left _ _) zero
    rw [emp,add_zero] at part
    exact (sub.trans_lt less).ne part.symm
  refine ⟨insert s.sum U,?_,Finset.insert_subset (Finset.mem_Icc.mpr total) inside,?_⟩
  · rw [Finset.card_insert_of_notMem fresh,card,←eq,card_cons]
  · intro z hz
    rcases Finset.mem_insert.mp hz with e|e
    · exact ⟨s,le_rfl,e.symm⟩
    · obtain ⟨t,h,e⟩:=wit z e
      exact ⟨t,h.trans less.le,e⟩
termination_by s.card
decreasing_by exact Multiset.card_lt_card less

private theorem zero_sum_free_integer_sequence_in_a_symmetric_interval_has_length_at_most_sum_or_twice_radius
    (m : ℤ) (hm : 0 < m) (s : Multiset ℤ) (free : ∀ t ≤ s,t.sum=0 → t=0)
    (box : ∀ a ∈ s,|a| ≤ m) : (s.card:ℤ) ≤ max |s.sum| (2*m-1) := by
  classical
  let K:=max |s.sum| (2*m-1)
  have large : 2*m-1 ≤ K:=le_max_right .. 
  have applyBound (r : Multiset ℤ) (rf : ∀ t ≤ r,t.sum=0 → t=0) (rb : ∀ a ∈ r,|a| ≤ m) (z : 0 ≤ r.sum ∧ r.sum ≤ K) : (r.card:ℤ) ≤ K := by
    obtain ⟨U,c,i,_⟩:=line_partial_sums m K hm large r rf rb z
    have v:=Finset.card_le_card i;rw [Int.card_Icc,c] at v;omega
  by_cases pos : 0 ≤ s.sum
  · apply applyBound s free box
    exact ⟨pos,(le_abs_self _).trans (le_max_left ..)⟩
  let r:=s.map (fun x => -x)
  have sumNeg (t : Multiset ℤ) : (t.map (fun x => -x)).sum= -t.sum := by
    induction t using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih,add_comm]
  have rf : ∀ t ≤ r,t.sum=0 → t=0 := by
    intro t sub e
    have mb:=map_le_map (f:=fun x : ℤ => -x) sub
    have inv (v : Multiset ℤ) : (v.map (fun x => -x)).map (fun x => -x)=v := by simp [Multiset.map_map,Function.comp_def]
    dsimp [r] at mb
    rw [inv] at mb
    have nil:=free _ mb (by rw [sumNeg,e,neg_zero])
    have eq:=congrArg card nil
    simp at eq
    exact eq
  have rb (a) (h : a ∈ r) : |a| ≤ m := by
    obtain ⟨x,hx,rfl⟩:=mem_map.mp h
    simpa using box _ hx
  have rs : r.sum= -s.sum := sumNeg s
  have out:=applyBound r rf rb ⟨by omega,rs ▸ (neg_le_abs _).trans (le_max_left ..)⟩
  simpa only [r,card_map] using out

end AftdLineOccurrenceBound

open AftdLineOccurrenceBound

theorem length_of_a_square_atom_with_few_occurrences_off_a_line_through_zero
    (m : ℕ) (hm : 1 ≤ m) (v : ℤ × ℤ) (nv : v ≠ 0) (R O : Multiset (ℤ × ℤ))
    (box : ∀ p ∈ R+O,p ∈ int_box_two m) (atom : multiset_is_minimal_zero_sum (R+O))
    (line : ∀ p ∈ R,davenport_det v p=0) (enough : 2 ≤ O.card) :
    (R+O).card ≤ (m+1)*O.card := by
  classical
  let f : (ℤ×ℤ) →+ ℤ := if v.1=0 then AddMonoidHom.snd ℤ ℤ else AddMonoidHom.fst ℤ ℤ
  have same (T : Multiset (ℤ×ℤ)) : (T.map f).sum=f T.sum := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih]
  have coord (p : ℤ×ℤ) (h : p ∈ R+O) : |f p| ≤ m := by
    have b:=box p h
    simp only [int_box_two,Finset.mem_product,Finset.mem_Icc] at b
    by_cases z : v.1=0
    · simpa [f,z] using (abs_le.mpr b.2)
    · simpa [f,z] using (abs_le.mpr b.1)
  have col (T : Multiset (ℤ×ℤ)) (onLine : ∀ p ∈ T,davenport_det v p=0) : davenport_det v T.sum=0 := by
    induction T using Multiset.induction_on with
    | empty => simp [davenport_det]
    | cons a t ih =>
      have x:=onLine a (mem_cons_self ..)
      have y:=ih (fun p h => onLine p (mem_cons_of_mem h))
      rw [sum_cons];dsimp [davenport_det] at x y ⊢;linear_combination x+y
  have subR : R<R+O := by
    apply lt_of_le_of_ne (Multiset.le_add_right _ _)
    intro eq;have e:=congrArg card eq;rw [card_add] at e;omega
  have free (t) (ht : t ≤ R.map f) (e : t.sum=0) : t=0 := by
    obtain ⟨T,small,rfl⟩:=submultiset_lifts_through_map f R t ht
    rw [same] at e
    have flat:=col T (fun p h => line p (mem_of_le small h))
    have zero : T.sum=0 := by
      by_cases x : v.1=0
      · have y : v.2≠0 := fun z => nv (Prod.ext x z)
        simp [f,x] at e
        simp [davenport_det,x,y] at flat
        exact Prod.ext flat e
      · simp [f,x] at e
        simp [davenport_det,e,x] at flat
        exact Prod.ext e flat
    by_cases empty : T=0
    · simp [empty]
    exact False.elim ((small.trans_lt subR).ne (atom.2.2 _ (small.trans subR.le) empty zero))
  have bound (a) (h : a ∈ R.map f) : |a| ≤ m := by
    obtain ⟨p,hp,rfl⟩:=mem_map.mp h
    exact coord p (mem_add.mpr (Or.inl hp))
  have ob (a) (h : a ∈ O.map f) : |a| ≤ m := by
    obtain ⟨p,hp,rfl⟩:=mem_map.mp h
    exact coord p (mem_add.mpr (Or.inr hp))
  have strength:=zero_sum_free_integer_sequence_in_a_symmetric_interval_has_length_at_most_sum_or_twice_radius
    m (by exact_mod_cast (show 0 < m by omega)) (R.map f) free bound
  have bal:=congrArg f atom.2.1
  change f (R+O).sum=f 0 at bal
  rw [sum_add,f.map_add,f.map_zero,←same,←same] at bal
  have opp : (R.map f).sum= -(O.map f).sum := by omega
  have lo:=(O.map f).card_nsmul_le_sum (a:= -(m:ℤ)) (fun a h => (abs_le.mp (ob a h)).1)
  have hi:=(O.map f).sum_le_card_nsmul (m:ℤ) (fun a h => (abs_le.mp (ob a h)).2)
  simp only [card_map,nsmul_eq_mul,mul_neg] at lo hi
  rw [card_map,opp,abs_neg] at strength
  have mz : 0≤(m:ℤ) := by positivity
  have big:=mul_le_mul_of_nonneg_right (show (2:ℤ)≤O.card by exact_mod_cast enough) mz
  have q : (R.card:ℤ) ≤ O.card*(m:ℤ) := strength.trans (max_le (abs_le.mpr ⟨lo,hi⟩) (by omega))
  rw [card_add]
  have n : R.card≤O.card*m := by exact_mod_cast q
  nlinarith
