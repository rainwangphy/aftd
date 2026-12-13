import AFTD.Prelude
import AFTD.Kb.NumberTheory.MultisetIsMinimalZeroSum
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# integer_atom_sign_counts_product_le_positive_sum

Topic: elementary_number_theory   Node: 8a0cf5095b29

Provenance: formalization of a published result. Source: arXiv:2611.14052, Lemma 2, first inequality in multiset notation. See also the projection argument of Lemma 4 for the use in OP-197.

For a nonempty minimal zero-sum multiset of integers, the product of its counts of strictly positive and strictly negative terms is at most the sum of its positive terms.
-/

open Multiset
namespace PlanarPrefix
set_option maxHeartbeats 1200000

private noncomputable def pref (S : Multiset ℤ) (i : Fin S.card) : Multiset ℤ:= S.toList.take i.val

private theorem cyclic (S : Multiset ℤ) (m : ℕ) (z : (S.sum:ZMod m)=0)
    (i j : Fin S.card) :
    ∃ U< S, (U.sum:ZMod m)=( (pref S i).sum:ZMod m)-( (pref S j).sum:ZMod m) ∧
      (U=0 → i=j):=by
  classical
  have lt (k : Fin S.card) : pref S k< S:=by
    have le : pref S k ≤ S:=by
      have h : pref S k≤ (S.toList:Multiset ℤ):=Multiset.coe_le.mpr (List.take_sublist ..).subperm
      simpa using h
    refine lt_of_le_of_ne le ?_
    intro eq
    have card:=congrArg Multiset.card eq
    simp [pref,min_eq_left k.isLt.le] at card
    omega
  have len (i : Fin S.card) : (pref S i).card=i.val:=by simp [pref,min_eq_left i.isLt.le]
  have mono (i j : Fin S.card) (ij : i≤ j) : pref S i ≤ pref S j:=
    Multiset.coe_le.mpr (List.take_prefix_take_left (l:=S.toList) (show i.val≤j.val from ij)).sublist.subperm
  rcases le_or_gt j i with ge|greater
  · obtain ⟨U,e⟩:=Multiset.le_iff_exists_add.mp (mono j i ge)
    have le : U≤ pref S i:=by rw [e];exact Multiset.le_add_left _ _
    refine ⟨U,le.trans_lt (lt i),?_,?_⟩
    · rw [e,Multiset.sum_add,Int.cast_add];abel
    · intro x;rw [x,add_zero] at e
      exact Fin.ext (by rw [←len i,←len j,e])
  · obtain ⟨U,e⟩:=Multiset.le_iff_exists_add.mp (mono i j greater.le)
    have le : U≤ pref S j:= (by rw [e];exact Multiset.le_add_left _ _)
    have u : U< S:=le.trans_lt (lt j)
    have nz : U≠0:=by
      intro eq;rw [eq,add_zero] at e
      exact greater.ne (Fin.ext (by rw [←len i,←len j,e]))
    obtain ⟨V,h⟩:=Multiset.le_iff_exists_add.mp u.le
    have v : V< S:=by rw [h];exact lt_add_of_pos_left _ (lt_of_le_of_ne (Multiset.zero_le _) nz.symm)
    refine ⟨V,v,?_,fun eq=> False.elim (u.ne (by simpa [eq] using h.symm))⟩
    rw [e,Multiset.sum_add,Int.cast_add]
    rw [h,Multiset.sum_add,Int.cast_add] at z
    linear_combination z

private theorem positive_sum {P : Multiset ℤ} (pos : ∀ x∈P,0< x) (n : P≠0) : 0< P.sum:=by
  obtain ⟨p,hp⟩:=Multiset.exists_mem_of_ne_zero n
  obtain ⟨T,e⟩:=Multiset.exists_cons_of_mem hp
  have z : 0≤ T.sum:=Multiset.sum_nonneg (fun x hx=>(pos x (by rw [e];exact mem_cons_of_mem hx)).le)
  rw [e,sum_cons];linarith [pos p hp]

private theorem proper_sign (P : Multiset ℤ) (pos : ∀ x∈P,0< x) {U : Multiset ℤ} (lt : U< P) :
    0≤ U.sum ∧ U.sum< P.sum:=by
  obtain ⟨W,h⟩:=Multiset.le_iff_exists_add.mp lt.le
  have wn : W≠0:=by intro z;exact lt.ne (by simpa [z] using h.symm)
  have wp : 0< W.sum:=positive_sum (fun x hx=> pos x (by rw [h];exact mem_add.mpr (Or.inr hx))) wn
  exact ⟨Multiset.sum_nonneg (fun x hx=>(pos x (mem_of_le lt.le hx)).le),by rw [h,sum_add];linarith⟩

private theorem proper_neg (N : Multiset ℤ) (neg : ∀ x∈N,x<0) {U : Multiset ℤ} (lt : U< N) :
    N.sum< U.sum ∧ U.sum≤0:=by
  obtain ⟨W,h⟩:=Multiset.le_iff_exists_add.mp lt.le
  have wn : W≠0:=by intro z;exact lt.ne (by simpa [z] using h.symm)
  have nn (V : Multiset ℤ) (sv : V≤ N) (n : V≠0) : V.sum<0:=by
    obtain ⟨p,hp⟩:=Multiset.exists_mem_of_ne_zero n
    obtain ⟨T,e⟩:=Multiset.exists_cons_of_mem hp
    have nT : ∀ x∈T,x≤0:=fun x hx=>(neg x (mem_of_le sv (by rw [e];exact mem_cons_of_mem hx))).le
    have z : T.sum≤0:=by
      clear e
      induction T using Multiset.induction_on with
      | empty => simp
      | @cons a T ih =>
        rw [sum_cons];exact add_nonpos (nT a (mem_cons_self ..)) (ih (fun x hx=>nT x (mem_cons_of_mem hx)))
    rw [e,sum_cons];linarith [neg p (mem_of_le sv hp)]
  have w:=nn W (by rw [h];exact Multiset.le_add_left _ _) wn
  refine ⟨by rw [h,sum_add];linarith,?_⟩
  by_cases z : U=0
  · simp [z]
  · exact (nn U lt.le z).le
end PlanarPrefix
open PlanarPrefix

theorem integer_atom_sign_counts_product_le_positive_sum
    (S : Multiset ℤ) (minimal : multiset_is_minimal_zero_sum S) :
    ((S.filter (fun a => 0 < a)).card : ℤ) * (S.filter (fun a => a < 0)).card ≤
      (S.filter (fun a => 0 < a)).sum := by
  classical
  by_cases has : 0∈S
  · have e:=minimal.2.2 {0} (Multiset.singleton_le.mpr has) (by simp) (by simp)
    rw [←e];simp [Multiset.filter_singleton]
  let P:=S.filter (fun p=>0< p)
  let N:=S.filter (fun p=> p<0)
  have e : S=P+N:=by
    have eq : N=S.filter (fun p=>¬0< p):=by
      apply Multiset.filter_congr
      intro p hp
      have z : p≠0:=by intro z;exact has (z ▸ hp)
      omega
    rw [eq];exact (Multiset.filter_add_not _ S).symm
  have pos (p) (hp : p∈P) : 0< p:=(Multiset.mem_filter.mp hp).2
  have neg (p) (hp : p∈N) : p<0:=(Multiset.mem_filter.mp hp).2
  have total:=minimal.2.1
  rw [e,Multiset.sum_add] at total
  change (P.card:ℤ)*N.card≤ P.sum
  by_cases z : P=0
  · simp [z]
  have plus : 0< P.sum:=positive_sum pos z
  let R:=P.sum.toNat
  have cast : (R:ℤ)=P.sum:=Int.toNat_of_nonneg plus.le
  haveI : NeZero R:=⟨by omega⟩
  have pz : (P.sum:ZMod R)=0:=by rw [←cast];simp
  have nz : (N.sum:ZMod R)=0:=by rw [show N.sum= -P.sum by omega,Int.cast_neg,pz,neg_zero]
  let f : (Fin P.card × Fin N.card) → ZMod R:=fun i=>
    ((pref P i.1).sum:ZMod R) + ((pref N i.2).sum:ZMod R)
  have inj : Function.Injective f:=by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    obtain ⟨U,u,ue,uc⟩:=cyclic P R pz a c
    obtain ⟨V,v,ve,vc⟩:=cyclic N R nz b d
    have mod : ((U.sum+V.sum:ℤ):ZMod R)=0:=by
      rw [Int.cast_add,ue,ve]
      dsimp [f] at eq
      linear_combination eq
    have div:= (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp mod
    have h:=proper_sign P pos u
    have h':=proper_neg N neg v
    have z : U.sum+V.sum=0:=Int.eq_zero_of_abs_lt_dvd div (by rw [cast,abs_lt];omega)
    have sub : U+V< S:=by rw [e];exact add_lt_add u v
    have zero : U+V=0:=by
      by_contra ne
      exact sub.ne (minimal.2.2 _ sub.le ne (by rw [sum_add,z]))
    have card:=congrArg Multiset.card zero
    rw [Multiset.card_add,Multiset.card_zero] at card
    exact Prod.ext (uc (Multiset.card_eq_zero.mp (by omega))) (vc (Multiset.card_eq_zero.mp (by omega)))
  have bound:=Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,ZMod.card] at bound
  rw [←cast];exact_mod_cast bound
