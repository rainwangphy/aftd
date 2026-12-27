import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainBlockObstruction
import AFTD.Kb.Tcs.BalancedChainVcPull
import AFTD.Kb.Tcs.BalancedChainVcRepresentatives
import AFTD.Kb.Tcs.BalancedChainVcOrderedTrace
import AFTD.Kb.Tcs.BalancedChainVcResidual
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_vc_linear_obstruction

Topic: combinatorics   Node: 5cb99cac1bc6

Provenance: original. Related work: Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

For every fixed bound r on VC dimension there is a positive integer c such that on every sufficiently large even ground set of size n at least c, each family of VC dimension at most r admits a half-set Y defeating every saturated chain in the family, even allowing discrepancy floor(n/c). That is, no such nested sequence of all sizes from zero to n has twice the size of the intersection with Y within floor(n/c) of its rank at every step.
-/

open Finset in
theorem balanced_chain_vc_linear_obstruction (r : ℕ) :
    ∃ c : ℕ, 0 < c ∧ ∀ d : ℕ, c ≤ 2*d →
      ∀ F : Finset (Finset (Fin (2*d))), F.vcDim ≤ r →
      ∃ Y : Finset (Fin (2*d)), Y.card = d ∧
        ¬ ∃ A : Fin (2*d+1) → Finset (Fin (2*d)), Monotone A ∧
          ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
            i.val ≤ 2*(A i ∩ Y).card + 2*d/c ∧
            2*(A i ∩ Y).card ≤ i.val + 2*d/c := by
  classical
  let m := r+1
  let a := (4*m+1)*((3*r+5)*((4*m+6)*(2*m+1)+1)^(2*m+1))+1
  obtain ⟨b,hb⟩ := balanced_chain_vc_ordered_trace r (2*a)
  obtain ⟨c,hc,repr⟩ := balanced_chain_vc_representatives r b (2*a)
  obtain ⟨N,rest⟩ := balanced_chain_vc_residual r c
  refine ⟨c+N,by omega,?_⟩
  intro d nd F hr
  obtain ⟨t,ht,nt,B,f,sizes,dis,near⟩ := repr (2*d) (by omega) F hr
  let p := fun i : Fin b => f i
  have pi : Function.Injective p := by
    intro i j e
    by_contra ne
    have v : i.val ≠ j.val := fun h => ne (Fin.ext h)
    have eq : f i = f j := e
    exact disjoint_left.mp (dis i i.isLt j j.isLt v)
      (sizes i i.isLt).2 (eq.symm ▸ (sizes j j.isLt).2)
  let H := F.image (fun S => univ.filter (fun i => p i ∈ S))
  obtain ⟨u,hu,segs⟩ := hb b le_rfl H ((balanced_chain_vc_pull F p pi).trans hr)
  let D := fun i => B (u i)
  let g := fun i => p (u i)
  have ud : Set.InjOn (fun i => (u i).val) ↑(range (2*a)) := by
    intro i hi j hj e
    exact hu hi hj (Fin.ext e)
  have ds (i) (_ : i < 2*a) : (D i).card = t := (sizes (u i) (u i).isLt).1
  have dg (i) (_ : i < 2*a) : g i ∈ D i := (sizes (u i) (u i).isLt).2
  have dd (i) (hi : i < 2*a) (j) (hj : j < 2*a) (ne : i ≠ j) :
      Disjoint (D i) (D j) :=
    dis _ (u i).isLt _ (u j).isLt (fun e => ne (ud (mem_range.mpr hi) (mem_range.mpr hj) e))
  have sparse : ∀ S ∈ F, ∃ W : Finset (ℕ × ℕ), W.card ≤ m ∧
      ∀ i, i ∈ (range (2*a)).filter (fun j => g j ∈ S) ↔ ∃ p ∈ W, p.1 ≤ i ∧ i < p.2 := by
    intro S hs
    obtain ⟨W,hw,cover⟩ := segs _ (mem_image_of_mem _ hs)
    exact ⟨W,hw,fun i => by simpa only [mem_filter,mem_univ,true_and,g] using cover i⟩
  have dense : ∀ S ∈ F, ∃ bad : Finset ℕ, bad.card ≤ r ∧ ∀ i < 2*a, i ∉ bad →
      2*a * ((D i).filter (fun x => ¬ (x ∈ S ↔ g i ∈ S))).card ≤ t := by
    intro S hs
    obtain ⟨E,he,q⟩ := near S hs
    let Q := (range (2*a)).filter (fun i => (u i).val ∈ E)
    have le : Q.card ≤ E.card :=
      card_le_card_of_injOn (fun i => (u i).val) (fun _ h => (mem_filter.mp h).2)
        (fun _ hi _ hj => ud (mem_filter.mp hi).1 (mem_filter.mp hj).1)
    refine ⟨Q,le.trans he,?_⟩
    intro i hi ni
    exact q _ (u i).isLt (fun h => ni (mem_filter.mpr ⟨mem_range.mpr hi,h⟩))
  let E := (range (2*a)).biUnion D
  let R := univ \ E
  have parts : univ = R ∪ E := (sdiff_union_of_subset (subset_univ E)).symm
  have sep : Disjoint R E := sdiff_disjoint
  have ec : E.card = (2*a)*t := by
    unfold E
    rw [card_biUnion]
    · calc
        _ = ∑ _i ∈ range (2*a), t := sum_congr rfl (fun i h => ds i (mem_range.mp h))
        _ = _ := by simp
    · intro i hi j hj ne
      exact dd i (mem_range.mp hi) j (mem_range.mp hj) ne
  have even : Even R.card := by
    have z : R.card + E.card = 2*d := by
      rw [← card_union_of_disjoint sep,← parts,card_univ,Fintype.card_fin]
    rw [ec,mul_assoc] at z
    exact ⟨d-a*t,by omega⟩
  obtain ⟨Z,zr,zc,neutral⟩ := rest (2*d) (by omega) F hr R even
  have half : ∀ S ∈ F, (S ∩ R).card ≤ 2*(S ∩ Z).card + t ∧
      2*(S ∩ Z).card ≤ (S ∩ R).card + t := by
    intro S hs
    obtain ⟨l,u'⟩ := neutral S hs
    constructor
    · apply Nat.le_of_mul_le_mul_left _ hc
      rw [mul_add]
      exact l.trans (Nat.add_le_add_left nt _)
    · apply Nat.le_of_mul_le_mul_left _ hc
      rw [mul_add]
      exact u'.trans (Nat.add_le_add_left nt _)
  obtain ⟨Y,_,yc,no⟩ := balanced_chain_block_obstruction univ R Z F a r t m ht
    (show _ < a from Nat.lt_succ_self _) D g dd ds dg parts sep zr zc half sparse dense
  rw [card_univ,Fintype.card_fin] at yc
  refine ⟨Y,by omega,?_⟩
  rintro ⟨A,mono,ok⟩
  let idx : ℕ → Fin (2*d+1) := fun i => ⟨min i (2*d),by omega⟩
  have small : 2*d/(c+N) ≤ t := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < c+N by omega)
    exact (Nat.mul_div_le _ _).trans (nt.trans (Nat.mul_le_mul_right _ (by omega)))
  rw [card_univ,Fintype.card_fin] at no
  apply no
  refine ⟨fun i => A (idx i),?_ ,?_,?_⟩
  · intro i j le
    exact mono (show idx i ≤ idx j from min_le_min le le_rfl)
  · apply eq_univ_of_card
    change (A (idx (2*d))).card = _
    rw [(ok (idx (2*d))).2.1,Fintype.card_fin]
    exact min_self _
  · intro i hi
    obtain ⟨mem,card,l,u'⟩ := ok (idx i)
    have eq : (idx i).val = i := min_eq_left hi
    rw [eq] at card l u'
    exact ⟨mem,card,l.trans (Nat.add_le_add_left small _),u'.trans (Nat.add_le_add_left small _)⟩
