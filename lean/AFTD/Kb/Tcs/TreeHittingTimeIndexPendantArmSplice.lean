import AFTD.Prelude
import AFTD.Kb.Tcs.TreePendantArmSpliceTransmissionGain
import AFTD.Kb.Tcs.TreeAttachPendantPath
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.TreeHittingTimeIndexReindexedDistanceSum
import AFTD.Kb.Tcs.TreeHittingTimeIndexDistanceSum
import AFTD.Kb.Tcs.TreeHittingTimeIndex
import AFTD.Kb.Tcs.V

/-!
# tree_hitting_time_index_pendant_arm_splice

Topic: graphs   Node: 7882eed7a85c

Provenance: original. Related work: Strengthens the pendant-merge positivity theorem in https://doi.org/10.5281/zenodo.24574394 , section on universal piecewise-linear estimates. The earlier proof uses a core transmission witness in the balanced boundary cases. This proof covers every connected core of order greater than the longer arm, with the distance-defined index agreeing with the random-walk index on trees.

Given positive arm lengths a ≤ b and a connected core graph on p>b vertices rooted at r, the distance-defined tree hitting-time index strictly increases when the two paths attached at r are replaced by one path of length a+b.
-/

namespace SpliceArmProfile

private abbrev V (a b p : ℕ) := Fin a ⊕ (Fin b ⊕ Fin p)

private def height {q : ℕ} (i : Fin q) : ℤ := i.val + 1
private def shift (a b p : ℕ) : V a b p → ℤ :=
  Sum.elim (fun i => -2*(b : ℤ)*height i)
    (Sum.elim (fun _ => (a : ℤ)*(p-b-1)) (fun _ => 0))
private theorem sum_height (a : ℕ) :
    2 * (∑ i : Fin a, height i) = (a : ℤ)*(a+1) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [height,Fin.val_castSucc,Fin.val_last, Nat.cast_succ] at *
    linarith
end SpliceArmProfile

namespace TreeSpliceMatrix

private abbrev Idx (a b p : ℕ) := Fin a ⊕ (Fin b ⊕ Fin p)

private def fusion (a b p : ℕ) : Idx a b p ≃ Fin (a+b) ⊕ Fin p :=
  (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))

private def increment (a b p : ℕ) : Idx a b p → Idx a b p → ℤ
  | .inl i, .inr (.inl _) => (a:ℤ)-2*(i.val+1)
  | .inr (.inl _), .inl i => (a:ℤ)-2*(i.val+1)
  | .inr (.inl _), .inr (.inr _) => a
  | .inr (.inr _), .inr (.inl _) => a
  | _, _ => 0

private theorem affine_sum (a : ℕ) :
    (∑ i : Fin a, ((a:ℤ)-2*(i.val+1))) = -(a:ℤ) := by
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  change (a:ℤ)*a - 2*(∑ i : Fin a, SpliceArmProfile.height i) = -a
  rw [SpliceArmProfile.sum_height]; ring

private theorem min_tail (a b : ℕ) (hab : a ≤ b) (i : Fin a) :
    (∑ j : Fin b, (min (i.val+1) (j.val+1) : ℕ) : ℤ) -
      (∑ j : Fin a, (min (i.val+1) (j.val+1) : ℕ) : ℤ) = ((b:ℤ)-a)*(i.val+1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have hm : min (i.val+1) (b+1) = i.val+1 := min_eq_left (by omega)
    rw [hm]
    push_cast at *
    linarith

private theorem column (a b p : ℕ) (v : Idx a b p) :
    (∑ w, increment a b p w v) = SpliceArmProfile.shift a b p v + (a:ℤ)*b := by
  rcases v with i | (j | z) <;> simp only [Fintype.sum_sum_type,increment,Finset.sum_const_zero,
    zero_add,add_zero,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    SpliceArmProfile.shift,SpliceArmProfile.height,Sum.elim_inl,Sum.elim_inr,affine_sum] <;> ring

private theorem matrix_gain (a b p : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hp : b < p)
    (old newD : Idx a b p → Idx a b p → ℤ)
    (hd : ∀ w v, newD w v - old w v = increment a b p w v)
    (hpair : ∀ i : Fin a, ∀ w : Idx a b p, old w (.inl i) - old w (.inr (.inl (i.castLE hab))) =
      match w with
      | .inl j => -2*(min (i.val+1) (j.val+1) : ℕ)
      | .inr (.inl j) => 2*(min (i.val+1) (j.val+1) : ℕ)
      | .inr (.inr _) => 0) :
    let n : ℤ := a+b+p
    let x v := ∑ w, old w v
    let y v := ∑ w, newD w v
    (n-1)*(∑ v,x v) + (∑ u, ∑ v, |x u-x v|) <
      (n-1)*(∑ v,y v) + (∑ u, ∑ v, |y u-y v|) := by
  let x (v : Idx a b p) := ∑ w, old w v
  let y (v : Idx a b p) := ∑ w, newD w v
  let s := SpliceArmProfile.shift a b p
  have hy (v) : y v - x v = s v + (a:ℤ)*b := by
    simp only [y,x,← Finset.sum_sub_distrib,hd,column,s]
  have hpair' (i : Fin a) : x (.inl i) - x (.inr (.inl (i.castLE hab))) =
      2*((b:ℤ)-a)*(i.val+1) := by
    change (∑ w, old w _) - (∑ w, old w _) = _
    rw [← Finset.sum_sub_distrib]
    simp_rw [hpair]
    simp only [Fintype.sum_sum_type,Finset.sum_const_zero,add_zero,← Finset.mul_sum]
    have h := min_tail a b hab i
    push_cast at *
    linarith
  have hg := tree_pendant_arm_splice_transmission_gain a b p ha hab hp x hpair'
  change (∑ u,∑ v, |x u-x v|) < (∑ u,∑ v, |(x u+s u)-(x v+s v)|) +
      2*((a:ℤ)+b+p-1)*a*b*(p-1) at hg
  have hyd (u v) : (x u+s u)-(x v+s v) = y u-y v := by linarith [hy u,hy v]
  simp_rw [hyd] at hg
  have htot : (∑ v, y v) - (∑ v,x v) = 2*(a:ℤ)*b*(p-1) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hy]
    simp only [s, Idx, Fintype.card_sum, Nat.cast_add, Fintype.sum_sum_type, SpliceArmProfile.shift,Sum.elim_inl,Sum.elim_inr,
      zero_add, Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum]
    linear_combination -(b:ℤ)*SpliceArmProfile.sum_height a
  change ((a:ℤ)+b+p-1)*(∑ v,x v) + _ < ((a:ℤ)+b+p-1)*(∑ v,y v) + _
  linear_combination hg - ((a:ℤ)+b+p-1)*htot

end TreeSpliceMatrix

theorem tree_hitting_time_index_pendant_arm_splice
    (a b p : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hp : b < p)
    (G : SimpleGraph (Fin p)) (hc : G.Connected) (r : Fin p) :
    tree_hitting_time_index (tree_attach_pendant_path a (tree_attach_pendant_path b G r) (.inr r)) <
      tree_hitting_time_index (tree_attach_pendant_path (a+b) G r) := by
  let B := tree_attach_pendant_path b G r
  let S := tree_attach_pendant_path a B (.inr r)
  let T := tree_attach_pendant_path (a+b) G r
  let e := TreeSpliceMatrix.fusion a b p
  let old (u v : TreeSpliceMatrix.Idx a b p) : ℤ := S.dist u v
  let newD (u v : TreeSpliceMatrix.Idx a b p) : ℤ := T.dist (e u) (e v)
  obtain ⟨hb,hB⟩ := tree_attach_pendant_path_geometry b G hc r
  have hS := (tree_attach_pendant_path_geometry a B hb (.inr r)).2
  have hT := (tree_attach_pendant_path_geometry (a+b) G hc r).2
  have ea (i : Fin a) : e (.inl i) = .inl (i.castAdd b) := rfl
  have eb (j : Fin b) : e (.inr (.inl j)) = .inl (Fin.natAdd a j) := rfl
  have ec (v : Fin p) : e (.inr (.inr v)) = .inr v := rfl
  have hd (w v) : newD w v - old w v = TreeSpliceMatrix.increment a b p w v := by
    rcases w with i | (j | u) <;> rcases v with k | (l | v) <;>
      simp only [newD,old,S,T,ea,eb,ec,hT,hS,B,hB,SimpleGraph.dist_self,Fin.val_castAdd,
        Fin.val_natAdd,TreeSpliceMatrix.increment] <;> omega
  have hpair (i : Fin a) (w : TreeSpliceMatrix.Idx a b p) :
      old w (.inl i) - old w (.inr (.inl (i.castLE hab))) =
        match w with
        | .inl j => -2*(min (i.val+1) (j.val+1) : ℕ)
        | .inr (.inl j) => 2*(min (i.val+1) (j.val+1) : ℕ)
        | .inr (.inr _) => 0 := by
    rcases w with k | (l | v) <;>
      simp only [old,S,hS,B,hB,SimpleGraph.dist_self,Fin.val_castLE] <;> omega
  have gain := TreeSpliceMatrix.matrix_gain a b p ha hab hp old newD hd hpair
  have hs := tree_hitting_time_index_distance_sum S
  have ht := tree_hitting_time_index_reindexed_distance_sum T e
  have hc' : Fintype.card (TreeSpliceMatrix.Idx a b p) = a+b+p := by
    simp [TreeSpliceMatrix.Idx,add_assoc]
  change 2*tree_hitting_time_index S = ((Fintype.card (TreeSpliceMatrix.Idx a b p):ℤ)-1)*
    (∑ v,∑ w,old w v) + ∑ u,∑ v, |(∑ w,old w u)-(∑ w,old w v)| at hs
  change 2*tree_hitting_time_index T = ((Fintype.card (TreeSpliceMatrix.Idx a b p):ℤ)-1)*
    (∑ v,∑ w,newD w v) + ∑ u,∑ v, |(∑ w,newD w u)-(∑ w,newD w v)| at ht
  rw [hc'] at hs ht
  push_cast only [Nat.cast_add] at hs ht
  change tree_hitting_time_index S < tree_hitting_time_index T
  dsimp only at gain
  omega
