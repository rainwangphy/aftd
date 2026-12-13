import AFTD.Prelude
import AFTD.Kb.Tcs.WaterFillingG
import AFTD.Kb.Tcs.KthLargest

/-!
# water_filling_energy_le_capped_volume_charges

Topic: approximation   Node: 43d3ba2231d1

Provenance: helper lemma. AFTD construction for OP-3182, using the water-filling energy and stochastic LP (8) of arXiv:2611.30731. This auxiliary claim is used in the lower construction for Theorem 3.

Let p be any nonnegative length vector on n jobs and v a positive real. If the sum of min(p_j,v) over all jobs is at most m v, then for every subset S the water-filling energy on m machines of the vector with all jobs outside S set to zero is at most the sum over S of p_j max(p_j,v).
-/

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

private theorem order (p : Fin n → ℝ) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (p ∘ σ) ∧
      ∀ k : ℕ, kth_largest p k = if h : k < n then p (σ ⟨k,h⟩) else 0 := by
  let σ := Tuple.sort (fun j => OrderDual.toDual (p j))
  have hσ : Antitone (p ∘ σ) := Tuple.monotone_sort (fun j => OrderDual.toDual (p j))
  refine ⟨σ,hσ,?_⟩
  have he : ((List.ofFn p).mergeSort (· ≥ ·)) = List.ofFn (p ∘ σ) :=
    ((List.mergeSort_perm _ _).trans (σ.ofFn_comp_perm p).symm).eq_of_pairwise'
        (List.pairwise_mergeSort' (· ≥ ·) _) hσ.sortedGE_ofFn.pairwise
  intro k
  by_cases h : k < n <;> simp [kth_largest,he,List.getD_eq_getElem?_getD,List.getElem?_ofFn,h]

private theorem totals {p : Fin n → ℝ} (hp : ∀ j,0≤p j)
    (v : ℝ) (vp : 0<v) (cap : ∑ j,min (p j) v ≤ (m:ℝ)*v) :
    let k:=kth_largest p
    (∀ i,0≤k i) ∧ (∑ i : Fin m,k i ≤ ∑ j,p j) ∧
      (∑ j,p j ≤ ∑ i : Fin m,max (k i) v) ∧
      (∑ i : Fin m,k i*(max (k i) v-v) = ∑ j,p j*(max (p j) v-v)):=by
  let k:=kth_largest p
  obtain ⟨σ,anti,eq⟩:=order p
  have nn (i) : 0≤k i:=by unfold k;rw [eq];split <;>simp [hp]
  have summ (f : ℝ → ℝ) : ∑ i∈range n,f (k i)=∑ j,f (p j):=by
    rw [←Fin.sum_univ_eq_sum_range]
    simpa only [k,eq,dif_pos (Fin.isLt _)] using Equiv.sum_comp σ (fun j=>f (p j))
  have whole (f : ℝ → ℝ) (h : f 0=0) : ∑ i∈range (max m n),f (k i)=∑ j,f (p j):=by
    refine Eq.trans (Eq.symm (sum_subset (range_mono (le_max_right m n)) ?_)) (summ f)
    intro i _ a;unfold k;rw [eq,dif_neg (fun e=>a (mem_range.mpr e)),h]
  have small (j) (hj : m≤j) : k j≤v:=by
    by_contra! bad
    have jn : j<n:=by
      by_contra h;unfold k at bad;rw [eq,dif_neg h] at bad;linarith
    have ge (i) (a : i∈range (m+1)) : min (k i) v=v:=by
      have ij : i≤j:=by rw [mem_range] at a;omega
      have ni:=ij.trans_lt jn
      apply min_eq_right
      refine bad.le.trans ?_
      unfold k;rw [eq,eq,dif_pos ni,dif_pos jn]
      exact anti (show (⟨i,ni⟩:Fin n)≤⟨j,jn⟩ from ij)
    have t : ((m:ℝ)+1)*v≤(m:ℝ)*v:=calc
      _ = ∑ _i∈range (m+1),v:=by simp
      _ = ∑ i∈range (m+1),min (k i) v:=(sum_congr rfl ge).symm
      _ ≤ ∑ i∈range n,min (k i) v:=sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun i _ _=>le_min (nn i) vp.le)
      _ ≤ _ :=(summ (fun x=>min x v)).trans_le cap
    linarith
  have cut (f : ℝ → ℝ) (h : ∀ x,x≤v → f x=0) : ∑ i : Fin m,f (k i)=∑ j,f (p j):=by
    rw [Fin.sum_univ_eq_sum_range (fun i=>f (k i)),←whole f (h _ vp.le)]
    exact sum_subset (range_mono (le_max_left ..)) (fun i _ a=>h _ (small i (by rw [mem_range] at a;omega)))
  refine ⟨nn,?_,?_,cut (fun x=>x*(max x v-v)) (by intro x hx;simp [max_eq_right hx])⟩
  · change ∑ i : Fin m,k i≤_
    rw [Fin.sum_univ_eq_sum_range]
    exact (sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left m n))
      (fun i _ _=>nn i)).trans_eq (whole id rfl)
  · have e:=cut (fun x=>max x v-v) (by intro x hx;simp [max_eq_right hx])
    rw [sum_sub_distrib,sum_sub_distrib] at e
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    have h : (∑ j,p j)+(n:ℝ)*v= (∑ j,min (p j) v)+(∑ j,max (p j) v):=by
      rw [←show (∑ _j:Fin n,v)=(n:ℝ)*v by simp,←sum_add_distrib,←sum_add_distrib]
      exact sum_congr rfl (fun j _=>(min_add_max _ _).symm)
    change _≤∑ i : Fin m,max (k i) v
    linarith

end
end BatchSharp

namespace BatchSharp
noncomputable section
open Finset
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
variable {m n : ℕ}

private theorem mix {a b z : ℝ} (az : a≤ z) (zb : z≤ b) :
    ∃ t : ℝ, 0≤ t ∧ t≤ 1 ∧ a+t*(b-a)=z:=by
  rcases (az.trans zb).lt_or_eq with h|h
  · have p:=sub_pos.mpr h
    exact ⟨(z-a)/(b-a),div_nonneg (sub_nonneg.mpr az) p.le,(div_le_one p).mpr (by linarith),
      by rw [div_mul_cancel₀ _ p.ne'];ring⟩
  exact ⟨0,le_rfl,zero_le_one,by linarith⟩

theorem cap_bound {p : Fin n → ℝ} (hp : ∀ j,0≤ p j)
    {v : ℝ} (vp : 0<v) (cap : ∑ j,min (p j) v ≤  (m:ℝ)*v) :
    water_filling_g m p ≤  ∑ j,p j*max (p j) v:=by
  let k : Fin m → ℝ:=fun i=>kth_largest p i
  obtain ⟨nn,a,b,e⟩:=totals hp v vp cap
  obtain ⟨t,tp,to',eq⟩:=mix a b
  let L (i : Fin m):=k i+t*(max (k i) v-k i)
  have low (i) : k i≤ L i:=le_add_of_nonneg_right (mul_nonneg tp (sub_nonneg.mpr (le_max_left ..)))
  have high (i) : L i≤ max (k i) v:=by
    unfold L
    linarith only [mul_le_mul_of_nonneg_right to' (sub_nonneg.mpr (le_max_left (k i) v))]
  have sumL : ∑ i,L i=∑ j,p j:=by
    unfold L;rw [sum_add_distrib,←mul_sum,sum_sub_distrib];exact eq
  have point (i) : (L i)^2≤ v*L i+k i*(max (k i) v-v):=by
    rcases le_total (k i) v with le|le
    · have y:=high i
      rw [max_eq_right le] at y ⊢
      nlinarith only [mul_le_mul_of_nonneg_right y ((nn i).trans (low i))]
    have y:=high i
    rw [max_eq_left le] at y ⊢
    rw [le_antisymm y (low i)];exact le_of_eq (by ring)
  have bound : water_filling_g m p≤ ∑ i,(L i)^2:=by
    apply csInf_le
    · refine ⟨0,?_⟩
      rintro _ ⟨T,_,_,rfl⟩; exact sum_nonneg fun _ _=>sq_nonneg _
    exact ⟨L,sumL,low,rfl⟩
  refine bound.trans ((sum_le_sum (fun i _=>point i)).trans ?_)
  rw [sum_add_distrib,←mul_sum,sumL,show ∑ i,k i*(max (k i) v-v) = _ from e,mul_sum,←sum_add_distrib]
  exact le_of_eq (sum_congr rfl (by intros;ring))

end
end BatchSharp

theorem water_filling_energy_le_capped_volume_charges {n m : ℕ}
    (p : Fin n → ℝ) (hp : ∀ j,0≤ p j)
    (v : ℝ) (vp : 0<v) (cap : ∑ j,min (p j) v ≤  (m:ℝ)*v)
    (S : Finset (Fin n)) :
    water_filling_g m (fun j=>if j∈S then p j else 0) ≤  ∑ j∈S,p j*max (p j) v := by
  have a (j) : 0≤ if j∈S then p j else 0:=by split <;>simp [hp]
  have b : (∑ j,min (if j∈S then p j else 0) v)≤ (m:ℝ)*v:=by
    refine le_trans (Finset.sum_le_sum ?_) cap
    intro j _;apply min_le_min_right;split <;>simp [hp]
  refine (BatchSharp.cap_bound a vp b).trans_eq ?_
  rw [←Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun j=>j∈S) (by intro j _ h;by_contra bad;simp [bad] at h)]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_congr rfl (fun j hj=>by simp [hj])
