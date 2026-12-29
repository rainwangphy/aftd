import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergCyclicPower
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousWeakSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# alternating_tverberg_insertion_power

Topic: combinatorics   Node: 4199b7392756

Provenance: original. Related work: OP-4489, arXiv:2612.40327, Question 1. Common endpoint construction for powers of failures. See state/campaigns/op_4489_tolerance_additivity/profiles.md.

In any even dimension d, an ambient insertion witness for r colors at length n yields an ambient insertion witness in dimension ad+d at length am+n for every multiple m of r with m ≤ n and every nonnegative integer a.
-/

set_option maxHeartbeats 3900000
namespace CyclicFrame
theorem subcopy {n r m o : ℕ} (f : Fin n ↪o Fin o)
    (hmn : m ≤ n) (hdiv : r ∣ m) (a : ℕ) :
    ∃ g : Fin (a*m+n) ↪o Fin (a*o+o), ∀ j, ∃ k : Fin n,
      (g j).val % o = (f k).val ∧ j.val % r = k.val % r := by
  induction a with
  | zero =>
    rw [Nat.zero_mul,Nat.zero_add,Nat.zero_mul,Nat.zero_add]
    exact ⟨f,fun j => ⟨j,Nat.mod_eq_of_lt (f j).isLt,rfl⟩⟩
  | succ a ih =>
    rw [Nat.succ_mul,Nat.succ_mul,
      show a*m+m+n=m+(a*m+n) by omega,show a*o+o+o=o+(a*o+o) by omega]
    obtain ⟨g,hg⟩ := ih
    let h := Fin.append (fun j : Fin m => (f (Fin.castLE hmn j)).castAdd (a*o+o))
      (fun j => (g j).natAdd o)
    have hh : StrictMono h := by
      intro i j
      cases i using Fin.addCases <;> cases j using Fin.addCases
      · intro hij
        simp only [h,Fin.append_left]
        exact Fin.strictMono_castAdd _ (f.strictMono (Fin.strictMono_castLE _ hij))
      · intro _
        simp [h,Fin.lt_def]
        omega
      · intro hij
        simp [Fin.lt_def] at hij
        omega
      · intro hij
        simp only [h,Fin.append_right]
        exact (Fin.natAdd_lt_natAdd_iff o).mpr (g.strictMono
          ((Fin.natAdd_lt_natAdd_iff m).mp hij))
    refine ⟨OrderEmbedding.ofStrictMono h hh,?_⟩
    intro j
    change ∃ k : Fin n, (h j).val % o = (f k).val ∧ j.val%r=k.val%r
    cases j using Fin.addCases with
    | left j =>
      rw [show h (j.castAdd (a*m+n)) = (f (Fin.castLE hmn j)).castAdd (a*o+o)
        by simp [h]]
      exact ⟨Fin.castLE hmn j,Nat.mod_eq_of_lt (f _).isLt,rfl⟩
    | right j =>
      obtain ⟨k,hk,he⟩ := hg j
      refine ⟨k,?_,?_⟩
      · simpa [h,Nat.add_mod] using hk
      · simpa [Nat.add_mod,Nat.mod_eq_zero_of_dvd hdiv] using he
end CyclicFrame

open CyclicFrame

/-- In any even dimension d, an ambient insertion witness for r colors at length n yields an ambient insertion witness in dimension ad+d at length am+n for every multiple m of r with m ≤ n and every nonnegative integer a. -/
theorem alternating_tverberg_insertion_power {d n r m : ℕ}
    (hd : Even d) (hdiv : r ∣ m) (hmn : m ≤ n)
    (h : alternating_tverberg_insertion_witness d r n) (a : ℕ) :
    alternating_tverberg_insertion_witness (a*d+d) r (a*m+n) := by
  classical
  obtain ⟨o,p,f,L,b,site,c,ho,hp,he,hg,hw⟩ := h
  let z : Fin o := ⟨0,by omega⟩
  let old (j : ℕ) : Fin o := ⟨j%o,Nat.mod_lt _ (by omega)⟩
  let P (k : ℕ) (x : Fin d → ℝ) :=
    ∀ i : Fin r, b i < L i (p (old k)) → b i < L i (x + p z)
  have hor : ∃ s : ℝ, ∀ f : Fin (d+1) → Fin o, StrictMono f →
      0 < s * Matrix.det (fun i j => Matrix.vecCons 1 (p (f j)) i) := by
    rcases hp with hp|hp
    · refine ⟨1,fun f hf => ?_⟩
      rw [one_mul]
      exact hp (OrderEmbedding.ofStrictMono f hf)
    · refine ⟨-1,fun f hf => ?_⟩
      rw [neg_one_mul,neg_pos]
      exact hp (OrderEmbedding.ofStrictMono f hf)
  obtain ⟨s,hs⟩ := hor
  have start : family P d 0 o := by
    have hq := center (s:=s) ho p z rfl hs
    refine ⟨_,s,ContinuousLinearMap.id ℝ _,∅,hq.1,hq.2,by simp,?_⟩
    intro j _ i hi
    have h0 : old j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    change b i < L i (p j - p z + p z)
    rw [sub_add_cancel]
    rwa [h0] at hi
  have rep : family P (a*d+d) 0 (a*o+o) := by
    induction a with
    | zero => simpa using start
    | succ a ih =>
      rw [Nat.succ_mul,Nat.succ_mul,
        show a*d+d+d=d+(a*d+d) by omega,
        show a*o+o+o=o+(a*o+o) by omega]
      refine join hd ((hd.mul_left a).add hd) P ?_ start ih
      intro k x hx i hi
      have hk : old (o+k) = old k := Fin.ext (by simp [old])
      exact hx i (hk ▸ hi)
  obtain ⟨X,u,A,V,_,hu,hV,hpass⟩ := rep
  have hV0 : V = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
  let U (j : Fin (a*o+o)) := ⋂ i : Fin r,
    if b i < L i (p (old j.val)) then {x | b i < L i (A x + p z)} else Set.univ
  have hop (j) : IsOpen (U j) := by
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (by fun_prop)
    · exact isOpen_univ
  have hx (j) : X j ∈ U j := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · rename_i hj
      exact hpass j (by simp [hV0]) i hj
    · exact Set.mem_univ _
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_weak_smoothing X u hu.1 hu.2 U hop hx
  obtain ⟨g,hg'⟩ := subcopy f hmn hdiv a
  let v : Fin (a*o+o) := ⟨site.val,by omega⟩
  have transfer (j : Fin (a*o+o)) (i : Fin r) (hi : b i < L i (p (old j.val))) :
      b i - L i (p z) < (L i).comp A (q j) := by
    have h1 := Set.mem_iInter.mp (hU j) i
    rw [if_pos hi] at h1
    change b i < L i (A (q j) + p z) at h1
    rw [map_add] at h1
    exact sub_lt_iff_lt_add.mpr h1
  refine ⟨_,q,g,fun i => (L i).comp A,fun i => b i - L i (p z),v,c,?_,hq,?_,?_,?_⟩
  · have := Nat.mul_le_mul_left a (show d ≤ o by omega)
    omega
  · intro x
    obtain ⟨i,hi⟩ := he (A x + p z)
    rw [map_add] at hi
    exact ⟨i,le_sub_iff_add_le.mpr hi⟩
  · intro j i hi
    obtain ⟨k,hk,hmod⟩ := hg' j
    apply transfer
    rw [show old (g j).val = f k from Fin.ext hk]
    exact hg _ _ (hmod.symm.trans hi)
  · intro i hi
    apply transfer
    rw [show old v.val = site from Fin.ext (Nat.mod_eq_of_lt site.isLt)]
    exact hw i hi
