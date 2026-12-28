import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.MyhillNerodeIndex

/-!
# op_3013_factor_spine

Topic: automata   Node: 905e69f57b5f

Provenance: helper lemma. OP-3013, IN-3141, arXiv:2612.05989 §§4–5. Lower-bound route for op_3013_missing_marker_cover, see the second campaign blueprint.

Let f advance by one or two at each step. Suppose an admissible factor K excludes a prepared word w of length n+e+1 and no starting state reaches d on its suffix from T=n+e−x. Score each left quotient by the minimum counter value reaching it, capped at n+1. Until T the score lies between the prefix length minus e and the prefix length. All scores through n−x are visited, hence index(K)+x ≥ n+1. The final quotient has a representative reaching d, so K accepts every nonempty extension of w that from d ends at most at n.
-/

namespace GateWidth.Spine
variable {α : Type} {f : ℕ → α → ℕ} {n d e x : ℕ} {w : List α} {K : Language α}

/-- Lowest base counter value reaching the quotient, capped at n+1. -/
noncomputable def score (f : ℕ → α → ℕ) (n : ℕ) (K L : Language α) : ℕ :=
  min (n+1) (sInf {z | ∃ u, K.leftQuotient u=L ∧ u.foldl f 0=z})

lemma repr (f : ℕ → α → ℕ) (n : ℕ) (K : Language α) (u : List α) :
    ∃ v, K.leftQuotient v = K.leftQuotient u ∧
      score f n K (K.leftQuotient u) = min (n+1) (v.foldl f 0) := by
  let S := {z | ∃ v, K.leftQuotient v=K.leftQuotient u ∧ v.foldl f 0=z}
  obtain ⟨v,eq,h⟩ := (show ∃ v, K.leftQuotient v=K.leftQuotient u ∧ v.foldl f 0=sInf S
    from Nat.sInf_mem (show S.Nonempty from ⟨_,u,rfl,rfl⟩))
  exact ⟨v,eq,by rw [h]; rfl⟩

lemma cost (f : ℕ → α → ℕ) (n : ℕ) (K : Language α) (u : List α) :
    score f n K (K.leftQuotient u) ≤ u.foldl f 0 :=
  (min_le_right _ _).trans (Nat.sInf_le ⟨u,rfl,rfl⟩)

lemma step (hf : ∀ i a, i+1 ≤ f i a) (n : ℕ) (K : Language α) (u : List α) (a : α) :
    score f n K (K.leftQuotient (u++[a])) ≤ f (score f n K (K.leftQuotient u)) a := by
  obtain ⟨v,eq,hs⟩ := repr f n K u
  rw [hs]
  by_cases hv : v.foldl f 0 ≤ n+1
  · rw [min_eq_right hv,Language.leftQuotient_append,← eq,← Language.leftQuotient_append]
    simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using cost f n K (v++[a])
  rw [min_eq_left (by omega : n+1 ≤ v.foldl f 0)]
  exact (min_le_left _ _).trans ((Nat.le_succ _).trans (hf _ _))

lemma behind (prep : Cycle.Prepared f n w) (len : w.length=n+e+1)
    (hf : ∀ i a, f i a ≤ i+2) (p z : ℕ) (hp : p ≤ w.length) (lo : z+e < p) :
    (w.drop p).foldl f z ≤ n := by
  by_cases top : w.length ≤ p
  · rw [List.drop_eq_nil_of_le top,List.foldl_nil]
    omega
  have hw : p < w.length := by omega
  rw [List.drop_eq_getElem_cons hw,List.foldl_cons]
  apply behind prep len hf (p+1) _ hw
  by_cases edge : p = z+e+1
  · rw [prep z p hw (by omega) (by omega) (by omega)]
    omega
  have := hf z w[p]
  omega
termination_by w.length-p

noncomputable def atPos (f : ℕ → α → ℕ) (n : ℕ) (K : Language α) (w : List α) (i : ℕ) :=
  score f n K (K.leftQuotient (w.take i))

lemma undershoot (prep : Cycle.Prepared f n w) (len : w.length=n+e+1)
    (hf : ∀ i a, f i a ≤ i+2) (ok : admissible f n d K) (reject : w ∉ K)
    (i : ℕ) (hi : i ≤ w.length) (low : atPos f n K w i + e < i) :
    ∃ v, K.leftQuotient (v ++ w.drop i) = K.leftQuotient w ∧
      (w.drop i).foldl f (v.foldl f 0) = d := by
  obtain ⟨v,eq,sv⟩ := repr f n K (w.take i)
  unfold atPos at low
  rw [sv] at low
  have e' : K.leftQuotient (v ++ w.drop i) = K.leftQuotient w := by
    rw [Language.leftQuotient_append,eq,← Language.leftQuotient_append,List.take_append_drop]
  have live := behind prep len hf i (v.foldl f 0) hi (by omega)
  refine ⟨v,e',?_⟩
  by_contra bad
  have yes : v ++ w.drop i ∈ K := ok.2.2 _ (by rw [List.foldl_append]; exact live)
    (by rw [List.foldl_append]; exact bad)
  have yes' : [] ∈ K.leftQuotient (v ++ w.drop i) := by simpa using yes
  rw [e'] at yes'
  exact reject (by simpa using yes')

lemma levels (prep : Cycle.Prepared f n w) (len : w.length=n+e+1)
    (hf : ∀ i a, i+1 ≤ f i a) (reg : K.IsRegular) (T : ℕ) (ht : T ≤ w.length)
    (valid : ∀ i ≤ T, i ≤ atPos f n K w i + e) :
    (∀ i ≤ T, atPos f n K w i ≤ i) ∧
    (∀ k ≤ T-e, ∃ i ≤ T, atPos f n K w i=k) ∧ T-e+1 ≤ myhill_nerode_index K := by
  classical
  let s := atPos f n K w
  have start : s 0 = 0 := Nat.eq_zero_of_le_zero (by simpa [s,atPos] using cost f n K [])
  have walk (i : ℕ) (it : i ≤ T) : s i ≤ i ∧ (∀ k ≤ s i, ∃ j ≤ i, s j=k) := by
    induction i with
    | zero => simp [start]
    | succ i ih =>
      obtain ⟨bound,hits⟩ := ih (by omega)
      have hi : i < w.length := by omega
      have rel : s (i+1) ≤ s i + 1 := by
        by_cases big : n ≤ s i
        · exact (min_le_left _ _).trans (by omega)
        have vl : i ≤ s i + e := valid i (by omega)
        have unit : f (s i) w[i]=s i+1 := prep _ i hi (by omega) bound (by omega)
        have a := step hf n K (w.take i) w[i]
        rw [← List.take_succ_eq_append_getElem hi] at a
        exact a.trans unit.le
      refine ⟨by omega,?_⟩
      intro k hk
      by_cases old : k ≤ s i
      · obtain ⟨j,hj,eq⟩ := hits k old
        exact ⟨j,by omega,eq⟩
      exact ⟨i+1,le_rfl,by omega⟩
  have high : T ≤ s T + e := valid T le_rfl
  have all (k : ℕ) (hk : k ≤ T-e) : ∃ i ≤ T, s i=k := (walk T le_rfl).2 k (by omega)
  refine ⟨fun i it => (walk i it).1,all,?_⟩
  let _ : Finite (Set.range K.leftQuotient) := reg.finite_range_leftQuotient
  have choose (k : Fin (T-e+1)) : ∃ v, score f n K (K.leftQuotient v)=k.val := by
    obtain ⟨i,_,h⟩ := all k (by omega)
    exact ⟨w.take i,h⟩
  choose v hv using choose
  let g := fun k => Set.rangeFactorization K.leftQuotient (v k)
  have inj : Function.Injective g := by
    intro i j eq
    have a : K.leftQuotient (v i)=K.leftQuotient (v j) := congrArg Subtype.val eq
    have b := hv i
    rw [a,hv] at b
    exact Fin.ext b.symm
  simpa only [Nat.card_fin,myhill_nerode_index] using Nat.card_le_card_of_injective g inj

end GateWidth.Spine

open GateWidth GateWidth.Spine in
theorem op_3013_factor_spine {α : Type} {f : ℕ → α → ℕ} {n d e x : ℕ} {w : List α}
    {K : Language α} (prep : Cycle.Prepared f n w) (len : w.length=n+e+1)
    (advance : ∀ i a, i+1 ≤ f i a) (dbl : ∀ i a, f i a ≤ i+2)
    (ok : admissible f n d K) (reject : w ∉ K)
    (hole : ∀ z, (w.drop (n+e-x)).foldl f z ≠ d) :
    (∀ i ≤ n+e-x, i ≤ atPos f n K w i + e ∧ atPos f n K w i ≤ i) ∧
    (∀ k ≤ n-x, ∃ i ≤ n+e-x, atPos f n K w i=k) ∧
    n+1 ≤ myhill_nerode_index K + x ∧
    (∃ v, K.leftQuotient v=K.leftQuotient w ∧ v.foldl f 0=d) ∧
    (∀ u : List α, u ≠ [] → u.foldl f d ≤ n → w ++ u ∈ K) := by
  let T := n+e-x
  have ht : T ≤ w.length := by unfold T; omega
  have hh : ∀ z, (w.drop T).foldl f z ≠ d := hole
  have valid (i : ℕ) (hi : i ≤ T) : i ≤ atPos f n K w i + e := by
    by_contra! low
    obtain ⟨v,_,eq⟩ := undershoot prep len dbl ok reject i (by omega) low
    rw [← List.take_append_drop (T-i) (w.drop i),List.foldl_append,
      List.drop_drop,show i+(T-i)=T by omega] at eq
    exact hh _ eq
  obtain ⟨up,range,size⟩ := levels prep len advance ok.1 T ht valid
  have te : T-e=n-x := by unfold T; omega
  rw [te] at range size
  have someLow : ∃ i ≤ w.length, atPos f n K w i + e < i := by
    by_contra! none
    have a := (levels prep len advance ok.1 w.length le_rfl none).2.2
    have b := ok.2.1
    omega
  obtain ⟨i,hi,low⟩ := someLow
  obtain ⟨v,eq,stop⟩ := undershoot prep len dbl ok reject i hi low
  have endAt : (v ++ w.drop i).foldl f 0=d := by rw [List.foldl_append,stop]
  refine ⟨fun i hi => ⟨valid i hi,up i hi⟩,range,by omega,⟨_,eq,endAt⟩,?_⟩
  intro u ne live
  have grows (l : List α) (z : ℕ) : z+l.length ≤ l.foldl f z := by
    induction l generalizing z with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,List.foldl_cons]
      have := ih (f z a)
      have := advance z a
      omega
  have bigger := grows u d
  have pos : 0 < u.length := List.length_pos_iff.mpr ne
  rw [← Language.mem_leftQuotient,← eq,Language.mem_leftQuotient]
  apply ok.2.2
  · rw [List.foldl_append,endAt]; exact live
  rw [List.foldl_append,endAt]
  omega
