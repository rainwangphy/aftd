import AFTD.Prelude

/-!
# hamming_short_opposite_paths

Topic: graphs   Node: dd1ac84e0083

Provenance: helper lemma. OP-4398, path length control in the cells. Experiment 89602 supplies the small patterns.

In the coordinate-line incidence graph on words over a field K with at least seven symbols and coordinates indexed by K, every word and line have two simple alternating paths with those endpoints on s and s+1 pairs respectively for some positive s at most the field size. The line is specified by direction e and the values v off e.
-/

namespace WGSmall

def Path {K : Type*} (k : ℕ) (w v : K → K) (e : K) :=
  ∃ (x : ℕ → K → K) (t : ℕ → K), Set.InjOn x (Set.Iio k) ∧
    (∀ i < k, ∀ j < k, t i=t j → (∀ z, z ≠ t i → x i z=x j z) → i=j) ∧
    (∀ i, i+1 < k → ∀ z, z ≠ t i → x (i+1) z=x i z) ∧
    x 0=w ∧ t (k-1)=e ∧ (∀ z, z ≠ e → x (k-1) z=v z)

def Check {k : ℕ} (X : Fin k → Fin 3 → Fin 3) (T : Fin k → Fin 3) : Prop :=
  (∀ i j, (∀ z, X i z=X j z) → i=j) ∧
  (∀ i j, T i=T j → (∀ z, z ≠ T i → X i z=X j z) → i=j) ∧
  (∀ i j : Fin k, i.val+1=j.val → ∀ z, z ≠ T i → X j z=X i z) ∧
  (∀ i : Fin k, i.val=0 → ∀ z, X i z=0) ∧
  (∀ i : Fin k, i.val+1=k → T i=0 ∧ ∀ z, z ≠ 0 → X i z=0)

lemma cert (k : ℕ) (hk : k=6 ∨ k=7) :
    ∃ (X : Fin k → Fin 3 → Fin 3) (T : Fin k → Fin 3), Check X T := by
  rcases hk with rfl|rfl
  · refine ⟨![![0,0,0],![0,0,2],![1,0,2],![1,0,1],![2,0,1],![2,0,0]],![2,0,2,0,2,0],?_⟩
    unfold Check
    decide
  · refine ⟨![![0,0,0],![0,1,0],![0,1,2],![2,1,2],![2,1,0],![1,1,0],![1,0,0]],
      ![1,2,0,2,0,1,0],?_⟩
    unfold Check
    decide

variable {K : Type*} [Field K] [Fintype K]

lemma at_zero (hc : 3 ≤ Fintype.card K) (w v : K → K) (e : K)
    (h : ∀ z, z ≠ e → w z=v z) (k : ℕ) (hk : k=6 ∨ k=7) : Path k w v e := by
  classical
  obtain ⟨X,T,xi,ti,step,first,last⟩ := cert k hk
  obtain ⟨f⟩ : Nonempty (Fin 3 ↪ K) := Function.Embedding.nonempty_of_card_le (by simpa)
  let g (j : Fin 3) := e + f j - f 0
  have eg : g 0=e := by unfold g; abel
  have gi : Function.Injective g := by
    intro i j he
    exact f.injective (add_left_cancel (sub_left_inj.mp he))
  let a (i : ℕ) : Fin k := ⟨i%k,Nat.mod_lt _ (by omega)⟩
  have av (i : ℕ) (hi : i < k) : (a i).val=i := Nat.mod_eq_of_lt hi
  let x (i : ℕ) (z : K) := if hz : ∃ j, g j=z then w z + f (X (a i) hz.choose) - f 0 else w z
  have onG (i : ℕ) (j : Fin 3) : x i (g j) = w (g j)+ f (X (a i) j) - f 0 := by
    have ex : ∃ l, g l=g j := ⟨j,rfl⟩
    unfold x
    rw [dif_pos ex,gi ex.choose_spec]
  have back (i : ℕ) (hi : i < k) (j : ℕ) (hj : j < k) (he : a i=a j) : i=j :=
    (av i hi).symm.trans ((congrArg Fin.val he).trans (av j hj))
  have recover (i j : ℕ) (u : Fin 3) (eq : x i (g u)=x j (g u)) : X (a i) u=X (a j) u := by
    rw [onG,onG] at eq
    exact f.injective (add_left_cancel (sub_left_inj.mp eq))
  obtain ⟨fin,off⟩ := last (a (k-1)) (by rw [av _ (by omega)]; omega)
  refine ⟨x,fun i => g (T (a i)),?_,?_,?_,?_,by dsimp only; rw [fin,eg],?_⟩
  · intro i hi j hj eq
    exact back i hi j hj (xi _ _ (fun u => recover i j u (congrFun eq _)))
  · intro i hi j hj he ho
    exact back i hi j hj (ti _ _ (gi he) (fun u hu => recover i j u (ho _ (gi.ne hu))))
  · intro i hi z hz
    by_cases h' : ∃ j, g j=z
    · obtain ⟨j,rfl⟩ := h'
      rw [onG,onG,step (a i) (a (i+1)) (by rw [av _ (by omega),av _ hi]) j
        (fun e => hz (congrArg g e))]
    simp [x,h']
  · funext z
    by_cases h' : ∃ j, g j=z
    · obtain ⟨j,rfl⟩ := h'
      rw [onG,first _ (av _ (by omega)),add_sub_cancel_right]
    simp [x,h']
  · intro z hz
    rw [← h z hz]
    by_cases h' : ∃ j, g j=z
    · obtain ⟨j,rfl⟩ := h'
      rw [onG,off j (by rintro rfl; exact hz eg),add_sub_cancel_right]
    simp [x,h']

end WGSmall

namespace WGSmall
variable {K : Type*} [Field K] [Fintype K]

omit [Field K] [Fintype K] in
lemma linear (w v : K → K) (e : K) (d : ℕ) (t : ℕ → K)
    (diff : ∀ i < d, w (t i) ≠ v (t i))
    (inj : Set.InjOn t (Set.Iio d))
    (free : ∀ i < d, t i=e → i+1 < d)
    (hit : ∀ z, z ≠ e → w z ≠ v z → ∃ i < d, t i=z) : Path (d+1) w v e := by
  classical
  let x (i : ℕ) (z : K) := if ∃ a < i, t a=z then v z else w z
  let T (i : ℕ) := if i < d then t i else e
  have before (i : ℕ) (hi : i < d) (a : ℕ) (ha : a ≤ i) : x a (t i)=w (t i) := by
    refine if_neg ?_
    rintro ⟨j,hj,h⟩
    have eq := inj (show j < d by omega) hi h
    omega
  have after (i a : ℕ) (h : i < a) : x a (t i)=v (t i) := if_pos ⟨i,h,rfl⟩
  have neq (i j : ℕ) (lt : i < j) (le : j ≤ d) : x i ≠ x j := by
    intro h
    have e' := congrFun h (t i)
    rw [before _ (by omega) _ le_rfl,after i j lt] at e'
    exact diff i (by omega) e'
  have lines (i j : ℕ) (lt : i < j) (le : j ≤ d) (eq : T i=T j)
      (same : ∀ z, z ≠ T i → x i z=x j z) : False := by
    have hi : i < d := by omega
    by_cases hj : j < d
    · rw [show T i=t i from if_pos hi,show T j=t j from if_pos hj] at eq
      exact lt.ne (inj hi hj eq)
    have he : t i=e := by simpa [T,hi,hj] using eq
    have hi' := free i hi he
    have off : t (i+1) ≠ T i := by
      rw [show T i=t i from if_pos hi]
      intro h
      have := inj hi' hi h
      omega
    have h := same _ off
    rw [before _ hi' _ (by omega),after _ _ (by omega)] at h
    exact diff _ hi' h
  refine ⟨x,T,?_,?_,?_,by funext z; simp [x],by simp [T],?_⟩
  · intro i hi j hj eq
    change i < d+1 at hi
    change j < d+1 at hj
    exact le_antisymm (le_of_not_gt fun h => neq _ _ h (by omega) eq.symm)
      (le_of_not_gt fun h => neq _ _ h (by omega) eq)
  · intro i hi j hj eq same
    refine le_antisymm (le_of_not_gt fun h => lines j i h (by omega) eq.symm ?_)
      (le_of_not_gt fun h => lines i j h (by omega) eq same)
    exact fun z hz => (same z (by rwa [eq])).symm
  · intro i hi z hz
    have h : (∃ a < i+1, t a=z) ↔ ∃ a < i, t a=z := by
      refine ⟨?_,fun ⟨a,h,e⟩ => ⟨a,by omega,e⟩⟩
      rintro ⟨a,ha,rfl⟩
      by_cases he : a=i
      · subst a
        exact (hz (if_pos (by omega) : T i=t i).symm).elim
      exact ⟨a,by omega,rfl⟩
    simp only [x,h]
  · intro z hz
    simp only [Nat.add_sub_cancel,x]
    split
    · rfl
    · exact by_contra fun h => (by exact (by assumption : ¬∃ a < d, t a=z) (hit z hz h))

end WGSmall

open WGSmall in
theorem hamming_short_opposite_paths (K : Type*) [Field K] [Fintype K]
    (hp : 7 ≤ Fintype.card K) (w v : K → K) (e : K) :
    ∃ s : ℕ, 0 < s ∧ s ≤ Fintype.card K ∧ Path s w v e ∧ Path (s+1) w v e := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have mem (z : K) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  by_cases empty : S=∅
  · have same (z : K) (ne : z ≠ e) : w z=v z := by
      by_contra h
      have := (mem z).mpr ⟨ne,h⟩
      simp [empty] at this
    exact ⟨6,by omega,by omega,at_zero (by omega) w v e same 6 (.inl rfl),
      at_zero (by omega) w v e same 7 (.inr rfl)⟩
  have pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have upper := Finset.card_le_univ (insert e S)
  rw [Finset.card_insert_of_notMem (by simp [mem])] at upper
  let E : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let t (i : ℕ) := if hi : i < S.card then (E ⟨i,hi⟩).val else e
  have dec (i : ℕ) (hi : i < S.card) : t i ≠ e ∧ w (t i) ≠ v (t i) := by
    apply (mem _).mp
    rw [show t i=(E ⟨i,hi⟩).val by simp [t,hi]]
    exact (E _).property
  have inj : Set.InjOn t (Set.Iio S.card) := by
    intro i hi j hj he
    change i < S.card at hi
    change j < S.card at hj
    simp only [t,dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (E.injective (Subtype.ext he))
  have hit (z : K) (hz : z ≠ e) (ne : w z ≠ v z) : ∃ i < S.card, t i=z := by
    obtain ⟨i,h⟩ := E.surjective ⟨z,(mem z).mpr ⟨hz,ne⟩⟩
    exact ⟨i.val,i.isLt,by simp [t,i.isLt,h]⟩
  refine ⟨S.card+1,by omega,upper,linear w v e _ t (fun i hi => (dec i hi).2)
    inj (fun i hi he => ((dec i hi).1 he).elim) hit,?_⟩
  let u : K → K := Function.update v e (w e+1)
  have step : Path (S.card+1+1) w u e := by
    refine linear w u e _ (Nat.casesOn · e t) ?_ ?_ ?_ ?_
    · rintro (_|i) hi
      · simp [u]
      · simpa [u,(dec i (by omega)).1] using (dec i (by omega)).2
    · intro i hi j hj h
      change i < S.card+1 at hi
      change j < S.card+1 at hj
      cases i <;> cases j
      · rfl
      · exact ((dec _ (Nat.lt_of_succ_lt_succ hj)).1 h.symm).elim
      · exact ((dec _ (Nat.lt_of_succ_lt_succ hi)).1 h).elim
      · exact congrArg Nat.succ (inj (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h)
    · rintro (_|i) hi he
      · omega
      exact ((dec i (by omega)).1 he).elim
    · intro z hz h
      obtain ⟨i,hi,he⟩ := hit z hz (by simpa [u,hz] using h)
      exact ⟨i+1,by omega,he⟩
  obtain ⟨x,y,a,b,c,hx,hy,off⟩ := step
  exact ⟨x,y,a,b,c,hx,hy,fun z hz => by simpa [u,hz] using off z hz⟩
