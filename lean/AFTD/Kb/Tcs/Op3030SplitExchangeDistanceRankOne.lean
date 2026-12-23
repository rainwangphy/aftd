import AFTD.Prelude
import AFTD.Kb.Tcs.MatroidIsSplitHypergraph
import AFTD.Kb.Tcs.MatroidIsBasisSequence
import AFTD.Kb.Tcs.MatroidReachableIn
import AFTD.Kb.Tcs.Order
import AFTD.Kb.Tcs.MatroidSymmetricExchangeStep

/-!
# op_3030_split_exchange_distance_rank_one

Topic: combinatorics   Node: 5a8cb84cd1d1

Provenance: original. Related work: arXiv:2612.05473 (Exchange distance of basis sequences in split matroids), Section 6 (i), rank one case of the entry's bound (k-1)r+1, here with the sharper k-1.

For every type α, every matroid M : Matroid α with matroid_is_split_hypergraph M such that every base B of M has B.ncard = 1, every k : ℕ with 2 ≤ k, and all X Y : Fin k → Set α with matroid_is_basis_sequence M X, matroid_is_basis_sequence M Y and {i : Fin k | e ∈ X i}.ncard = {i : Fin k | e ∈ Y i}.ncard for every e : α, there exists m : ℕ with m ≤ k - 1 such that matroid_reachable_in M m X Y.
-/

set_option maxHeartbeats 900000
namespace SingletonExchange

variable {α : Type*} {k m : ℕ} {M : Matroid α} {X Z Y : Fin k → Set α}

lemma prepend (hx : matroid_is_basis_sequence M X)
    (s : matroid_symmetric_exchange_step M X Z) (p : matroid_reachable_in M m Z Y) :
    matroid_reachable_in M (m+1) X Y := by
  obtain ⟨f,a,b,c,d⟩ := p
  let g := Fin.cons (α:=fun _ : Fin (m+1+1) => Fin k → Set α) X f
  have e : g 0=X := Fin.cons_zero ..
  have t (i : Fin (m+1)) : g i.succ=f i := Fin.cons_succ ..
  refine ⟨g,e,(t ⟨m,by omega⟩).trans b,?_,?_⟩
  · intro j i
    cases j using Fin.cases with
    | zero => rw [e]; exact hx i
    | succ j => rw [t]; exact c j i
  intro j
  change matroid_symmetric_exchange_step M (g j.castSucc) (g j.succ)
  cases j using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero,e,t,a]
    exact s
  | succ j =>
    rw [Fin.castSucc_succ,t,t]
    exact d j

lemma solve (hr : ∀ B, M.IsBase B → B.ncard = 1)
    (hy : matroid_is_basis_sequence M Y) (n : ℕ)
    (hx : matroid_is_basis_sequence M X)
    (hc : ∀ e : α, {i : Fin k | e ∈ X i}.ncard = {i : Fin k | e ∈ Y i}.ncard)
    (hn : {i | X i ≠ Y i}.ncard ≤ n) :
    ∃ m ≤ n-1, matroid_reachable_in M m X Y := by
  classical
  induction n using Nat.strong_induction_on generalizing X with
  | h n ih =>
    by_cases agree : ∀ i, X i=Y i
    · exact ⟨0,Nat.zero_le _,fun _ => X,rfl,funext agree,fun _ => hx,fun s => Fin.elim0 s⟩
    push Not at agree
    obtain ⟨i,hi⟩ := agree
    obtain ⟨x,ex⟩ := Set.ncard_eq_one.mp (hr _ (hx i))
    obtain ⟨y,ey⟩ := Set.ncard_eq_one.mp (hr _ (hy i))
    have ne : x ≠ y := by
      intro e
      exact hi (by rw [ex,ey,e])
    have jex : ∃ j, y ∈ X j ∧ y ∉ Y j := by
      by_contra! f
      have hsub : {j | y ∈ X j} ⊂ {j | y ∈ Y j} := by
        refine ⟨fun j hj => f j hj,fun h => ?_⟩
        have hyx : y ∈ X i := h (show i ∈ {j | y ∈ Y j} by simp [ey])
        simp [ex,Ne.symm ne] at hyx
      exact (Set.ncard_lt_ncard hsub).ne (hc y)
    obtain ⟨j,yj,nj⟩ := jex
    have ij : i ≠ j := by
      rintro rfl
      exact nj (by simp [ey])
    have hj : X j ≠ Y j := fun e => nj (e ▸ yj)
    have ej : X j={y} := by
      obtain ⟨z,ez⟩ := Set.ncard_eq_one.mp (hr _ (hx j))
      rw [ez,Set.mem_singleton_iff] at yj
      rw [ez,yj]
    let Z := X ∘ Equiv.swap i j
    have zi : Z i=X j := by simp [Z]
    have zj : Z j=X i := by simp [Z]
    have other (v : Fin k) (a : v ≠ i) (b : v ≠ j) : Z v=X v := by
      simp [Z,Equiv.swap_apply_of_ne_of_ne a b]
    have step : matroid_symmetric_exchange_step M X Z := by
      have a : insert y (X i \ {x})=X j := by simp [ex,ej]
      have b : insert x (X j \ {y})=X i := by simp [ex,ej]
      refine ⟨i,j,x,y,ij,by simp [ex,ej,ne],by simp [ex,ej,Ne.symm ne],
        by rw [a];exact hx j,by rw [b];exact hx i,zi.trans a.symm,zj.trans b.symm,other⟩
    have hz : matroid_is_basis_sequence M Z := fun _ => hx _
    have hc' (e : α) : {v | e ∈ Z v}.ncard = {v | e ∈ Y v}.ncard := by
      rw [←hc]
      exact Set.ncard_preimage_of_injective_subset_range (s:={v | e ∈ X v}) (Equiv.swap i j).injective
        (fun v _ => (Equiv.swap i j).surjective v)
    have dec : {v | Z v ≠ Y v} ⊂ {v | X v ≠ Y v} := by
      constructor
      · intro v h
        by_cases a : v=i
        · exact a.symm ▸ hi
        by_cases b : v=j
        · exact b.symm ▸ hj
        exact fun h' => h ((other v a b).trans h')
      · exact fun h => h (show i ∈ {v | X v ≠ Y v} from hi) (zi.trans (ej.trans ey.symm))
    have two : 2 ≤ n := by
      have sub : ({i,j} : Set (Fin k)) ⊆ {v | X v ≠ Y v} := by
        intro v hv
        rcases hv with rfl|hv
        · exact hi
        rw [Set.mem_singleton_iff] at hv
        exact hv.symm ▸ hj
      rw [←Set.ncard_pair ij]
      exact (Set.ncard_le_ncard sub).trans hn
    have decrease := (Set.ncard_lt_ncard dec).trans_le hn
    obtain ⟨m,le,path⟩ := ih (n-1) (by omega) hz hc' (by omega)
    exact ⟨m+1,by omega,prepend hx step path⟩

end SingletonExchange

theorem op_3030_split_exchange_distance_rank_one {α : Type*} (M : Matroid α)
    (hM : matroid_is_split_hypergraph M)
    (hr : ∀ B, M.IsBase B → B.ncard = 1) (k : ℕ) (hk : 2 ≤ k)
    (X Y : Fin k → Set α) (hX : matroid_is_basis_sequence M X)
    (hY : matroid_is_basis_sequence M Y)
    (hc : ∀ e : α, {i : Fin k | e ∈ X i}.ncard = {i : Fin k | e ∈ Y i}.ncard) :
    ∃ m ≤ k - 1, matroid_reachable_in M m X Y := by
  clear hM hk
  apply SingletonExchange.solve hr hY k hX hc
  simpa using (Set.ncard_le_card (s:={i | X i ≠ Y i}))
