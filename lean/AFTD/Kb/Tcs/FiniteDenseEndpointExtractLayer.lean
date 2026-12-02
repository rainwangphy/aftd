import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteEqualMarginsPermutationThroughEntry
import AFTD.Kb.Tcs.SupertokenCycleBalancedAntipodalRouting

/-!
# finite_dense_endpoint_extract_layer

Topic: graphs   Node: 07478a194213

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

Among labels with endpoint capacity s and strictly between zero and s vacancies, one can extract either a full matching or an all-but-one matching of the source and destination sites. In either case the remaining endpoint capacity drops by one.
-/

open Finset TokenCycleBalanced
namespace DenseCapacityLayers
variable {n k : ℕ} [NeZero n]

def joint (T : Finset (Fin k)) (x y : Fin k→Fin n) (u v : Fin n) : ℕ :=
  (T.filter fun i => x i=u ∧ y i=v).card

theorem joint_rows (T : Finset (Fin k)) (x y : Fin k→Fin n) (u : Fin n) :
    ∑ v, joint T x y u v=pop T x u := by
  have eq := TokenCycleLayers.sumPop (T.filter fun i => x i=u) y
  simpa [joint,pop,filter_filter] using eq

theorem joint_cols (T : Finset (Fin k)) (x y : Fin k→Fin n) (v : Fin n) :
    ∑ u, joint T x y u v=pop T y v := by
  have eq := TokenCycleLayers.sumPop (T.filter fun i => y i=v) x
  simpa [joint,pop,filter_filter,and_comm] using eq

def aug (T : Finset (Fin k)) (x y : Fin k→Fin n) (s h : ℕ) :
    Option (Fin n) → Option (Fin n) → ℕ
  | some u,some v => joint T x y u v
  | some u,none => s-pop T x u
  | none,some v => s-pop T y v
  | none,none => s-h

theorem margin (T : Finset (Fin k)) (x : Fin k→Fin n) (s h : ℕ) (tot : T.card+h=n*s)
    (cap : ∀ v,pop T x v ≤ s) : ∑ v, (s-pop T x v)=h := by
  have eq := sum_congr (s₁:=univ) rfl (fun v (_ : v∈(univ : Finset (Fin n))) => Nat.sub_add_cancel (cap v))
  rw [sum_add_distrib,TokenCycleLayers.sumPop] at eq
  have rhs : (∑ _ : Fin n,s)=n*s := by simp
  rw [rhs] at eq; omega

theorem augmented_regular (T : Finset (Fin k)) (x y : Fin k→Fin n) (s h : ℕ) (small : h ≤ s)
    (tot : T.card+h=n*s) (cx : ∀ v,pop T x v ≤ s) (cy : ∀ v,pop T y v ≤ s) :
    (∀ u, ∑ v, aug T x y s h u v=s) ∧ ∀ v, ∑ u, aug T x y s h u v=s := by
  constructor
  · intro u; cases u with
    | none => rw [Fintype.sum_option]; change s-h+(∑ v,(s-pop T y v))=s; rw [margin T y s h tot cy]; omega
    | some u => rw [Fintype.sum_option]; change s-pop T x u+(∑ v,joint T x y u v)=s; rw [joint_rows]; exact Nat.sub_add_cancel (cx u)
  · intro v; cases v with
    | none => rw [Fintype.sum_option]; change s-h+(∑ u,(s-pop T x u))=s; rw [margin T x s h tot cx]; omega
    | some v => rw [Fintype.sum_option]; change s-pop T y v+(∑ u,joint T x y u v)=s; rw [joint_cols]; exact Nat.sub_add_cancel (cy v)

theorem fiber_one (U : Finset (Fin k)) (x : Fin k→Fin n) (v : Fin n)
    (witness : ∃ i∈U,x i=v) (inj : ∀ i∈U, ∀ j∈U,x i=x j → i=j) :
    pop U x v=1 := by
  obtain ⟨i,hi,iv⟩ := witness
  apply le_antisymm
  · apply card_le_one.mpr; intro a ha b hb; exact inj a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  · exact card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,iv⟩⟩

theorem materialize (T : Finset (Fin k)) (x y : Fin k→Fin n) (π : Equiv.Perm (Option (Fin n)))
    (real : ∀ u v,π (some u)=some v → 0<joint T x y u v) :
    ∃ U⊆T, (∀ u,pop U x u=if π (some u)=none then 0 else 1) ∧
      ∀ v,pop U y v=if π.symm (some v)=none then 0 else 1 := by
  classical
  let I := univ.filter fun i : Fin k => i∈T ∧ π (some (x i))=some (y i)
  have exists' (u v : Fin n) (e : π (some u)=some v) : ∃ i∈I,x i=u ∧ y i=v := by
    obtain ⟨i,ii⟩ := card_pos.mp (real u v e)
    obtain ⟨it,xu,yv⟩ := mem_filter.mp ii
    exact ⟨i,by simp [I,it,xu,yv,e],xu,yv⟩
  let active := univ.filter fun u : Fin n => π (some u)≠none
  have choose (u : Fin n) (hu : u∈active) : ∃ i∈I,x i=u := by
    have neq := (mem_filter.mp hu).2
    cases e : π (some u) with
    | none => exact False.elim (neq e)
    | some v => obtain ⟨i,hi,hx,_⟩ := exists' u v e; exact ⟨i,hi,hx⟩
  choose f hf using fun u : active => choose u u.property
  let U := active.attach.image f
  have prop (i : Fin k) (hi : i∈U) : i∈I := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi; exact (hf u).1
  have ix : ∀ i∈U, ∀ j∈U,x i=x j → i=j := by
    intro i hi j hj eq; obtain ⟨u,_,rfl⟩ := mem_image.mp hi; obtain ⟨v,_,rfl⟩ := mem_image.mp hj
    exact congrArg f (Subtype.ext (((hf u).2.symm.trans eq).trans (hf v).2))
  have iy : ∀ i∈U, ∀ j∈U,y i=y j → i=j := by
    intro i hi j hj eq; apply ix i hi j hj
    have a := (mem_filter.mp (prop i hi)).2.2; have b := (mem_filter.mp (prop j hj)).2.2
    rw [eq,←b] at a; exact Option.some.inj (π.injective a)
  have one (u : Fin n) (hu : u∈active) : ∃ i∈U,x i=u := ⟨f ⟨u,hu⟩,mem_image.mpr ⟨⟨u,hu⟩,mem_attach _ _,rfl⟩,(hf ⟨u,hu⟩).2⟩
  refine ⟨U,fun i hi => (mem_filter.mp (prop i hi)).2.1,?_,?_⟩
  · intro u; split_ifs with missing
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro i hi; obtain ⟨iu,xu⟩ := mem_filter.mp hi
      have eq := (mem_filter.mp (prop i iu)).2.2; rw [xu,missing] at eq; contradiction
    · exact fiber_one U x u (one u (by simp [active,missing])) ix
  · intro v; split_ifs with missing
    · apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
      intro i hi; obtain ⟨iu,yv⟩ := mem_filter.mp hi
      have eq := (mem_filter.mp (prop i iu)).2.2; rw [yv] at eq
      have bad : some (x i)=π.symm (some v) := (π.apply_eq_iff_eq_symm_apply).mp eq
      rw [missing] at bad; contradiction
    · cases ev : π.symm (some v) with
      | none => exact False.elim (missing ev)
      | some u =>
        have gu : π (some u)=some v := by rw [←ev,Equiv.apply_symm_apply]
        obtain ⟨i,hi,xu⟩ := one u (by simp [active,gu])
        have eq := (mem_filter.mp (prop i hi)).2.2; rw [xu,gu] at eq
        exact fiber_one U y v ⟨i,hi,(Option.some.inj eq).symm⟩ iy
end DenseCapacityLayers
open Finset TokenCycleBalanced DenseCapacityLayers

theorem finite_dense_endpoint_extract_layer (n k s h : ℕ) [NeZero n] (hh : 0<h) (hs : h<s)
    (T : Finset (Fin k)) (x y : Fin k→Fin n) (tot : T.card+h=n*s)
    (cx : ∀ v,pop T x v ≤ s) (cy : ∀ v,pop T y v ≤ s) (partialLayer : Bool) :
    ∃ U⊆T, U.card+(if partialLayer then 1 else 0)=n ∧
      (∀ v,pop U x v ≤ 1 ∧ pop (T \ U) x v+1 ≤ s) ∧
      (∀ v,pop U y v ≤ 1 ∧ pop (T \ U) y v+1 ≤ s) := by
  classical
  have low : ∃ w,pop T x w<s := by
    by_contra! high
    have mt := margin T x s h tot cx
    have z (w) : s-pop T x w=0 := Nat.sub_eq_zero_of_le (high w)
    simp only [z,sum_const_zero] at mt; omega
  obtain ⟨w,hw⟩ := low
  let a : Option (Fin n) := if partialLayer then some w else none
  have entry : 0<aug T x y s h a none := by cases partialLayer <;> simp [a,aug] <;> omega
  obtain ⟨rows,cols⟩ := augmented_regular T x y s h hs.le tot cx cy
  obtain ⟨π,hit,support⟩ := finite_equal_margins_permutation_through_entry s (aug T x y s h) rows cols a none entry
  obtain ⟨U,sub,ux,uy⟩ := materialize T x y π (by
    intro u v eq; have z := support (some u); rw [eq] at z; exact z)
  have missing (u : Fin n) : π (some u)=none ↔ some u=a := by rw [←hit,Equiv.apply_eq_iff_eq]
  have count : U.card+(if partialLayer then 1 else 0)=n := by
    have eq := TokenCycleLayers.sumPop U x
    simp_rw [ux,missing] at eq
    cases partialLayer
    · simpa [a] using eq.symm
    · have term (i : Fin n) : (if some i=a then 0 else 1 : ℕ)+(if i=w then 1 else 0)=1 := by
        by_cases p : i=w <;> simp [a,p]
      have sm := sum_congr (s₁:=univ) rfl (fun i _ => term i)
      rw [sum_add_distrib,eq] at sm; simpa using sm
  refine ⟨U,sub,count,?_,?_⟩
  · intro v; have split := splitPop T U sub x v; rw [ux] at split ⊢
    by_cases e : π (some v)=none
    · have z := support (some v); rw [e] at z; change 0<s-pop T x v at z
      simp [e] at split ⊢; omega
    · have := cx v; simp [e] at split ⊢; omega
  · intro v; have split := splitPop T U sub y v; rw [uy] at split ⊢
    by_cases e : π.symm (some v)=none
    · have eq : π none=some v := by rw [←e,Equiv.apply_symm_apply]
      have z := support none; rw [eq] at z; change 0<s-pop T y v at z
      simp [e] at split ⊢; omega
    · have := cy v; simp [e] at split ⊢; omega
