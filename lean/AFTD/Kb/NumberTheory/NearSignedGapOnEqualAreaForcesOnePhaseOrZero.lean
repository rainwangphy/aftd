import AFTD.Prelude
import AFTD.Kb.NumberTheory.GroupAtomHasOneLayerInFrequentGeneratorCoordinates
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# near_signed_gap_on_equal_area_forces_one_phase_or_zero

Topic: elementary_number_theory   Node: 5162ea273b86

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

Let O and U be multisets on a decidable type, with U contained in O, and let phase map their elements to an additive commutative group with decidable equality. Let A be integer-valued and k be natural-valued. The distinguished element p has A(p)=W>0 and phase(p)=g, where g has finite additive order D>1. Each z in O has phase k(z) times g with k(z)<D and has weight strictly above −W and at most M<2W. Among phase-g elements the weight is at most W and equality identifies p. Every submultiset V of O whose phases sum to zero and whose weights have positive sum has weight sum at least D times W. The phases of U sum to zero, its weights sum to at least D times W, and its phase multiset has no nonempty proper zero-sum submultiset. U has more than one term, and twice the multiplicity of g among its phases is at least D. Then every z in O is either p or has both zero phase and zero weight.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

theorem near_signed_gap_on_equal_area_forces_one_phase_or_zero
    {α G : Type*} [DecidableEq α] [AddCommGroup G] [DecidableEq G]
    (O U : Multiset α) (p : α) (g : G) (phase : α → G) (A : α → ℤ)
    (k : α → ℕ) (D : ℕ) (W M : ℤ) (dp : 1 < D) (wp : 0 < W) (big : M < 2*W)
    (value : A p=W) (pg : phase p=g) (ord : addOrderOf g=D)
    (reps : ∀ z ∈ O,k z < D ∧ phase z=k z • g)
    (cap : ∀ z ∈ O,A z ≤ M) (low : ∀ z ∈ O,-W < A z)
    (top : ∀ z ∈ O,phase z=g → A z ≤ W ∧ (A z=W → z=p))
    (gap : ∀ V ≤ O,(V.map phase).sum=0 → 0 < (V.map A).sum → (D:ℤ)*W ≤ (V.map A).sum)
    (sub : U ≤ O) (uz : (U.map phase).sum=0) (high : (D:ℤ)*W ≤ (U.map A).sum)
    (free : ∀ V  <  U.map phase,V.sum=0 → V=0) (many : D ≤ 2*(U.map phase).count g) (len : 1 < U.card) :
    ∀ z ∈ O,z=p ∨ (phase z=0 ∧ A z=0) := by
  classical
  have rr : (U.map k).map (fun n => n • g) = U.map phase := by
    rw [map_map];exact map_congr rfl (fun z hz => (reps z (mem_of_le sub hz)).2.symm)
  have existspos (n : ℕ) (hn : n ∈ U.map k) : 0 < n ∧ n < D := by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hn
    obtain ⟨small,eq⟩ := reps z (mem_of_le sub hz)
    refine ⟨?_,small⟩
    by_contra! no
    rw [show k z=0 by omega,zero_nsmul] at eq
    have h : ({phase z}:Multiset G) < U.map phase := lt_of_le_of_ne (singleton_le.mpr (mem_map_of_mem _ hz))
      (by intro e;have h := congrArg card e;simp at h;omega)
    have := free _ h (by simp [eq]);simp at this
  have filled := group_atom_has_one_layer_in_frequent_generator_coordinates g D (by omega) ord (U.map k)
    existspos (rr ▸ uz) (rr ▸ free) (rr ▸ many)
  have zero_single (z : α) (h : z ∈ O) (eq : k z=0) : A z ≤ 0 := by
    by_contra! pos
    have phase0 : phase z=0 := by rw [(reps z h).2,eq,zero_nsmul]
    have h' := gap {z} (singleton_le.mpr h) (by simp [phase0]) (by simpa using pos)
    simp only [map_singleton,sum_singleton] at h'
    nlinarith only [h',big,cap z h,mul_nonneg (show (0:ℤ) ≤ D-2 by omega) wp.le]
  have bound (z : α) (ho : z ∈ O) : A z ≤ (k z:ℤ)*W := by
    by_cases nul : k z=0
    · simpa [nul] using zero_single z ho nul
    by_cases one : k z=1
    · have ag : phase z=g := by rw [(reps z ho).2,one,one_nsmul]
      simpa [one] using (top z ho ag).1
    have e := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ k z by omega) wp.le
    linarith only [e,big,cap z ho]
  have allbound (V : Multiset α) (le : V ≤ O) : (V.map A).sum ≤ ((V.map k).sum:ℤ)*W := by
    induction V using Multiset.induction_on with
    | empty => simp
    | cons z V ih =>
      simp only [map_cons,sum_cons,Nat.cast_add,add_mul]
      exact add_le_add (bound z (mem_of_le le (mem_cons_self ..))) (ih ((le_cons_self ..).trans le))
  have exactU (z) (hz : z ∈ U) : A z=(k z:ℤ)*W := by
    obtain ⟨V,hV⟩ := exists_cons_of_mem hz
    have v := allbound V ((hV ▸ le_cons_self ..).trans sub)
    have ksum := filled
    rw [hV,map_cons,sum_cons] at high ksum
    have e : ((k z:ℤ)+((V.map k).sum:ℤ))=D := by exact_mod_cast ksum
    have lo := bound z (mem_of_le sub hz)
    nlinarith only [high,v,lo,congrArg (fun t : ℤ => t*W) e]
  have sameU : U=replicate U.card p := eq_replicate_card.mpr (by
    intro z hz
    have e := exactU z hz
    have hp := mem_of_le sub hz
    have kp := (existspos _ (mem_map_of_mem k hz)).1
    have ko : k z=1 := by
      by_contra! bad
      have le := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ k z by omega) wp.le
      nlinarith only [e,le,big,cap z hp]
    have ag : phase z=g := by rw [(reps z hp).2,ko,one_nsmul]
    exact (top z hp ag).2 (by simpa [ko] using e))
  have pin : p ∈ U := sameU ▸ (Multiset.mem_replicate.mpr ⟨by omega,rfl⟩)
  have pk : k p=1 := by
    have e := exactU p pin
    rw [value] at e
    by_contra bad
    have pos := (existspos _ (mem_map_of_mem k pin)).1
    have q := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ k p by omega) wp.le
    linarith only [e,q,wp]
  have cardU : U.card=D := by
    conv_lhs at filled => rw [sameU]
    simpa [pk,nsmul_eq_mul] using filled
  have reserve : replicate D p ≤ O := by simpa only [←cardU,←sameU] using sub
  intro z hz
  by_cases same : z=p
  · exact Or.inl same
  right
  let t := D-k z
  have kp' := (reps z hz).1
  have length : t+k z=D := by dsimp [t];omega
  let V := z ::ₘ replicate t p
  have subset : V ≤ O := by
    rw [←Multiset.cons_erase hz]
    apply cons_le_cons _ 
    apply le_count_iff_replicate_le.mp
    rw [count_erase_of_ne (Ne.symm same)]
    have h := le_count_iff_replicate_le.mpr reserve
    omega
  have vz : (V.map phase).sum=0 := by
    simp only [V,map_cons,map_replicate,sum_cons,sum_replicate,pg,(reps z hz).2,←add_nsmul]
    rw [show k z+t=D by omega,←ord,addOrderOf_nsmul_eq_zero]
  have price : (V.map A).sum=A z+(t:ℤ)*W := by simp [V,value,nsmul_eq_mul]
  have positive : 0 < (V.map A).sum := by
    have no := low z hz
    have tpos := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ t by omega) wp.le
    linarith only [price,no,tpos]
  have vv := gap V subset vz positive
  have eq : A z=(k z:ℤ)*W := by
    have c : (t:ℤ)+k z=D := by exact_mod_cast length
    nlinarith only [price,vv,bound z hz,congrArg (fun x : ℤ => x*W) c]
  have zero : k z=0 := by
    by_contra bad
    by_cases one : k z=1
    · have ag : phase z=g := by rw [(reps z hz).2,one,one_nsmul]
      exact same ((top z hz ag).2 (by simpa [one] using eq))
    have e := mul_le_mul_of_nonneg_right (show (2:ℤ) ≤ k z by omega) wp.le
    nlinarith only [eq,e,big,cap z hz]
  exact ⟨by rw [(reps z hz).2,zero,zero_nsmul],by simpa [zero] using eq⟩
