import AFTD.Prelude
import AFTD.Kb.NumberTheory.LongUnitMultiplicityForcesCyclicIndexOne
import AFTD.Kb.Tcs.C

/-!
# group_atom_has_one_layer_in_frequent_generator_coordinates

Topic: elementary_number_theory   Node: 917148ce726f

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

In a minimal zero sum of residues on a full-order generator of order D, if at least half of D terms are that generator, the sum of the representatives in {1,...,D−1} is D.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private theorem many_unit_representatives_of_minimal_cyclic_relation
    (D : ℕ) (dp : 0 < D) (V : Multiset ℕ) (pos : ∀ v ∈ V,0 < v ∧ v ≤ D)
    (zero : D ∣ V.sum) (atom : ∀ U ≤ V,D ∣ U.sum → U=0 ∨ U=V)
    (many : D ≤ 2*V.count 1) : V.sum = D := by
  classical
  let c := V.count 1
  have cp : 0<c := by change D ≤ 2*c at many;omega
  have le : replicate c 1 ≤ V := le_count_iff_replicate_le.mp le_rfl
  obtain ⟨T,eq⟩ := Multiset.le_iff_exists_add.mp le
  have counted (k : ℕ) : (replicate k (1:ℕ)).sum=k := by simp [nsmul_eq_mul]
  have total : V.sum=c+T.sum := by rw [eq,sum_add,counted]
  by_cases full : D ≤ c
  · have sub : replicate D 1 ≤ V := ((replicate_le_replicate _).mpr full).trans le
    rcases atom _ sub (by rw [counted]) with z|e
    · have := congrArg card z;simp at this;omega
    · rw [←e,counted]
  · rw [total]
    apply long_unit_multiplicity_forces_cyclic_index_one D c dp cp (by omega) many T
      (fun x hx => pos x (eq ▸ mem_add.mpr (Or.inr hx))) ((Nat.dvd_iff_mod_eq_zero).mp (total ▸ zero))
    intro U uT k kc z
    let W := replicate k (1:ℕ)+U
    have sub : W ≤ V := eq ▸ add_le_add ((replicate_le_replicate _).mpr kc) uT
    have dz : D ∣ W.sum := by dsimp [W];rw [sum_add,counted];exact Nat.dvd_iff_mod_eq_zero.mpr z
    rcases atom _ sub dz with nil|whole
    · have h := congrArg card nil
      simp only [W,card_add,card_replicate,card_zero] at h
      exact Or.inl ⟨by omega,card_eq_zero.mp (by omega)⟩
    · have h := congrArg card whole
      rw [eq] at h
      simp only [W,card_add,card_replicate] at h
      have z := card_le_card uT
      exact Or.inr ⟨by omega,eq_of_le_of_card_le uT (by omega)⟩

theorem group_atom_has_one_layer_in_frequent_generator_coordinates
    {G : Type*} [AddCommGroup G] [DecidableEq G] (g : G) (D : ℕ) (dp : 0<D)
    (ord : addOrderOf g=D) (V : Multiset ℕ) (pos : ∀ t ∈ V, 0<t ∧ t<D)
    (zero : (V.map (fun n => n • g)).sum=0)
    (free : ∀ U < V.map (fun n => n • g),U.sum=0 → U=0)
    (ones : D ≤ 2*(V.map (fun n => n • g)).count g) : V.sum=D := by
  classical
  have val (T : Multiset ℕ) : (T.map (fun n => n • g)).sum=T.sum • g := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih => simp only [map_cons,sum_cons,ih,add_nsmul]
  have single (t : ℕ) (ht : 0<t) (small : t<D) : t • g=g ↔ t=1 := by
    constructor
    · intro eq
      have h : (t-1) • g + g=g := by rw [←succ_nsmul,Nat.sub_add_cancel ht,eq]
      have nul : (t-1) • g=0 := add_right_cancel (by simpa using h : (t-1) • g+g=0+g)
      have dv := addOrderOf_dvd_iff_nsmul_eq_zero.mpr nul
      rw [ord] at dv
      by_contra wrong
      have := Nat.le_of_dvd (by omega : 0<t-1) dv
      omega
    · rintro rfl;simp
  have count (T : Multiset ℕ) (p : ∀ t ∈ T,0<t ∧ t<D) :
      (T.map (fun n => n • g)).count g=T.count 1 := by
    induction T using Multiset.induction_on with
    | empty => simp
    | cons v T ih =>
      rw [map_cons]
      have is := single v (p v (mem_cons_self ..)).1 (p v (mem_cons_self ..)).2
      have rest := ih (fun z hz => p z (mem_cons_of_mem hz))
      by_cases e : v=1
      · subst v;simp [rest]
      · rw [count_cons_of_ne (Ne.symm e),count_cons_of_ne (Ne.symm (is.not.mpr e)),rest]
  rw [count V pos] at ones
  apply many_unit_representatives_of_minimal_cyclic_relation D dp V (fun t ht => ⟨(pos t ht).1,(pos t ht).2.le⟩)
    (ord ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr ((val V) ▸ zero)) _ ones
  intro U le dz
  by_cases eq : U=V
  · exact Or.inr eq
  left
  have z : (U.map (fun n => n • g)).sum=0 := by rw [val];exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (ord ▸ dz)
  have lt : U.map (fun n => n • g)<V.map (fun n => n • g) := lt_of_le_of_ne (map_le_map le) (by
    intro e;have h := congrArg card e;simp only [card_map] at h
    exact eq (eq_of_le_of_card_le le h.ge))
  exact map_eq_zero.mp (free _ lt z)
