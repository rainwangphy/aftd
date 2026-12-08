import AFTD.Prelude
import AFTD.Kb.NumberTheory.ThreeQuarterGroupAtomHasFrequentGenerator
import AFTD.Kb.Tcs.V

/-!
# finite_group_three_quarter_atom_cost_bound

Topic: elementary_number_theory   Node: f0d53d4e39c4

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

In a zero-sum-free-proper sequence of size greater than three quarters of the group order D, suppose full-order terms cost at most B and every other term costs at most B+q with 0≤q≤B. Then the total cost is at most DB.
-/

set_option maxHeartbeats 1800000

set_option maxRecDepth 12000

open Multiset

private def proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) : Finset G := T.powerset.toFinset.filter (fun U => U ≠ T) |>.image Multiset.sum

private theorem mem_proper_multiset_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (v : G) : v ∈ proper_multiset_subsums T ↔ ∃ U < T,U.sum=v := by
  simp only [proper_multiset_subsums,Finset.mem_image,Finset.mem_filter,Multiset.mem_toFinset,
    Multiset.mem_powerset,lt_iff_le_and_ne]

private theorem atom_proper_subsums_card_superadditive {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S T : Multiset G) (hfree : ∀ U < S+T,U.sum=0 → U=0) :
    (proper_multiset_subsums S).card+(proper_multiset_subsums T).card ≤
      (proper_multiset_subsums (S+T)).card := by
  classical
  let A := proper_multiset_subsums S
  let B := (proper_multiset_subsums T).image (fun t => S.sum+t)
  have sub : A ∪ B ⊆ proper_multiset_subsums (S+T) := by
    intro z hz
    rcases Finset.mem_union.mp hz with a|b
    · obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp a
      exact (mem_proper_multiset_subsums ..).mpr ⟨U,hU.trans_le (Multiset.le_add_right _ _),eU⟩
    · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp b
      obtain ⟨V,hV,rfl⟩ := (mem_proper_multiset_subsums ..).mp ht
      exact (mem_proper_multiset_subsums ..).mpr ⟨S+V,add_lt_add_right hV _,Multiset.sum_add ..⟩
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hb
    obtain ⟨U,hU,eU⟩ := (mem_proper_multiset_subsums ..).mp hz
    obtain ⟨t,ht,et⟩ := Finset.mem_image.mp hb
    obtain ⟨V,hV,ev⟩ := (mem_proper_multiset_subsums ..).mp ht
    let Q := S-U
    have part : Q+U=S := tsub_add_cancel_of_le hU.le
    have qs := congrArg Multiset.sum part
    rw [Multiset.sum_add] at qs
    have qz : (Q+V).sum=0 := by
      rw [Multiset.sum_add]
      apply add_left_cancel (a:=U.sum)
      calc
        _ = S.sum+V.sum := by rw [←qs]; abel
        _ = U.sum := by rw [ev]; exact et.trans eU.symm
        _ = U.sum+0 := (add_zero _).symm
    have qle : Q ≤ S := by rw [←part];exact Multiset.le_add_right _ _
    have qzero := hfree (Q+V) (add_lt_add_of_le_of_lt qle hV) qz
    have q0 : Q=0 := le_antisymm (by simpa only [qzero] using Multiset.le_add_right Q V) (Multiset.zero_le _)
    rw [q0,zero_add] at part
    exact hU.ne part
  have cardB : B.card=(proper_multiset_subsums T).card :=
    Finset.card_image_of_injective _ (fun _ _ e => add_left_cancel e)
  have H := Finset.card_le_card sub
  rwa [Finset.card_union_of_disjoint dis,cardB] at H

private theorem atom_proper_subsums_card_ge_length {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Multiset G) (hfree : ∀ U < S,U.sum=0 → U=0) : S.card ≤ (proper_multiset_subsums S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | @cons a S ih =>
    have eq : a ::ₘ S = S+{a} := by rw [←Multiset.singleton_add,add_comm]
    rw [eq] at hfree ⊢
    have le : S ≤ S+{a} := Multiset.le_add_right _ _
    have old := ih (fun U h => hfree U (h.trans_le le))
    have mem : (0:G) ∈ proper_multiset_subsums {a} := (mem_proper_multiset_subsums ..).mpr
      ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    have card := Finset.card_pos.mpr ⟨_,mem⟩
    have h := atom_proper_subsums_card_superadditive S {a} hfree
    simp only [Multiset.card_add,Multiset.card_singleton];omega

theorem finite_group_three_quarter_atom_cost_bound
    {α G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (U : Multiset α)
    (phase : α → G) (cost : α → ℤ) (B q : ℤ) (nonneg : 0 ≤ q) (large : q ≤ B)
    (good : ∀ p ∈ U, addOrderOf (phase p) = Fintype.card G → cost p ≤ B)
    (cap : ∀ p ∈ U,cost p ≤ B+q)
    (free : ∀ V < U.map phase,V.sum = 0 → V = 0)
    (long : 3*Fintype.card G < 4*U.card) :
    (U.map cost).sum ≤ (Fintype.card G:ℤ)*B := by
  classical
  let T := U.map phase
  have size : T.card = U.card := card_map .. 
  have len : U.card ≤ Fintype.card G := by
    have le := atom_proper_subsums_card_ge_length T free
    exact size ▸ le.trans (Finset.card_le_univ _)
  have one (cg : Fintype.card G = 1) : (U.map cost).sum ≤ (Fintype.card G:ℤ)*B := by
    have le := Multiset.sum_le_card_nsmul (U.map cost) B (by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
      apply good p hp
      have d := addOrderOf_dvd_card (x:=phase p)
      rw [cg] at d ⊢
      exact Nat.dvd_one.mp d)
    simp only [card_map,nsmul_eq_mul] at le
    exact le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by omega))
  by_cases cg : Fintype.card G = 1
  · exact one cg
  obtain ⟨a,ord,_,freq⟩ := three_quarter_group_atom_has_frequent_generator T free (by omega)
  have estimate (W : Multiset α) (wle : W ≤ U) :
      (W.map cost).sum ≤ (W.card:ℤ)*B+q*((W.card:ℤ)-((W.map phase).count a:ℕ)) := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons p W ih =>
      have hp := mem_of_le wle (mem_cons_self ..)
      have h := ih ((le_cons_self ..).trans wle)
      simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one]
      by_cases eq : phase p = a
      · rw [eq,count_cons_self,Nat.cast_add,Nat.cast_one]
        have := good p hp (eq ▸ ord)
        nlinarith only [h,this]
      · rw [count_cons_of_ne (Ne.symm eq)]
        have := cap p hp
        nlinarith only [h,this]
  have est := estimate U le_rfl
  have f : 2*(U.card:ℤ) ≤ (Fintype.card G:ℤ)+(T.count a:ℕ) := by rw [← size];exact_mod_cast freq
  change (U.map cost).sum ≤ (U.card:ℤ)*B+q*((U.card:ℤ)-(T.count a:ℕ)) at est
  have dl : (U.card:ℤ) ≤ Fintype.card G := by exact_mod_cast len
  have bound := mul_le_mul_of_nonneg_left (show (U.card:ℤ)-(T.count a:ℕ) ≤ 
      ((Fintype.card G:ℤ)-U.card) by linarith) nonneg
  have h := mul_le_mul_of_nonneg_right large (sub_nonneg.mpr dl)
  nlinarith only [est,bound,h]
