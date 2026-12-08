import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# finite_group_near_full_atom_cost_bound

Topic: elementary_number_theory   Node: 638c06b91b79

Provenance: helper lemma. arXiv:2610.16562, Theorem 1 and Conjecture 1. Symmetric lattice-strip selection uses the classical integer Helly parity argument.

Let a sequence of N terms in a finite abelian group of order D have no proper nonempty zero sum and satisfy 6N>5D. If terms with full-order phase cost at most B and the others cost at most B+q, with 0≤2q≤B, its total cost is at most DB.
-/

set_option maxHeartbeats 1200000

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

private theorem unequal_pair_three_proper_subsums {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (a b : G) (ha : a ≠ 0) (hb : b ≠ 0) (ab : a ≠ b) :
    3 ≤ (proper_multiset_subsums ({a,b}:Multiset G)).card := by
  have sub : ({0,a,b}:Finset G) ⊆ proper_multiset_subsums ({a,b}:Multiset G) := by
    intro z hz
    rcases (show z=0 ∨ z=a ∨ z=b by simpa using hz) with hz|hz|hz
    all_goals subst z
    · exact (mem_proper_multiset_subsums ..).mpr ⟨0,lt_of_le_of_ne (Multiset.zero_le _) (by simp),by simp⟩
    · exact (mem_proper_multiset_subsums ..).mpr ⟨{a},lt_of_le_of_ne (Multiset.singleton_le.mpr (by simp))
        (by intro e;have := congrArg Multiset.card e;simp at this),by simp⟩
    · exact (mem_proper_multiset_subsums ..).mpr ⟨{b},lt_of_le_of_ne (Multiset.singleton_le.mpr (by simp))
        (by intro e;have := congrArg Multiset.card e;simp at this),by simp⟩
  simpa [ha.symm,hb.symm,ab] using Finset.card_le_card sub

private theorem finite_atom_frequent_residue_from_pairing {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (nz : ∀ z ∈ T, z ≠ 0) (free : ∀ U < T, U.sum=0 → U=0) :
    ∃ a : G, 3*T.card ≤ 2*(proper_multiset_subsums T).card + T.count a := by
  classical
  induction T using Multiset.strongInductionOn with
  | ih T ih =>
    by_cases pair : ∃ a ∈ T,∃ b ∈ T,a ≠ b
    · obtain ⟨a,ha,b,hb,ab⟩ := pair
      have sub : ({a,b}:Multiset G) ≤ T :=
        (cons_le_of_notMem (by simpa using ab : a ∉ ({b} : Multiset _))).mpr ⟨ha,singleton_le.mpr hb⟩
      obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp sub
      have cmp : R < T := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (Multiset.zero_le _) (by simp))
      obtain ⟨g,many⟩ := ih R cmp (fun z hz => nz z (Multiset.mem_of_le cmp.le hz))
        (fun U h => free U (h.trans cmp))
      have e : R+{a,b}=T := (add_comm ..).trans eq.symm
      have pack := atom_proper_subsums_card_superadditive R {a,b} (by rwa [e])
      have extra := unequal_pair_three_proper_subsums a b (nz a ha) (nz b hb) ab
      rw [e] at pack
      have ct := congrArg Multiset.card eq
      have two : ({a,b}:Multiset G).card=2 := rfl
      rw [card_add,two] at ct
      have cg := Multiset.count_le_of_le g cmp.le
      exact ⟨g,by omega⟩
    · by_cases nonempty : T=0
      · exact ⟨0,by simp [nonempty]⟩
      obtain ⟨a,ha⟩ := exists_mem_of_ne_zero nonempty
      have all : T=replicate T.card a := eq_replicate_card.mpr (fun b hb => by by_contra ne;exact pair ⟨b,hb,a,ha,ne⟩)
      have count : T.count a=T.card := (congrArg (Multiset.count a) all).trans (count_replicate_self ..)
      have le := atom_proper_subsums_card_ge_length T free
      exact ⟨a,by omega⟩

private theorem near_full_finite_group_atom_generator_count
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (nz : ∀ z ∈ T,z ≠ 0) (free : ∀ U < T,U.sum=0 → U=0)
    (long : 5*Fintype.card G < 6*T.card) :
    ∃ a : G, addOrderOf a=Fintype.card G ∧
      T.card ≤ Fintype.card G ∧ 3*T.card ≤ 2*Fintype.card G+T.count a := by
  classical
  obtain ⟨a,cap⟩ := finite_atom_frequent_residue_from_pairing T nz free
  have un := Finset.card_le_univ (proper_multiset_subsums T)
  have len := atom_proper_subsums_card_ge_length T free
  have dq : addOrderOf a ∣ Fintype.card G := addOrderOf_dvd_card
  have dp : 0 < Fintype.card G := Fintype.card_pos
  have qp : 0 < addOrderOf a := addOrderOf_pos a
  refine ⟨a,?_,by omega,by omega⟩
  by_contra wrong
  obtain ⟨k,eq⟩ := dq
  have k2 : 2 ≤ k := by by_contra! l;interval_cases k <;> simp_all
  have tw := Nat.mul_le_mul_left (addOrderOf a) k2
  have more : addOrderOf a < T.card := by omega
  have sub : replicate (addOrderOf a) a ≤ T := le_count_iff_replicate_le.mp (by omega)
  have proper : replicate (addOrderOf a) a < T := lt_of_le_of_ne sub
    (by intro e; have sz := congrArg Multiset.card e;rw [card_replicate] at sz;omega)
  have no := free _ proper (by simp)
  have sz := congrArg Multiset.card no
  rw [card_replicate,card_zero] at sz
  exact qp.ne' sz

theorem finite_group_near_full_atom_cost_bound
    {α G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (U : Multiset α)
    (phase : α → G) (cost : α → ℤ) (B q : ℤ) (nonneg : 0 ≤ q) (large : 2*q ≤ B)
    (good : ∀ p ∈ U, addOrderOf (phase p)=Fintype.card G → cost p ≤ B)
    (cap : ∀ p ∈ U,cost p ≤ B+q)
    (free : ∀ V < U.map phase,V.sum=0 → V=0)
    (long : 5*Fintype.card G < 6*U.card) :
    (U.map cost).sum ≤ (Fintype.card G:ℤ)*B := by
  classical
  let T := U.map phase
  have size : T.card=U.card := card_map .. 
  have len : U.card ≤ Fintype.card G := by
    have le := atom_proper_subsums_card_ge_length T free
    exact size ▸ le.trans (Finset.card_le_univ _)
  have one (cg : Fintype.card G=1) : (U.map cost).sum ≤ (Fintype.card G:ℤ)*B := by
    have le := Multiset.sum_le_card_nsmul (U.map cost) B (by
      intro v hv
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hv
      apply good p hp
      have d := addOrderOf_dvd_card (x:=phase p)
      rw [cg] at d ⊢
      exact Nat.dvd_one.mp d)
    simp only [card_map,nsmul_eq_mul] at le
    exact le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast len) (by omega))
  by_cases cg : Fintype.card G=1
  · exact one cg
  have d0 : 0 < Fintype.card G := Fintype.card_pos
  have two : 2 ≤ T.card := by omega
  have nz (z : G) (hz : z ∈ T) : z ≠ 0 := by
    intro e
    have sub : ({z}:Multiset G) < T := lt_of_le_of_ne (singleton_le.mpr hz) (by
      intro eq;have h := congrArg Multiset.card eq;simp at h;omega)
    have bad := free _ sub (by simp [e])
    simp at bad
  obtain ⟨a,ord,_,freq⟩ := near_full_finite_group_atom_generator_count T nz free (by omega)
  have estimate (W : Multiset α) (wle : W ≤ U) :
      (W.map cost).sum ≤ (W.card:ℤ)*B+q*((W.card:ℤ)-((W.map phase).count a:ℕ)) := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons p W ih =>
      have hp := mem_of_le wle (mem_cons_self ..)
      have h := ih ((le_cons_self ..).trans wle)
      simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one]
      by_cases eq : phase p=a
      · rw [eq,count_cons_self,Nat.cast_add,Nat.cast_one]
        have := good p hp (eq ▸ ord)
        nlinarith only [h,this]
      · rw [count_cons_of_ne (Ne.symm eq)]
        have := cap p hp
        nlinarith only [h,this]
  have est := estimate U le_rfl
  have f : 3*(U.card:ℤ) ≤ 2*(Fintype.card G:ℤ)+(T.count a:ℕ) := by rw [← size];exact_mod_cast freq
  change (U.map cost).sum ≤ (U.card:ℤ)*B+q*((U.card:ℤ)-(T.count a:ℕ)) at est
  have dl : (U.card:ℤ) ≤ Fintype.card G := by exact_mod_cast len
  have bound := mul_le_mul_of_nonneg_left (show (U.card:ℤ)-(T.count a:ℕ) ≤
      2*((Fintype.card G:ℤ)-U.card) by linarith) nonneg
  have h := mul_le_mul_of_nonneg_right large (sub_nonneg.mpr dl)
  nlinarith only [est,bound,h]
