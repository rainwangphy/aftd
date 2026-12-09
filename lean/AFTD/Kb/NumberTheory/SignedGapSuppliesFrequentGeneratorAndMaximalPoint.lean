import AFTD.Prelude
import AFTD.Kb.NumberTheory.PositiveCostQuotientSubatom
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M
import AFTD.Kb.Tcs.F

/-!
# signed_gap_supplies_frequent_generator_and_maximal_point

Topic: elementary_number_theory   Node: 64c923913d23

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

Given signed costs with the three-quarter gap in a group of order D, a positive quotient atom determines a full-order phase occurring at least D/2 times and a largest-cost representative of that phase costing at least L. At the endpoint D=4, a three-term atom must have a repeated phase.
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

private theorem proper_subsum_pairing_with_frequency_cap {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (nz : ∀ z ∈ T,z ≠ 0) (free : ∀ U < T,U.sum=0 → U=0)
    (K : ℕ) (high : T.card ≤ 2*K) (freq : ∀ g,T.count g ≤ K) :
    2*T.card ≤ (proper_multiset_subsums T).card+K := by
  classical
  induction T using Multiset.strongInductionOn generalizing K with
  | ih T ih =>
    by_cases small : T.card ≤ K
    · have := atom_proper_subsums_card_ge_length T free;omega
    have ne : T ≠ 0 := by rintro rfl;simp at small
    obtain ⟨a,ha,maxA⟩ := T.toFinset.exists_max_image (fun g => T.count g) (by
      obtain ⟨a,ha⟩ := exists_mem_of_ne_zero ne;exact ⟨a,mem_toFinset.mpr ha⟩)
    have non : (T.toFinset.erase a).Nonempty := by
      by_contra absent
      have empty := Finset.not_nonempty_iff_eq_empty.mp absent
      have all : T=replicate T.card a := eq_replicate_card.mpr (by
        intro g hg;by_contra diff
        have : g ∈ T.toFinset.erase a := Finset.mem_erase.mpr ⟨diff,mem_toFinset.mpr hg⟩
        exact (Finset.notMem_empty g) (empty ▸ this))
      have h := congrArg (Multiset.count a) all
      rw [count_replicate_self] at h
      have := freq a;omega
    obtain ⟨b,hb,maxB⟩ := (T.toFinset.erase a).exists_max_image (fun g => T.count g) non
    obtain ⟨ba,hbt⟩ := Finset.mem_erase.mp hb
    have ab := Ne.symm ba
    have sub : ({a,b}:Multiset G) ≤ T :=
      (cons_le_of_notMem (by simpa using ab : a ∉ ({b} : Multiset _))).mpr
        ⟨mem_toFinset.mp ha,singleton_le.mpr (mem_toFinset.mp hbt)⟩
    obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp sub
    have cmp : R < T := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (Multiset.zero_le _) (by simp))
    have e : R+{a,b}=T := (add_comm ..).trans eq.symm
    have ct := congrArg Multiset.card eq
    rw [card_add,show ({a,b}:Multiset G).card=2 from rfl] at ct
    have kp : 0<K := by omega
    have freq' (g : G) : R.count g ≤ K-1 := by
      have lim := freq g
      by_cases ga : g=a
      · subst g;rw [eq] at lim;simp [ab] at lim;omega
      by_cases gb : g=b
      · subst g;rw [eq] at lim;simp [ba] at lim;omega
      by_cases mem : g ∈ T.toFinset
      · have loA := maxA g mem
        have loB := maxB g (Finset.mem_erase.mpr ⟨ga,mem⟩)
        have sumle := Finset.sum_le_sum_of_subset_of_nonneg
          (show ({a,b,g}:Finset G) ⊆ T.toFinset by
            intro z hz
            simp only [Finset.mem_insert,Finset.mem_singleton] at hz
            rcases hz with rfl|rfl|rfl
            · exact ha
            · exact hbt
            · exact mem) (fun i _ _ => Nat.zero_le (T.count i))
        rw [toFinset_sum_count_eq T] at sumle
        simp [ab,Ne.symm ga,Ne.symm gb] at sumle
        have le := Multiset.count_le_of_le g cmp.le
        omega
      · have z := count_eq_zero.mpr (fun h => mem (mem_toFinset.mpr (mem_of_le cmp.le h)))
        rw [z]
        omega
    have inductionBound := ih R cmp (fun g hg => nz g (mem_of_le cmp.le hg)) (fun U h => free U (h.trans cmp))
      (K-1) (by omega) freq'
    have pack := atom_proper_subsums_card_superadditive R {a,b} (by rwa [e])
    have extra := unequal_pair_three_proper_subsums a b (nz _ (mem_toFinset.mp ha)) (nz _ (mem_toFinset.mp hbt)) ab
    rw [e] at pack
    omega

private theorem endpoint_group_atom_has_frequent_generator
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (T : Multiset G) (free : ∀ U < T,U.sum=0 → U=0) (long : 3*Fintype.card G ≤ 4*T.card)
    (tiny : Fintype.card G=4 → T.card=3 → ∃ z : G,2 ≤ T.count z) :
    ∃ a : G,addOrderOf a=Fintype.card G ∧ T.card ≤ Fintype.card G ∧
      2*T.card ≤ Fintype.card G+T.count a := by
  classical
  let D := Fintype.card G
  have dp : 0<D := Fintype.card_pos
  have np : 0<T.card := by omega
  have sizeLower := atom_proper_subsums_card_ge_length T free
  have un := Finset.card_le_univ (proper_multiset_subsums T)
  have le : T.card ≤ D := sizeLower.trans un
  obtain ⟨a,ha,all⟩ := T.toFinset.exists_max_image (fun g => T.count g) (by
    obtain ⟨a,ha⟩ := exists_mem_of_ne_zero (card_pos.mp np);exact ⟨a,mem_toFinset.mpr ha⟩)
  have fa : 0<T.count a := count_pos.mpr (mem_toFinset.mp ha)
  have maxF (g : G) : T.count g ≤ T.count a := by
    by_cases h : g ∈ T.toFinset
    · exact all g h
    · rw [count_eq_zero.mpr (fun m => h (mem_toFinset.mpr m))];omega
  have dq : addOrderOf a ∣ D := addOrderOf_dvd_card
  have qp := addOrderOf_pos a
  by_cases unit : D=1
  · refine ⟨a,Nat.dvd_one.mp (unit ▸ dq) |>.trans unit.symm,le,?_⟩
    change 2*T.card≤D+T.count a;omega
  have two : 2 ≤ T.card := by dsimp [D] at *;omega
  have nz (g) (hg : g ∈ T) : g ≠ 0 := by
    intro eq
    have sub : ({g}:Multiset G) < T := lt_of_le_of_ne (singleton_le.mpr hg) (by intro e;have := congrArg card e;simp at this;omega)
    have h := free _ sub (by simp [eq]);simp at h
  let K := max (T.count a) ((T.card+1)/2)
  have bound := proper_subsum_pairing_with_frequency_cap T nz free K (by dsimp [K];omega)
    (fun g => (maxF g).trans (le_max_left ..))
  have tiny' : D=4 → T.card=3 → 2≤T.count a := by
    intro dg tg;obtain ⟨g,h⟩ := tiny dg tg;exact h.trans (maxF g)
  have many : 2*T.card ≤ D+T.count a := by
    dsimp only [D] at *
    dsimp only [K] at bound
    omega
  refine ⟨a,?_,le,many⟩
  by_contra! wrong
  obtain ⟨k,eq⟩ := dq
  have k2 : 2 ≤ k := by by_contra! low;interval_cases k <;> simp_all [D]
  have tw := Nat.mul_le_mul_left (addOrderOf a) k2
  change addOrderOf a ≠ D at wrong
  change 3*D≤4*T.card at long
  have sub : replicate (addOrderOf a) a ≤ T := le_count_iff_replicate_le.mp (by omega)
  have proper : replicate (addOrderOf a) a < T := lt_of_le_of_ne sub
    (by intro e;have size := congrArg Multiset.card e;rw [card_replicate] at size;omega)
  have bad := congrArg Multiset.card (free _ proper (by simp))
  rw [card_replicate,card_zero] at bad
  omega

private theorem multiset_cost_frequency_estimate {α G : Type*} [DecidableEq α] [DecidableEq G]
    (U : Multiset α) (phase : α → G) (cost : α → ℤ) (g : G) (p : α) (top : phase p = g)
    (M A d : ℤ) (cap : ∀ z ∈ U,cost z ≤ M) (peak : cost p ≤ A)
    (loss : ∀ z ∈ U,phase z = g → z ≠ p → cost z ≤ A-d) :
    (U.map cost).sum ≤ (U.card:ℤ)*M+((U.map phase).count g:ℕ)*(A-M)-
      (((U.map phase).count g:ℤ)-U.count p)*d := by
  induction U using Multiset.induction_on with
  | empty => simp
  | cons z U ih =>
    have hz := Multiset.mem_cons_self z U
    have ih' := ih (fun v hv => cap v (mem_cons_of_mem hv)) (fun v hv => loss v (mem_cons_of_mem hv))
    simp only [map_cons,sum_cons,card_cons,Nat.cast_add,Nat.cast_one]
    by_cases eq : z = p
    · subst z
      rw [top,count_cons_self,count_cons_self,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      linarith only [ih',peak]
    · rw [count_cons_of_ne (Ne.symm eq)]
      by_cases same : phase z = g
      · rw [same,count_cons_self,Nat.cast_add,Nat.cast_one]
        nlinarith only [ih',loss z hz same eq]
      · rw [count_cons_of_ne (Ne.symm same)]
        linarith only [ih',cap z hz]

theorem signed_gap_supplies_frequent_generator_and_maximal_point
    {α G : Type*} [DecidableEq α] [AddCommGroup G] [Fintype G] [DecidableEq G]
    (O : Multiset α) (phase : α → G) (cost : α → ℤ) (L M : ℤ)
    (long : 3*M ≤ 4*L) (large : 2*(Fintype.card G:ℤ) ≤ M)
    (cap : ∀ p ∈ O,cost p ≤ M) (zero : (O.map phase).sum = 0) (pos : 0 < (O.map cost).sum)
    (tiny : ∀ U ≤ O,(Fintype.card G:ℤ)*L ≤ (U.map cost).sum → Fintype.card G=4 → U.card=3 →
      ∃ z : G,2≤(U.map phase).count z)
    (gap : ∀ U ≤ O,(U.map phase).sum = 0 → 0 < (U.map cost).sum → (Fintype.card G:ℤ)*L ≤ (U.map cost).sum) :
    ∃ U ≤ O, (U.map phase).sum=0 ∧ (Fintype.card G:ℤ)*L ≤ (U.map cost).sum ∧
      (∀ V < U.map phase,V.sum=0 → V=0) ∧ 3*Fintype.card G≤4*U.card ∧
      ∃ p ∈ O, addOrderOf (phase p)=Fintype.card G ∧ L≤cost p ∧
        (∀ z ∈ O,phase z=phase p → cost z≤cost p) ∧ Fintype.card G ≤ 2*(U.map phase).count (phase p) := by
  classical
  obtain ⟨U,uo,uz,bound,free⟩ := positive_cost_quotient_subatom O phase cost _ zero pos gap
  let D : ℤ := Fintype.card G
  have dp : 0 < D := by dsimp [D];exact_mod_cast Fintype.card_pos
  change 2*D ≤ M at large
  change D*L ≤ _ at bound
  have capU (p) (hp : p ∈ U) := cap p (mem_of_le uo hp)
  have tot := Multiset.sum_le_card_nsmul (U.map cost) M (by intro v hv;obtain ⟨p,hp,rfl⟩ := mem_map.mp hv;exact capU p hp)
  simp only [card_map,nsmul_eq_mul] at tot
  have many : 3*Fintype.card G ≤ 4*(U.map phase).card := by
    have h := mul_le_mul_of_nonneg_left long dp.le
    have z : 3*D ≤ 4*(U.card:ℤ) := by
      apply (mul_le_mul_iff_left₀ (by omega : 0 < M)).mp
      nlinarith only [h,bound,tot]
    rw [card_map];dsimp [D] at z;exact_mod_cast z
  obtain ⟨g,ord,le,hi⟩ := endpoint_group_atom_has_frequent_generator _ free many (by
    intro d n;rw [card_map] at n;exact tiny U uo bound d n)
  rw [card_map] at le hi many
  let freq : ℤ := (U.map phase).count g
  have f : 2*(U.card:ℤ) ≤ D+freq := by dsimp [D,freq];exact_mod_cast hi
  have n : (U.card:ℤ) ≤ D := by dsimp [D];exact_mod_cast le
  have mn : 3*D ≤ 4*(U.card:ℤ) := by dsimp [D];exact_mod_cast many
  have fp : 0 < (U.map phase).count g := by
    have h : 0 < freq := by omega
    dsimp [freq] at h
    exact_mod_cast h
  obtain ⟨v,hv,vg⟩ := mem_map.mp (count_pos.mp fp)
  let F := O.toFinset.filter (fun p => phase p = g)
  have fv : v ∈ F := Finset.mem_filter.mpr ⟨mem_toFinset.mpr (mem_of_le uo hv),vg⟩
  obtain ⟨p,hp,maxP⟩ := F.exists_max_image cost ⟨v,fv⟩
  obtain ⟨up,pg⟩ := Finset.mem_filter.mp hp
  have mem := mem_toFinset.mp up
  have mx (z) (hz : z ∈ U) (eq : phase z = g) : cost z ≤ cost p := maxP z (Finset.mem_filter.mpr ⟨mem_toFinset.mpr (mem_of_le uo hz),eq⟩)
  have pf : 0 < freq := by dsimp [freq];exact_mod_cast fp
  have point : L ≤ cost p := by
    by_contra! low
    have sums := multiset_cost_frequency_estimate U phase cost g p pg M (cost p) 0 capU le_rfl
      (fun z hz eq _ => by simpa using mx z hz eq)
    change _ ≤ (U.card:ℤ)*M+freq*(cost p-M)-_ at sums
    have b1 := mul_lt_mul_of_pos_left low pf
    have b2 := mul_le_mul_of_nonneg_left (show M-L ≤ L by omega) (show 0 ≤ D-U.card by omega)
    have b3 := mul_le_mul_of_nonneg_right (show (U.card:ℤ)-freq ≤ D-U.card by omega) (show 0 ≤ M-L by
      by_contra! above
      exact (mul_lt_mul_of_pos_left (show M < L by omega) dp).not_ge (bound.trans (tot.trans (mul_le_mul_of_nonneg_right n (by omega)))))
    nlinarith only [sums,b1,b2,b3,bound]
  refine ⟨U,uo,uz,bound,free,many,p,mem,pg ▸ ord,point,?_,?_⟩
  · intro z hz eq
    exact maxP z (Finset.mem_filter.mpr ⟨mem_toFinset.mpr hz,eq.trans pg⟩)
  · rw [pg]
    omega
