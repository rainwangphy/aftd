import AFTD.Prelude
import AFTD.Kb.NumberTheory.SubmultisetLiftsThroughMap
import AFTD.Kb.Tcs.ExistsSubmultisetCardEq
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# modular_short_first_block_partition

Topic: elementary_number_theory   Node: 3493498986fd

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1.

A nonempty multiset of natural offsets of sum divisible by m can be partitioned into modular zero-sum blocks of at most m terms. All blocks of exactly m terms share one generating residue.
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

private theorem full_cyclic_no_short_implies_constant (m : ℕ) [NeZero m] (hm : 2 ≤ m)
    (T : Multiset (ZMod m)) (len : T.card = m)
    (free : ∀ U < T, U.sum = 0 → U = 0) :
    ∃ g : ZMod m, T = replicate m g ∧ addOrderOf g = m := by
  classical
  have ne : T ≠ 0 := by intro e; simp [e] at len; omega
  obtain ⟨g,hg⟩ := exists_mem_of_ne_zero ne
  have nz (v) (hv : v ∈ T) : v ≠ 0 := by
    intro e
    have proper : ({v} : Multiset _) < T := lt_of_le_of_ne (singleton_le.mpr hv)
      (by intro h; have := congrArg card h; simp [len] at this; omega)
    have := free _ proper (by simp [e])
    simpa using this
  have allsame : T = replicate m g := by
    apply Eq.trans _ (congrArg (fun k => replicate k g) len)
    apply eq_replicate_card.mpr
    intro v hv
    by_contra diff
    have R : ({v,g} : Multiset _) ≤ T := by
      exact (cons_le_of_notMem (by simpa using diff : v ∉ ({g} : Multiset _))).mpr ⟨hv,singleton_le.mpr hg⟩
    obtain ⟨S,e⟩ := Multiset.le_iff_exists_add.mp R
    have f : ∀ U < S+{v,g}, U.sum=0 → U=0 := by simpa only [e,add_comm] using free
    have bound := atom_proper_subsums_card_superadditive S {v,g} f
    have base := atom_proper_subsums_card_ge_length S (fun U h => f U (h.trans_le (le_add_right _ _)))
    have extra := unequal_pair_three_proper_subsums v g (nz v hv) (nz g hg) diff
    have up := Finset.card_le_univ (proper_multiset_subsums (S+{v,g}))
    rw [ZMod.card] at up
    have size := congrArg card e
    simp [len] at size
    omega
  let n := addOrderOf g
  have hn : 0 < n := addOrderOf_pos g
  have nle : n ≤ m := by simpa [n,ZMod.card] using (addOrderOf_le_card_univ (x:=g))
  refine ⟨g,allsame,le_antisymm nle ?_⟩
  by_contra! small
  have bad : replicate n g < T := lt_of_le_of_ne
    (allsame ▸ (replicate_le_replicate _).mpr nle)
    (by intro eq;have := congrArg card eq;simp [len] at this;omega)
  have e := free _ bad (by rw [sum_replicate];exact addOrderOf_nsmul_eq_zero g)
  have := congrArg card e
  simp at this
  omega

private theorem no_short_modular_tail_residue (m : ℕ) (hm : 2 ≤ m) (T : Multiset ℕ)
    (long : m ≤ T.card)
    (free : ∀ U ≤ T, U.card < m → m ∣ U.sum → U = 0) :
    ∃ g : ℕ, 0 < g ∧ g < m ∧ m.Coprime g ∧ ∀ v ∈ T, v % m = g := by
  classical
  letI : NeZero m := ⟨by omega⟩
  let red (v : ℕ) : ZMod m := v
  have castsum (S : Multiset ℕ) : (S.map red).sum = (S.sum : ZMod m) := by
    induction S using Multiset.induction_on <;> simp_all [red]
  have homogeneous (S : Multiset ℕ) (hS : S ≤ T) (size : S.card = m) :
      ∃ z : ZMod m, S.map red = replicate m z ∧ addOrderOf z = m := by
    apply full_cyclic_no_short_implies_constant m hm _ (by simpa using size)
    intro U less z
    obtain ⟨V,le,eq⟩ := submultiset_lifts_through_map red S U less.le
    have smaller := card_lt_card less
    rw [card_map,size,← eq,card_map] at smaller
    have dv : m ∣ V.sum := (ZMod.natCast_eq_zero_iff ..).mp (by rw [← castsum,eq,z])
    have := free V (le.trans hS) smaller dv
    simpa [this] using eq.symm
  obtain ⟨S,hS,size⟩ := exists_submultiset_card_eq T m long
  obtain ⟨z,e,ord⟩ := homogeneous S hS size
  have zs : z.val < m := z.val_lt
  have cg : m.Coprime z.val := by
    have ord' := ZMod.addOrderOf_coe z.val (show m ≠ 0 by omega)
    rw [ZMod.natCast_zmod_val,ord] at ord'
    have pos := Nat.gcd_pos_of_pos_left z.val (show 0 < m by omega)
    have cancel := Nat.div_mul_cancel (Nat.gcd_dvd_left m z.val)
    rw [← ord'] at cancel
    change m.gcd z.val = 1
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) (by simpa using cancel)
  have gz : 0 < z.val := by
    by_contra! hz
    have eq : z.val = 0 := by omega
    simp [eq,Nat.Coprime] at cg
    omega
  obtain ⟨a,ha⟩ := exists_mem_of_ne_zero (show S ≠ 0 by intro h;simp [h] at size;omega)
  have az : red a = z := eq_of_mem_replicate (e ▸ mem_map_of_mem red ha)
  refine ⟨z.val,gz,zs,cg,?_⟩
  intro v hv
  have vv : red v = z := by
    by_cases same : v = a
    · simpa [same] using az
    have pair : ({a,v} : Multiset _) ≤ T := by
      exact (cons_le_of_notMem (by simpa using Ne.symm same : a ∉ ({v} : Multiset _))).mpr
        ⟨mem_of_le hS ha,singleton_le.mpr hv⟩
    obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp pair
    have cr := congrArg card eq
    simp at cr
    obtain ⟨K,hK,ck⟩ := exists_submultiset_card_eq R (m-2) (by omega)
    have sub : {a,v}+K ≤ T := eq ▸ add_le_add_right hK _
    obtain ⟨w,ew,_⟩ := homogeneous _ sub (by simp [ck];omega)
    have va : red a = w := eq_of_mem_replicate (ew ▸ mem_map_of_mem red (by simp))
    have vv : red v = w := eq_of_mem_replicate (ew ▸ mem_map_of_mem red (by simp))
    exact vv.trans (va.symm.trans az)
  simpa only [red,ZMod.val_natCast] using congrArg ZMod.val vv

theorem modular_short_first_block_partition (m : ℕ) (hm : 2 ≤ m) (T : Multiset ℕ)
    (hz : m ∣ T.sum) :
    ∃ (B : Multiset (Multiset ℕ)) (g : ℕ), B.join = T ∧ 0 < g ∧ g < m ∧ m.Coprime g ∧
      ∀ S ∈ B, 0 < S.card ∧ S.card ≤ m ∧ m ∣ S.sum ∧
        (S.card = m → ∀ v ∈ S, v % m = g) := by
  classical
  induction T using Multiset.strongInductionOn with
  | ih T ih =>
    by_cases empty : T = 0
    · exact ⟨0,1,by simp [empty],by omega,by omega,by simp,by simp⟩
    by_cases short : ∃ U ≤ T, U ≠ 0 ∧ U.card < m ∧ m ∣ U.sum
    · obtain ⟨U,hU,ne,size,dvd⟩ := short
      obtain ⟨R,eq⟩ := Multiset.le_iff_exists_add.mp hU
      have lt : R < T := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) (Ne.symm ne))
      have dr : m ∣ R.sum := by
        rw [eq,sum_add] at hz
        exact (Nat.dvd_add_right dvd).mp hz
      obtain ⟨B,g,join,g0,gm,cop,good⟩ := ih R lt dr
      refine ⟨U ::ₘ B,g,by simp [join,eq],g0,gm,cop,?_⟩
      intro S hs
      rcases mem_cons.mp hs with rfl|hs
      · exact ⟨card_pos.mpr ne,size.le,dvd,by omega⟩
      · exact good S hs
    · push_neg at short
      have free (U : Multiset ℕ) (le : U ≤ T) (lt : U.card < m) (dv : m ∣ U.sum) : U = 0 :=
        by
          by_contra ne
          exact short U le ne lt dv
      have long : m ≤ T.card := by by_contra! le; exact empty (free T le_rfl le hz)
      obtain ⟨g,g0,gm,cop,allg⟩ := no_short_modular_tail_residue m hm T long free
      have uniform (R : Multiset ℕ) (le : R ≤ T) (dz : m ∣ R.sum) :
          ∃ B : Multiset (Multiset ℕ), B.join = R ∧
            ∀ S ∈ B, S.card = m ∧ m ∣ S.sum ∧ ∀ v ∈ S, v % m = g := by
        induction R using Multiset.strongInductionOn with
        | ih R ihR =>
          by_cases e : R = 0
          · exact ⟨0,by simp [e],by simp⟩
          have rl : m ≤ R.card := by by_contra! lt;exact e (free R le lt dz)
          obtain ⟨S,leS,sz⟩ := exists_submultiset_card_eq R m rl
          have same (v) (hv : v ∈ S) := allg v (mem_of_le (leS.trans le) hv)
          have md : (S.map (fun v : ℕ => (v : ZMod m))).sum = 0 := by
            have eq : S.map (fun v : ℕ => (v : ZMod m)) = replicate m (g : ZMod m) := by
              have all : S.map (fun v : ℕ => (v : ZMod m)) =
                  replicate (S.map (fun v : ℕ => (v : ZMod m))).card (g : ZMod m) := eq_replicate_card.mpr (by
                intro z hz
                obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
                exact (ZMod.natCast_eq_natCast_iff ..).mpr (by simpa [Nat.ModEq,Nat.mod_eq_of_lt gm] using same v hv))
              simpa only [card_map,sz] using all
            simp [eq,nsmul_eq_mul]
          have ds : m ∣ S.sum := (ZMod.natCast_eq_zero_iff ..).mp (by
            simpa only [← Nat.cast_multiset_sum] using md)
          obtain ⟨K,eq⟩ := Multiset.le_iff_exists_add.mp leS
          have prev : K < R := eq ▸ lt_add_of_pos_left _ (lt_of_le_of_ne (zero_le _) (Ne.symm (card_pos.mp (by omega : 0 < S.card))))
          obtain ⟨B,j,ok⟩ := ihR K prev (prev.le.trans le) (by rw [eq,sum_add] at dz; exact (Nat.dvd_add_right ds).mp dz)
          refine ⟨S ::ₘ B,by simp [eq,j],?_⟩
          intro U hU
          rcases mem_cons.mp hU with rfl|hu
          · exact ⟨sz,ds,same⟩
          · exact ok U hu
      obtain ⟨B,j,ok⟩ := uniform T le_rfl hz
      refine ⟨B,g,j,g0,gm,cop,?_⟩
      intro S hS
      obtain ⟨size,dvd,res⟩ := ok S hS
      exact ⟨by omega,size.le,dvd,fun _ => res⟩
