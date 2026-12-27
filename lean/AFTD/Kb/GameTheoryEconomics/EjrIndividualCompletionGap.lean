import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrReplicaDeadlineCost
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsDroopEjrPlus

/-!
# ejr_individual_completion_gap

Topic: social_choice   Node: 8ee65755b1ce

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:2302.01989 Proposition 8 for adjacent sizes without a prescribed prefix, arXiv:2508.00811 Definition 12 for Droop-EJR+, and arXiv:2612.35194 pp. 2–3 for the unrestricted ranking question. AFTD experiments 83078, 83092, 83140 and 83158 identified and checked the base instance.

For every positive natural number h, there is an approval profile A on 20h voters and 9h candidates and three permutations σ, τ, ρ of Fin (9h) with the following properties. Write W(π,k) for the set of candidates whose zero-based rank under π is less than k. The prefixes of σ and τ are equal as sets at every natural k ≤ 3h. Both EJR and Droop-EJR+ hold for the size-k prefix of σ at each k ≤ 9h with k < 4h or k ≥ 5h, for the size-k prefix of τ at each k < 5h, and for the size-k prefix of ρ at every k ≤ 9h. For all natural a ≥ 4h and b ≥ 5h and any U ⊆ V satisfying EJR at sizes a and b respectively, twice the cardinality of U intersected with W(σ,3h), plus 4h, is at most a+b. For every permutation π with W(π,3h) = W(σ,3h) there exists a finite set D of exactly h natural numbers in [4h,6h) such that the prefix of π fails EJR at each k in D.
-/

namespace EJRReplica
open Finset
variable {n m h : ℕ}

def liftOrder (h : ℕ) (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m*h)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr σ (Equiv.refl _)).trans finProdFinEquiv)

theorem lift_rank (σ : Equiv.Perm (Fin m)) (j : Fin h) (c : Fin m) :
    (liftOrder h σ (slot m j c)).val = j.val + h * (σ c).val := by
  change ((liftOrder h σ) (finProdFinEquiv (c,j))).val = _
  rw [liftOrder,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem floor_in (σ : Equiv.Perm (Fin m)) (j : Fin h) (k : ℕ) :
    pref σ (k / h) ⊆ part j (pref (liftOrder h σ) k) := by
  intro c hc
  have v := (mem_filter.mp hc).2
  rw [mem_part]
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [lift_rank]
  have u := (Nat.mul_le_mul_left h v).trans (Nat.mul_div_le k h)
  rw [Nat.mul_succ] at u
  omega

def Guard (A : Fin n → Finset (Fin m)) (V : Finset (Fin m)) (q : ℕ) : Prop :=
  ∀ c ∉ V, ∀ r : ℕ, 1 ≤ r →
      (q+1) * (univ.filter fun i => c ∈ A i ∧ (A i ∩ V).card < r).card ≤ r*n

theorem guard_ok (hn : 0 < n) (A : Fin n → Finset (Fin m)) {V : Finset (Fin m)} {q : ℕ}
    (card : V.card = q) (bound : Guard A V q) :
    is_ejr_committee A q V ∧ is_droop_ejr_plus A q V := by
  have witness (r : ℕ) (hr : 1 ≤ r) (S : Finset (Fin n))
      (lt : r*n < (q+1)*S.card) (c : Fin m) (nc : c ∉ V) (all : ∀ i ∈ S, c ∈ A i) :
      ∃ i ∈ S, r ≤ (A i ∩ V).card := by
    by_contra! bad
    apply lt.not_ge
    refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) (bound c nc r hr)
    exact fun i hi => mem_filter.mpr ⟨mem_univ _,all i hi,bad i hi⟩
  refine ⟨⟨card,?_⟩,?_⟩
  · intro r hr S co
    have sel := co.2
    have pos : 0 < S.card := by
      have big := lt_of_lt_of_le (Nat.mul_pos hr hn) co.1
      by_contra! bad
      rw [show S.card = 0 by omega,zero_mul] at big
      omega
    have lt := lt_of_le_of_lt co.1 (show S.card*q < (q+1)*S.card by
      rw [Nat.add_mul,one_mul,mul_comm q]; omega)
    by_cases z : (univ.filter fun c => ∀ i ∈ S, c ∈ A i) ⊆ V
    · obtain ⟨i,hi⟩ := card_pos.mp pos
      exact ⟨i,hi,sel.trans (card_le_card (subset_inter
        (fun c hc => (mem_filter.mp hc).2 i hi) z))⟩
    obtain ⟨d,hd,nd⟩ := not_subset.mp z
    exact witness r hr S lt d nd (mem_filter.mp hd).2
  · rintro r hr _ S lt ⟨c,nc,all⟩
    exact witness r hr S lt c nc all

theorem lift_guard (A : Fin n → Finset (Fin m)) (σ : Equiv.Perm (Fin m))
    (hn : 0 < n) (hh : 0 < h) {k : ℕ} (hk : k ≤ m*h)
    (b : Guard A (pref σ (k / h)) (k / h)) :
    is_ejr_committee (copies h A) k (pref (liftOrder h σ) k) ∧
      is_droop_ejr_plus (copies h A) k (pref (liftOrder h σ) k) := by
  refine guard_ok (Nat.mul_pos hn hh) _ (pref_card _ hk) ?_
  intro c nc r hr
  let W := pref (liftOrder h σ) k
  let V := pref σ (k / h)
  obtain ⟨x,hx⟩ := slot_of_block (block c) c rfl
  generalize hj : block c = j at hx
  subst c
  have inc := floor_in σ j k
  have out : x ∉ V := fun inV => nc ((mem_part ..).mp (inc inV))
  let T := univ.filter fun i => x ∈ A i ∧ (A i ∩ V).card < r
  have sub : (univ.filter fun u => slot m j x ∈ copies h A u ∧
      (copies h A u ∩ W).card < r) ⊆ T.map (slot n j) := by
    intro u hu
    obtain ⟨_,app,low⟩ := mem_filter.mp hu
    have same : block u = j := by
      unfold copies at app
      obtain ⟨z,_,e⟩ := mem_map.mp app
      simpa only [slot_block] using congrArg (block (m := m) (h := h)) e
    obtain ⟨v,rfl⟩ := slot_of_block j u same
    rw [copies_slot,mem_map] at app
    obtain ⟨z,hz,zx⟩ := app
    have ez := (slot m j).injective zx
    subst z
    rw [utility] at low
    exact mem_map.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hz,
      lt_of_le_of_lt (card_le_card (inter_subset_inter_left inc)) low⟩,rfl⟩
  have cnt := card_le_card sub
  rw [card_map] at cnt
  have ceil : k+1 ≤ (k/h+1)*h := (Nat.div_lt_iff_lt_mul hh).mp (Nat.lt_succ_self _)
  refine (Nat.mul_le_mul ceil cnt).trans ?_
  calc
    _ = ((k/h+1)*T.card)*h := by ring
    _ ≤ (r*n)*h := Nat.mul_le_mul_right _ (b x out r hr)
    _ = _ := Nat.mul_assoc .. 

end EJRReplica

namespace EJRGap
open Finset EJRReplica

private def prof (i : Fin 20) : Finset (Fin 9) :=
  if i.val = 0 then {7,8}
  else if i.val ≤ 4 then {7,3,5}
  else if i.val ≤ 8 then {8,4,6}
  else if i.val ≤ 10 then {0,3,5}
  else if i.val ≤ 12 then {2,3,5}
  else if i.val ≤ 16 then {1,4,6}
  else if i.val = 17 then {0}
  else if i.val = 18 then {2}
  else {1}

private def X : Finset (Fin 20) := {0,1,2,3,4}
private def Y : Finset (Fin 20) := {0,5,6,7,8}
private def P : Finset (Fin 20) := {1,2,3,4,9,10,11,12}
private def Q : Finset (Fin 20) := {5,6,7,8,13,14,15,16}
private def old : Finset (Fin 9) := {0,1,2}
private def left : Finset (Fin 9) := {3,5}
private def right : Finset (Fin 9) := {4,6}
private def hub : Finset (Fin 9) := {7,8}
private def main : Equiv.Perm (Fin 9) := Equiv.refl _
private def early : Equiv.Perm (Fin 9) := Equiv.swap 3 7
private def full : Equiv.Perm (Fin 9) := Equiv.swap 2 7

private theorem short_guard (q : ℕ) (σ : Equiv.Perm (Fin 9))
    (small : ∀ c ∉ pref σ q, ∀ r : Fin 4, 1 ≤ r.val →
      (q+1) * (univ.filter fun i => c ∈ prof i ∧
        (prof i ∩ pref σ q).card < r.val).card ≤ r.val*20) :
    Guard prof (pref σ q) q := by
  intro c miss r hr
  by_cases h : r < 4
  · exact small c miss ⟨r,h⟩ hr
  have three := small c miss 3 (by decide)
  have cnt (i : Fin 20) : (prof i).card ≤ 3 := by fin_cases i <;> decide
  have all (i : Fin 20) (hi : c ∈ prof i) : (prof i ∩ pref σ q).card < 3 := by
    have lt := card_lt_card (show prof i ∩ pref σ q ⊂ prof i from
      ⟨inter_subset_left,fun sub => miss (mem_inter.mp (sub hi)).2⟩)
    exact lt.trans_le (cnt i)
  apply le_trans _ (three.trans (Nat.mul_le_mul_right _ (show (3 : Fin 4).val ≤ r by
    change 3 ≤ r
    omega)))
  refine Nat.mul_le_mul_left _ (card_le_card ?_)
  intro i hi
  have a := (mem_filter.mp hi).2.1
  exact mem_filter.mpr ⟨mem_univ _,a,all i a⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table_main (q : Fin 10) (ne : q.val ≠ 4) :
    Guard prof (pref main q.val) q.val := by
  apply short_guard
  revert ne
  fin_cases q <;> decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem table_full (q : Fin 10) :
    Guard prof (pref full q.val) q.val := by
  apply short_guard
  fin_cases q <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem table_early (q : Fin 5) :
    Guard prof (pref early q.val) q.val := by
  apply short_guard
  fin_cases q <;> decide +kernel

private theorem split_count (W : Finset (Fin 9)) :
    (W ∩ old).card + (W ∩ left).card + (W ∩ right).card + (W ∩ hub).card ≤ W.card := by
  have join (S T : Finset (Fin 9)) (hd : Disjoint S T) :
      (W ∩ S).card + (W ∩ T).card = (W ∩ (S ∪ T)).card := by
    rw [inter_union_distrib_left,card_union_of_disjoint]
    exact hd.mono inter_subset_right inter_subset_right
  rw [join old left (by decide),join _ right (by decide),join _ hub (by decide)]
  exact card_le_card inter_subset_left

private theorem one_hit (S : Finset (Fin 20)) (T U : Finset (Fin 9))
    (support : ∀ i ∈ S, prof i ⊆ T ∪ hub)
    (paid : ∃ i ∈ S, 1 ≤ (prof i ∩ U).card) :
    1 ≤ (U ∩ T).card ∨ 1 ≤ (U ∩ hub).card := by
  obtain ⟨i,hi,l⟩ := paid
  obtain ⟨c,hc⟩ := card_pos.mp l
  obtain ⟨app,win⟩ := mem_inter.mp hc
  rcases mem_union.mp (support i hi app) with ht|hb
  · exact Or.inl (card_pos.mpr ⟨c,mem_inter.mpr ⟨win,ht⟩⟩)
  exact Or.inr (card_pos.mpr ⟨c,mem_inter.mpr ⟨win,hb⟩⟩)

private theorem two_hit (S : Finset (Fin 20)) (T U : Finset (Fin 9))
    (support : ∀ i ∈ S, (prof i \ T).card ≤ 1)
    (paid : ∃ i ∈ S, 2 ≤ (prof i ∩ U).card) :
    1 ≤ (U ∩ T).card := by
  obtain ⟨i,hi,l⟩ := paid
  by_contra bad
  have sub : prof i ∩ U ⊆ prof i \ T := by
    intro c hc
    obtain ⟨app,win⟩ := mem_inter.mp hc
    exact mem_sdiff.mpr ⟨app,fun ht => bad (card_pos.mpr ⟨c,mem_inter.mpr ⟨win,ht⟩⟩)⟩
  exact (show ¬ 2 ≤ 1 by decide) (l.trans ((card_le_card sub).trans (support i hi)))

set_option maxHeartbeats 1800000 in
private theorem local_cost {h a b : ℕ} (j : Fin h) (ha : 4*h ≤ a) (hb : 5*h ≤ b)
    (U V : Finset (Fin (9*h))) (uv : U ⊆ V)
    (ua : is_ejr_committee (copies h prof) a U)
    (vb : is_ejr_committee (copies h prof) b V) :
    2 * (part j U ∩ old).card + 4 ≤ (part j U).card + (part j V).card := by
  have x := one_hit X left (part j U) (by decide) (project prof j ua 1 le_rfl X
    (by rw [show X.card = 5 by decide]; omega) (by decide))
  have y := one_hit Y right (part j U) (by decide) (project prof j ua 1 le_rfl Y
    (by rw [show Y.card = 5 by decide]; omega) (by decide))
  have p := two_hit P left (part j V) (by decide) (project prof j vb 2 (by decide) P
    (by rw [show P.card = 8 by decide]; omega) (by decide))
  have q := two_hit Q right (part j V) (by decide) (project prof j vb 2 (by decide) Q
    (by rw [show Q.card = 8 by decide]; omega) (by decide))
  have inc (S : Finset (Fin 9)) : (part j U ∩ S).card ≤ (part j V ∩ S).card :=
    card_le_card (inter_subset_inter_right (part_mono j uv))
  have := split_count (part j U)
  have z := split_count (part j V)
  have i₁ := inc old
  have i₂ := inc hub
  omega

private theorem part_old {h : ℕ} (j : Fin h) (U : Finset (Fin (9*h))) :
    part j (U ∩ pref (liftOrder h main) (3*h)) = part j U ∩ old := by
  ext c
  have crit : c ∈ old ↔ c.val < 3 := by fin_cases c <;> decide
  have rank : (main c).val = c.val := rfl
  have lt : j.val + h * c.val < 3*h ↔ c.val < 3 := by
    constructor
    · contrapose!
      intro le
      have := Nat.mul_le_mul_left h le
      omega
    · intro e
      have := Nat.mul_le_mul_left h e
      rw [Nat.mul_succ] at this
      omega
  rw [mem_part,mem_inter,mem_inter,mem_part,crit]
  simp only [pref,mem_filter,mem_univ,true_and,lift_rank,rank,lt]

private theorem obstruction {h a b : ℕ} (ha : 4*h ≤ a) (hb : 5*h ≤ b)
    (U V : Finset (Fin (9*h))) (uv : U ⊆ V)
    (ua : is_ejr_committee (copies h prof) a U)
    (vb : is_ejr_committee (copies h prof) b V) :
    2 * (U ∩ pref (liftOrder h main) (3*h)).card + 4*h ≤ a+b := by
  have sumle := sum_le_sum (s := univ) fun j _ => local_cost j ha hb U V uv ua vb
  simp_rw [← part_old] at sumle
  rw [sum_add_distrib,← mul_sum,total,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    sum_add_distrib,total,total,ua.1,vb.1] at sumle
  omega

end EJRGap

namespace EJRGap
open Finset EJRReplica

private theorem same {h k : ℕ} (hk : k ≤ 3*h) :
    pref (liftOrder h main) k = pref (liftOrder h early) k := by
  ext c
  obtain ⟨j,x,rfl⟩ : ∃ j : Fin h, ∃ x : Fin 9, slot 9 j x = c :=
    ⟨block c,slot_of_block _ _ rfl⟩
  simp only [pref,mem_filter,mem_univ,true_and,lift_rank]
  by_cases a : x.val < 3
  · have e : main x = early x := by revert a; fin_cases x <;> decide
    rw [e]
  have g : 3 ≤ (main x).val ∧ 3 ≤ (early x).val := by
    revert a
    fin_cases x <;> decide
  have := Nat.mul_le_mul_left h g.1
  have e := Nat.mul_le_mul_left h g.2
  omega

private theorem misses {h : ℕ} (σ : Equiv.Perm (Fin (9*h)))
    (fix : pref σ (3*h) = pref (liftOrder h main) (3*h)) :
    ∃ D : Finset ℕ, D.card = h ∧ ∀ k ∈ D, 4*h ≤ k ∧ k < 6*h ∧
      ¬ is_ejr_committee (copies h prof) k (pref σ k) := by
  classical
  let ok k := is_ejr_committee (copies h prof) k (pref σ k)
  let f (i : Fin h) := if ok (4*h+i.val) then 6*h-1-i.val else 4*h+i.val
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    unfold f at e
    split_ifs at e <;> omega
  refine ⟨univ.image f,by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_⟩
  intro k hk
  obtain ⟨i,_,rfl⟩ := mem_image.mp hk
  unfold f
  split
  · rename_i good
    refine ⟨by omega,by omega,?_⟩
    intro late
    have cost := obstruction (show 4*h ≤ 4*h+i.val by omega)
      (show 5*h ≤ 6*h-1-i.val by omega) _ _ (pref_mono σ (by omega)) good late
    rw [← fix,inter_eq_right.mpr (pref_mono σ (by omega)),pref_card σ (by omega)] at cost
    omega
  · rename_i bad
    exact ⟨by omega,by omega,bad⟩
end EJRGap

open EJRGap EJRReplica
set_option maxHeartbeats 1000000 in

theorem ejr_individual_completion_gap (h : ℕ) (hh : 0 < h) :
    ∃ (A : Fin (20*h) → Finset (Fin (9*h))) (σ τ ρ : Equiv.Perm (Fin (9*h))),
      (∀ k ≤ 3*h, (Finset.univ.filter fun c => (σ c).val < k) =
        (Finset.univ.filter fun c => (τ c).val < k)) ∧
      (∀ k ≤ 9*h, k < 4*h ∨ 5*h ≤ k →
        is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) ∧
        is_droop_ejr_plus A k (Finset.univ.filter fun c => (σ c).val < k)) ∧
      (∀ k < 5*h, is_ejr_committee A k (Finset.univ.filter fun c => (τ c).val < k) ∧
        is_droop_ejr_plus A k (Finset.univ.filter fun c => (τ c).val < k)) ∧
      (∀ k ≤ 9*h, is_ejr_committee A k (Finset.univ.filter fun c => (ρ c).val < k) ∧
        is_droop_ejr_plus A k (Finset.univ.filter fun c => (ρ c).val < k)) ∧
      (∀ (a b : ℕ), 4*h ≤ a → 5*h ≤ b → ∀ U V, U ⊆ V →
        is_ejr_committee A a U → is_ejr_committee A b V →
        2 * (U ∩ (Finset.univ.filter fun c => (σ c).val < 3*h)).card + 4*h ≤ a+b) ∧
      (∀ π : Equiv.Perm (Fin (9*h)), (Finset.univ.filter fun c => (π c).val < 3*h) =
        (Finset.univ.filter fun c => (σ c).val < 3*h) →
        ∃ D : Finset ℕ, D.card = h ∧ ∀ k ∈ D, 4*h ≤ k ∧ k < 6*h ∧
          ¬ is_ejr_committee A k (Finset.univ.filter fun c => (π c).val < k)) := by
  refine ⟨copies h prof,liftOrder h main,liftOrder h early,liftOrder h full,
    fun _ k => same k,?_,?_,?_,fun _ _ ha hb => obstruction ha hb,fun π fix => misses π fix⟩
  · intro k km valid
    have q : k/h < 10 := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
    have ne : k/h ≠ 4 := by
      rcases valid with low|high
      · exact ne_of_lt ((Nat.div_lt_iff_lt_mul hh).mpr low)
      exact ne_of_gt ((Nat.le_div_iff_mul_le hh).mpr high)
    exact lift_guard prof main (by decide) hh km (table_main ⟨_,q⟩ ne)
  · intro k km
    have q : k/h < 5 := (Nat.div_lt_iff_lt_mul hh).mpr km
    exact lift_guard prof early (by decide) hh (show k ≤ 9*h by omega) (table_early ⟨_,q⟩)
  · intro k km
    have q : k/h < 10 := (Nat.div_lt_iff_lt_mul hh).mpr (by omega)
    exact lift_guard prof full (by decide) hh km (table_full ⟨_,q⟩)
