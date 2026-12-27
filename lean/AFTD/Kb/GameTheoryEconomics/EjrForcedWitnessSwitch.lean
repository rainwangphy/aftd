import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_forced_witness_switch

Topic: social_choice   Node: 27637d633787

Provenance: original. Related work: OP-22, arXiv:2007.01795, open question 2. Compare arXiv:2302.01989 Proposition 8 on adjacent sizes and arXiv:2612.35194 pp. 2–3 for proportional rankings. AFTD experiments 83287, 83290, 83305, 83354 and 83356 led to the two-size instance in 83360 and the scalable construction in 83367.

For every positive natural h there are a natural number m and an approval profile A with 11 voters and m candidates such that some EJR committee at size 11h is contained in some EJR committee at size 297h. Moreover, for every EJR committee U at size 11h and every EJR committee W at size 297h, whether nested or not, there are two distinct voters i and j such that the group {i,j} is 2h-cohesive at size 11h and 54h-cohesive at size 297h. Twice the number of members of U approved by i is at most 3h and j approves at least 2h members of U. Voter j approves at most 53h members of W and i approves at least 54h members of W.
-/

namespace EJRSwitch
open Finset
private abbrev V := Fin 11
private abbrev E := Fin 14

private def edge : E → Finset V :=
  ![{0,8},{0,9},{0,10},{1,8},{1,9},{1,10},
    {2,3,4,8},{2,3,4,9},{2,3,4,10},{5,6,7,8},{5,6,7,9},{5,6,7,10},{2,3,4},{5,6,7}]

private def cap : E → ℕ := ![54,54,54,54,54,54,4,4,4,4,4,4,81,81]
private def early : E → ℕ := ![1,0,0,0,1,0,2,1,1,1,1,2,1,0]
private def late : E → ℕ := ![25,22,22,22,22,22,4,4,4,4,4,4,69,69]
private def gets (p : E → ℕ) (x : V) := ∑ e, if x ∈ edge e then p e else 0

private def guard (p : E → ℕ) (q : ℕ) : Prop :=
  ∀ e, p e < cap e → ∀ s : Fin 5, 0 < s.val →
    ((edge e).filter fun x => gets p x < q*s.val).card < s.val

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem guards : guard early 1 ∧ guard late 27 := by
  unfold guard
  decide +kernel

variable {m h : ℕ}

private def count (b : Fin m → E) (W : Finset (Fin m)) (e : E) :=
  (W.filter fun c => b c = e).card

private theorem construct (h : ℕ) :
    ∃ (m : ℕ) (b : Fin m → E) (U W : Finset (Fin m)), U ⊆ W ∧
      (∀ e, count b univ e = cap e*h) ∧ (∀ e, count b U e = early e*h) ∧
      (∀ e, count b W e = late e*h) := by
  let P := (e : E) × Fin (cap e*h)
  let f := Fintype.equivFin P
  let b := fun c => (f.symm c).1
  let S := fun p : E → ℕ => univ.filter fun c => (f.symm c).2.val < p (b c)*h
  have table : ∀ i, early i ≤ late i ∧ late i ≤ cap i := by decide
  have all : S cap = univ := by
    ext c
    simp only [S,mem_filter,mem_univ,true_and,iff_true]
    exact (f.symm c).2.isLt
  have size (p : E → ℕ) (hp : ∀ i, p i ≤ cap i) (e : E) : count b (S p) e = p e*h := by
    let g : Fin (cap e*h) ↪ Fin (Fintype.card P) :=
      ⟨fun i => f ⟨e,i⟩,fun i j h' => by
        have hh : (⟨e,i⟩ : P) = ⟨e,j⟩ := f.injective h'
        exact eq_of_heq (Sigma.mk.inj hh).2⟩
    have eq : ((S p).filter fun c => b c = e) =
        (univ.filter fun i : Fin (cap e*h) => i.val < p e*h).map g := by
      ext c
      simp only [S,b,mem_filter,mem_univ,true_and,mem_map]
      constructor
      · rintro ⟨hit,he⟩
        have rep : ∃ (a : E) (i : Fin (cap a*h)), f.symm c = ⟨a,i⟩ :=
          ⟨(f.symm c).1,(f.symm c).2,rfl⟩
        obtain ⟨a,i,r⟩ := rep
        rw [r] at he hit
        change a = e at he
        subst a
        exact ⟨i,hit,(congrArg f r.symm).trans (f.apply_symm_apply c)⟩
      · rintro ⟨i,hi,rfl⟩
        change (f.symm (f ⟨e,i⟩)).2.val < p (f.symm (f ⟨e,i⟩)).1*h ∧
          (f.symm (f ⟨e,i⟩)).1 = e
        rw [f.symm_apply_apply]
        exact ⟨hi,rfl⟩
    rw [count,eq,card_map,Fin.card_filter_val_lt,min_eq_right (Nat.mul_le_mul_right h (hp e))]
  refine ⟨_,b,S early,S late,?_,?_,size early (fun i => (table i).1.trans (table i).2),
    size late (fun i => (table i).2)⟩
  · intro c hc
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hc).2
      (Nat.mul_le_mul_right h (table (b c)).1)⟩
  · intro e
    simpa only [all] using size cap (fun _ => le_rfl) e

variable (b : Fin m → E)
private def ballot (x : V) := univ.filter fun c => x ∈ edge (b c)

private theorem utility (W : Finset (Fin m)) (x : V) :
    (ballot b x ∩ W).card = ∑ e, if x ∈ edge e then count b W e else 0 := by
  have eq : ballot b x ∩ W = W.filter fun c => b c ∈ (univ.filter fun e => x ∈ edge e) := by
    ext c
    simp [ballot,and_comm]
  rw [eq,← sum_card_fiberwise_eq_card_filter,sum_filter]
  rfl

private theorem total (W : Finset (Fin m)) : W.card = ∑ e, count b W e :=
  card_eq_sum_card_fiberwise (f := b) (t := univ) (fun _ _ => mem_univ _)

private theorem sufficient (_hh : 0 < h) (hb : ∀ e, count b univ e = cap e*h)
    (p : E → ℕ) (q : ℕ) (sz : ∑ e, p e = 11*q) (ok : guard p q)
    (W : Finset (Fin m)) (w : ∀ e, count b W e = p e*h) :
    is_ejr_committee (ballot b) (11*q*h) W := by
  constructor
  · rw [total b]
    simp_rw [w]
    rw [← sum_mul,sz]
  intro r hr G hg
  by_contra! fail
  have pos : 0 < G.card := by
    have h' := hg.1
    by_contra! no
    rw [show G.card = 0 by omega,zero_mul] at h'
    omega
  obtain ⟨v,hv⟩ := card_pos.mp pos
  obtain ⟨c,hc,miss⟩ : ∃ c ∈ (univ.filter fun c => ∀ x ∈ G, c ∈ ballot b x), c ∉ W := by
    apply not_subset.mp
    intro sub
    exact (fail v hv).not_ge (hg.2.trans (card_le_card (subset_inter
      (fun x hx => (mem_filter.mp hx).2 v hv) sub)))
  have less : p (b c) < cap (b c) := by
    have lt : count b W (b c) < count b univ (b c) := by
      apply card_lt_card
      refine ⟨fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,fun hs => ?_⟩
      exact miss (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ c,rfl⟩))).1
    rw [w,hb] at lt
    exact lt_of_not_ge fun ge => lt.not_ge (Nat.mul_le_mul_right h ge)
  have sub : G ⊆ edge (b c) := fun x hx => (mem_filter.mp ((mem_filter.mp hc).2 x hx)).2
  have ht : ∀ e, (edge e).card ≤ 4 := by decide
  have four := (card_le_card sub).trans (ht (b c))
  have rle : r ≤ q * G.card * h := by
    have up := hg.1
    rw [show G.card * (11*q*h) = q * G.card * h * 11 by ring] at up
    omega
  apply (ok (b c) less ⟨G.card,by omega⟩ pos).not_ge
  apply card_le_card
  intro x hx
  have u : (ballot b x ∩ W).card = gets p x * h := by
    rw [utility b,gets,sum_mul]
    exact sum_congr rfl fun e _ => by rw [w]; split <;> simp
  refine mem_filter.mpr ⟨sub hx,?_⟩
  have low := lt_of_lt_of_le (fail x hx) rle
  rw [u] at low
  exact lt_of_not_ge fun ge => low.not_ge (Nat.mul_le_mul_right h ge)

private def extra (S : Finset V) (e : E) := if 2 ≤ (S ∩ edge e).card then cap e else 0

private theorem upper (hb : ∀ e, count b univ e = cap e*h)
    (S : Finset V) (pairs : ∀ e, (S ∩ edge e).card ≤ 2) (W : Finset (Fin m)) :
    ∑ x ∈ S, (ballot b x ∩ W).card ≤ W.card + (∑ e, extra S e)*h := by
  simp_rw [utility b]
  rw [sum_comm,total b W,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro e _
  have eq : S.filter (fun x => x ∈ edge e) = S ∩ edge e := by ext; simp
  rw [← sum_filter,eq,sum_const,smul_eq_mul]
  have c : count b W e ≤ cap e*h := by
    rw [← hb e]
    exact card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩)
  unfold extra
  split
  · refine (Nat.mul_le_mul_right _ (pairs e)).trans ?_
    omega
  · rename_i hn
    have le1 : (S ∩ edge e).card ≤ 1 := by omega
    simpa using Nat.mul_le_mul_right (count b W e) le1

private theorem claim (hb : ∀ e, count b univ e = cap e*h)
    (G : Finset V) (e : E) (he : edge e = G)
    (r k : ℕ) (g : r * 11 ≤ G.card*k) (size : r ≤ cap e*h) :
    is_ejr_cohesive_group (ballot b) k r G := by
  refine ⟨g,size.trans ?_⟩
  rw [← hb e]
  apply card_le_card
  intro c hc
  have eq := (mem_filter.mp hc).2
  refine mem_filter.mpr ⟨mem_univ _,fun v hv => mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  rw [eq,he]
  exact hv

private def twins (i j : V) := ∀ e, i ∈ edge e ↔ j ∈ edge e
private theorem same (i j : V) (p : twins i j) : ballot b i = ballot b j := by
  ext c
  simp only [ballot,mem_filter,mem_univ,true_and]
  exact p (b c)

private theorem heavy (hh : 0 < h) (hb : ∀ e, count b univ e = cap e*h)
    (U W : Finset (Fin m)) (eu : is_ejr_committee (ballot b) (11*h) U)
    (ew : is_ejr_committee (ballot b) (297*h) W)
    (i : V) (e : E) (he : cap e = 81) (sz : (edge e).card = 3)
    (alike : ∀ j ∈ edge e, ∀ z, j ∈ edge z ↔ i ∈ edge z)
    (also : ∀ j ∈ ({8,9,10} : Finset V), ∃ z, edge z = insert j (edge e) ∧
      (edge z).card = 4 ∧ cap z = 4) :
    4*h ≤ (ballot b i ∩ U).card ∧ 81*h ≤ (ballot b i ∩ W).card := by
  constructor
  · by_contra! short
    have high (j : V) (hj : j ∈ ({8,9,10} : Finset V)) : 4*h ≤ (ballot b j ∩ U).card := by
      obtain ⟨z,eq,four,c⟩ := also j hj
      obtain ⟨x,hx,l⟩ := eu.2 (4*h) (by omega) _
        (claim b hb (edge z) z rfl _ _ (by rw [four]; omega) (by rw [c]))
      rw [eq] at hx
      rcases mem_insert.mp hx with rfl|hx
      · exact l
      rw [same b x i (alike x hx)] at l
      omega
    have bound := upper b hb {8,9,10} (by decide) U
    rw [show (∑ e, extra {8,9,10} e) = 0 by decide,eu.1,sum_insert (by decide),
      sum_insert (by decide),sum_singleton] at bound
    have a := high 8 (by decide)
    have c := high 9 (by decide)
    have d := high 10 (by decide)
    omega
  obtain ⟨x,hx,l⟩ := ew.2 (81*h) (by omega) _
    (claim b hb (edge e) e rfl _ _ (by rw [sz]; omega) (by rw [he]))
  rw [same b x i (alike x hx)] at l
  exact l

private theorem switch (hh : 0 < h) (hb : ∀ e, count b univ e = cap e*h)
    (U W : Finset (Fin m)) (eu : is_ejr_committee (ballot b) (11*h) U)
    (ew : is_ejr_committee (ballot b) (297*h) W) :
    ∃ i j : V, i ≠ j ∧ is_ejr_cohesive_group (ballot b) (11*h) (2*h) {i,j} ∧
      is_ejr_cohesive_group (ballot b) (297*h) (54*h) {i,j} ∧
      2 * (ballot b i ∩ U).card ≤ 3*h ∧ 2*h ≤ (ballot b j ∩ U).card ∧
      (ballot b j ∩ W).card ≤ 53*h ∧ 54*h ≤ (ballot b i ∩ W).card := by
  obtain ⟨p,q⟩ := heavy b hh hb U W eu ew 2 12 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨r,s⟩ := heavy b hh hb U W eu ew 5 13 (by decide) (by decide) (by decide) (by decide)
  have l := upper b hb {0,1,2,5} (by decide) U
  rw [show (∑ e, extra {0,1,2,5} e) = 0 by decide,eu.1,sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_singleton] at l
  have g := upper b hb {2,5,8,9,10} (by decide) W
  rw [show (∑ e, extra {2,5,8,9,10} e) = 24 by decide,ew.1,sum_insert (by decide),
    sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton] at g
  obtain ⟨i,hi,lo⟩ : ∃ i ∈ ({0,1} : Finset V), 2 * (ballot b i ∩ U).card ≤ 3*h := by
    by_cases t : 2 * (ballot b 0 ∩ U).card ≤ 3*h
    · exact ⟨0,by decide,t⟩
    exact ⟨1,by decide,by omega⟩
  obtain ⟨j,hj,up⟩ : ∃ j ∈ ({8,9,10} : Finset V), (ballot b j ∩ W).card ≤ 53*h := by
    by_cases t : (ballot b 8 ∩ W).card ≤ 53*h
    · exact ⟨8,by decide,t⟩
    by_cases t' : (ballot b 9 ∩ W).card ≤ 53*h
    · exact ⟨9,by decide,t'⟩
    exact ⟨10,by decide,by omega⟩
  have data : ∀ x ∈ ({0,1} : Finset V), ∀ y ∈ ({8,9,10} : Finset V),
      x ≠ y ∧ ∃ z, edge z = {x,y} ∧ cap z = 54 := by decide
  obtain ⟨ne,z,eq,c⟩ := data i hi j hj
  have pair : ({i,j} : Finset V).card = 2 := by simp [ne]
  have u := claim b hb _ z eq (2*h) (11*h) (by rw [pair]; omega) (by rw [c]; omega)
  have w := claim b hb _ z eq (54*h) (297*h) (by rw [pair]; omega) (by rw [c])
  refine ⟨i,j,ne,u,w,lo,?_,up,?_⟩
  · obtain ⟨x,hx,lx⟩ := eu.2 _ (by omega) _ u
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl <;> omega
  obtain ⟨x,hx,lx⟩ := ew.2 _ (by omega) _ w
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl <;> omega
end EJRSwitch

open EJRSwitch

theorem ejr_forced_witness_switch (h : ℕ) (hh : 0 < h) :
    ∃ (m : ℕ) (A : Fin 11 → Finset (Fin m)),
      (∃ U W, U ⊆ W ∧ is_ejr_committee A (11*h) U ∧ is_ejr_committee A (297*h) W) ∧
      ∀ U W, is_ejr_committee A (11*h) U → is_ejr_committee A (297*h) W →
        ∃ i j : Fin 11, i ≠ j ∧ is_ejr_cohesive_group A (11*h) (2*h) {i,j} ∧
          is_ejr_cohesive_group A (297*h) (54*h) {i,j} ∧
          2 * (A i ∩ U).card ≤ 3*h ∧ 2*h ≤ (A j ∩ U).card ∧
          (A j ∩ W).card ≤ 53*h ∧ 54*h ≤ (A i ∩ W).card := by
  obtain ⟨m,b,U,W,sub,hb,hu,hw⟩ := construct h
  refine ⟨m,ballot b,⟨U,W,sub,?_,?_⟩,switch b hh hb⟩
  · exact sufficient b hh hb early 1 (by decide) guards.1 U hu
  exact sufficient b hh hb late 27 (by decide) guards.2 W hw
