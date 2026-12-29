import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrTwoSizesCrossingBound

/-!
# ejr_linear_pooled_delay

Topic: social_choice   Node: 28f8e4365f60

Provenance: original. Related work: OP-22, IN-3090. Experiment 89959. Scales the directed-pair election of ejr_no_early_core_with_pooled_reserve (experiment 83645), using a new weighted sum of star inequalities. Compare ejr_completion_from_pooled_reserve, ejr_high_reserve_completion and arXiv:2302.01989 Propositions 7–8. The two conditions are weaker than the respective full certificates. The linear bounds concern the method of extending a partial committee, with no impossibility claim about EJR itself.

For each integer h>0 there is an approval profile on 132 voters admitting nested EJR committees of sizes 7 and 132h, with no late demand above 22h. For all candidate sets U and W with U contained in W and |U|≤7, suppose every 1-cohesive group at size 7 has a voter with at least one hit in U. Give voters nonnegative rational credits totaling at most 132h−|W|. Say that a level r is paid if for each late r-cohesive group with all hit counts v in W below r the sum of credits divided by the individual deficits r−v is at least one. Suppose level 22h is paid. If 21h is paid too then |W|≥2h. If every voter with 7(v+1)≤132h keeps credit at least h−7v/132 in rational arithmetic then |W|≥11h.
-/

noncomputable section
open Finset
namespace EJRScale
private abbrev Pt := Fin 12
private abbrev V := Fin 132
private abbrev C (h : ℕ) := (Pt × Fin (22*h)) ⊕ Finset Pt
private abbrev M (h : ℕ) := Fintype.card (C h)
private abbrev Seat (h : ℕ) := Fin (M h)
variable {h : ℕ}
private def seat {h : ℕ} : C h ≃ Seat h := Fintype.equivFin (C h)
private def edge : V ≃ ↥((univ : Finset Pt).offDiag) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,offDiag_card,card_univ,Fintype.card_fin])).symm
private def ends (v : V) : Finset Pt := {(edge v).val.1, (edge v).val.2}
private def star (i : Pt) := univ.filter fun v => i ∈ ends v
private def inside (S : Finset Pt) := univ.filter fun v => ends v ⊆ S
private def supp (c : Seat h) : Finset V :=
  Sum.elim (fun z : Pt × Fin (22*h) => star z.1) (fun S : Finset Pt => if S.card = 5 then inside S else ∅) (seat.symm c)
private def A (h : ℕ) (v : V) : Finset (Seat h) := univ.filter fun c => v ∈ supp c
private def hits (W : Finset (Seat h)) (v : V) := (A h v ∩ W).card

private lemma ends_size (v : V) : (ends v).card = 2 := by
  have ne := (mem_offDiag.mp (edge v).property).2.2
  simp [ends, ne]

private lemma inside_size (S : Finset Pt) : (inside S).card = S.card*S.card - S.card := by
  rw [← offDiag_card]
  apply card_bij (fun v _ => (edge v).val)
  · intro v hv
    have inc := (mem_filter.mp hv).2
    exact mem_offDiag.mpr ⟨inc (by simp [ends]), inc (by simp [ends]),
      (mem_offDiag.mp (edge v).property).2.2⟩
  · exact fun a _ b _ eq => edge.injective (Subtype.ext eq)
  · intro z hz
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hz
    let w : ↥((univ : Finset Pt).offDiag) :=
      ⟨z,mem_offDiag.mpr ⟨mem_univ _,mem_univ _,hne⟩⟩
    refine ⟨edge.symm w,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · rw [ends,Equiv.apply_symm_apply]
      exact insert_subset ha (singleton_subset_iff.mpr hb)
    · rw [Equiv.apply_symm_apply]

private lemma star_size (i : Pt) : (star i).card = 22 := by
  have eq : star i = univ \ inside (univ.erase i) := by
    ext v
    rw [star,mem_filter,mem_sdiff,inside,mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · intro hi h
      exact (mem_erase.mp (h hi)).1 rfl
    · intro h
      by_contra no
      apply h
      intro j hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      rintro rfl
      exact no hj
  rw [eq,card_sdiff_of_subset (subset_univ _),inside_size,card_erase_of_mem (mem_univ _),
    card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]

private lemma memA (v : V) (c : Seat h) : c ∈ A h v ↔ v ∈ supp c := by simp [A]

private lemma base (v : V) (i : Pt) (j : Fin (22*h)) :
    seat (.inl (i,j)) ∈ A h v ↔ i ∈ ends v := by simp [memA,supp,star]

private lemma extra (v : V) (S : Finset Pt) (hs : S.card = 5) :
    seat (.inr S) ∈ A h v ↔ ends v ⊆ S := by simp [memA,supp,hs,inside]

private lemma tall (i : Pt) (G : Finset V) (subG : G ⊆ star i) :
    (22*h) ≤ (univ.filter fun c => ∀ v ∈ G, c ∈ A h v).card := by
  let f := fun j : Fin (22*h) => seat (h:=h) (.inl (i,j))
  have inj : Function.Injective f := by
    intro j k eq
    exact congrArg Prod.snd (Sum.inl.inj ((seat (h:=h)).injective eq))
  have sub : univ.image f ⊆ (univ.filter fun c => ∀ v ∈ G, c ∈ A h v) := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := mem_image.mp hc
    exact mem_filter.mpr ⟨mem_univ _, fun v hv => (base v i j).mpr (mem_filter.mp (subG hv)).2⟩
  simpa only [card_image_of_injective _ inj, card_univ, Fintype.card_fin] using card_le_card sub
end EJRScale

namespace EJRScale
open Finset
variable {h : ℕ}

private lemma loss_extra (S : Finset Pt) : (supp (h:=h) (seat (.inr S))).card ≤ 20 := by
  simp only [supp, Equiv.symm_apply_apply, Sum.elim_inr]
  by_cases hs : S.card = 5
  · rw [if_pos hs, inside_size, hs]
  · rw [if_neg hs, card_empty]
    exact Nat.zero_le _

private lemma loss_degree (c : Seat h) : (supp c).card ≤ 22 := by
  obtain ⟨x,rfl⟩ := (seat (h:=h)).surjective c
  rcases x with ⟨i,j⟩ | S
  · simp only [supp, Equiv.symm_apply_apply, Sum.elim_inl, star_size, le_refl]
  · exact (loss_extra (h:=h) S).trans (by decide)

private lemma loss_count (W : Finset (Seat h)) :
    (∑ v, hits W v) = ∑ c ∈ W, (supp c).card := by
  have row (v : V) : hits W v = ∑ c ∈ W, if v ∈ supp c then 1 else (0 : ℕ) := by
    have eq : A h v ∩ W = W.filter (fun c => v ∈ supp c) := by
      ext c
      rw [mem_inter, mem_filter, memA, and_comm]
    rw [hits,eq,card_filter]
  have column (c : Seat h) :
      (∑ v : V, if v ∈ supp c then 1 else (0 : ℕ)) = (supp c).card := by
    rw [← card_filter, filter_mem_eq_inter, univ_inter]
  simp_rw [row]
  rw [sum_comm]
  exact sum_congr rfl fun c _ => column c

private lemma loss (W : Finset (Seat h)) (hw : W.card ≤ 7)
    (jr : ∀ G, is_ejr_cohesive_group (A h) 7 1 G → ∃ i ∈ G, 1 ≤ hits W i) :
    ∃ S : Finset Pt, seat (.inr S) ∈ W := by
  let point : Seat h → Pt := fun c =>
    Sum.elim (fun z : Pt × Fin (22*h) => z.1) (fun _ : Finset Pt => 0) (seat.symm c)
  have room : 5 ≤ ((univ : Finset Pt) \ W.image point).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have bound : (W.image point).card ≤ 7 := card_image_le.trans hw
    omega
  obtain ⟨S,avoid,sz⟩ := exists_subset_card_eq room
  have co : is_ejr_cohesive_group (A h) 7 1 (inside S) := by
    constructor
    · rw [inside_size,sz]
      decide
    · apply card_pos.mpr
      refine ⟨seat (.inr S),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro v hv
      exact (extra (h:=h) v S sz).mpr (mem_filter.mp hv).2
  obtain ⟨v,hv,hit⟩ := jr (inside S) co
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (A h v ∩ W).card from hit)
  obtain ⟨ca,cw⟩ := mem_inter.mp hc
  obtain ⟨x,rfl⟩ := (seat (h:=h)).surjective c
  rcases x with ⟨i,j⟩ | T
  · have ins : i ∈ S := (mem_filter.mp hv).2 ((base v i j).mp ca)
    have also : i ∈ W.image point := mem_image.mpr
      ⟨seat (.inl (i,j)),cw,by simp only [point, Equiv.symm_apply_apply, Sum.elim_inl]⟩
    exact False.elim ((mem_sdiff.mp (avoid ins)).2 also)
  · exact ⟨T,cw⟩

private lemma smallG {k r : ℕ} {G : Finset V} (hr : 1 ≤ r) (co : is_ejr_cohesive_group (A h) k r G) :
    G.card ≤ 22 := by
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ.filter fun c => ∀ v ∈ G, c ∈ A h v).card from hr.trans co.2)
  exact (card_le_card (show G ⊆ supp c from
    fun v hv => (memA v c).mp ((mem_filter.mp hc).2 v hv))).trans (loss_degree c)

private lemma eachTwice (f : V → ℚ) :
    (∑ i, ∑ v ∈ star i, f v) = 2 * ∑ v, f v := by
  simp only [star, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl ?_
  intro v _
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, ends_size,
    nsmul_eq_mul, Nat.cast_ofNat]


private def mass (x : V → ℚ) (T : Finset V) := ∑ v ∈ T, x v
private def gap (x : V → ℚ) (i : Pt) := mass x (star i) - 1
private def total (x : V → ℚ) := ∑ i, gap x i

private lemma twice (x : V → ℚ) :
    total x = 2 * (∑ v, x v) - 12 := by
  simp only [total,gap,mass,sum_sub_distrib,eachTwice,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,mul_one]

private lemma supportCost (x : V → ℚ) (W : Finset (Seat h)) :
    (∑ c ∈ W, mass x (supp c)) = ∑ v, (hits W v : ℚ) * x v := by
  have row (v : V) : A h v ∩ W = W.filter (fun c => v ∈ supp c) := by
    ext c
    rw [mem_inter, mem_filter, memA, and_comm]
  have col (c : Seat h) :
      mass x (supp c) = ∑ v, if v ∈ supp c then x v else 0 := by
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, mass]
  simp_rw [col]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,hits,row]

private lemma inside_card (S : Finset Pt) (hs : S.card = 5) (i : Pt) (hi : i ∈ S) :
    (star i ∩ inside S).card = 8 := by
  have sub : inside (S.erase i) ⊆ inside S :=
    fun v hv => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2.trans (erase_subset _ _)⟩
  have eq : star i ∩ inside S = inside S \ inside (S.erase i) := by
    ext v
    simp only [star,inside,mem_inter,mem_filter,mem_univ,true_and,mem_sdiff]
    constructor
    · rintro ⟨m,n⟩
      exact ⟨n, fun c => (mem_erase.mp (c m)).1 rfl⟩
    · rintro ⟨m,n⟩
      refine ⟨?_,m⟩
      by_contra no
      exact n (fun j hj => mem_erase.mpr ⟨fun e => no (e ▸ hj),m hj⟩)
  rw [eq,card_sdiff_of_subset sub,inside_size,inside_size,card_erase_of_mem hi,hs]

private lemma inside_twice (x : V → ℚ) (S : Finset Pt) :
    (∑ i ∈ S, mass x (star i ∩ inside S)) = 2 * mass x (inside S) := by
  have eq (i : Pt) : mass x (star i ∩ inside S) =
      ∑ v ∈ inside S, if i ∈ ends v then x v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp [star,and_comm]
  simp_rw [eq]
  rw [sum_comm,mass,mul_sum]
  refine sum_congr rfl fun v hv => ?_
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp hv).2,
    sum_const,ends_size,nsmul_eq_mul,Nat.cast_ofNat]

private lemma gapSub (x : V → ℚ) (nn : ∀ i, 0 ≤ gap x i) (S : Finset Pt) :
    (∑ i ∈ S, gap x i) ≤ total x :=
  sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun i _ _ => nn i)


private lemma from_deletions (x : V → ℚ) (nn : ∀ i, 0 ≤ gap x i)
    (each : ∀ i, ∀ v ∈ star i, x v < gap x i + 1/20)
    (S : Finset Pt) (hs : S.card = 5) :
    mass x (inside S) < 1 + 4*total x := by
  have upper : ∀ i ∈ S, mass x (star i ∩ inside S) < 8*(gap x i + 1/20) := by
    intro i hi
    have ne := card_pos.mp (show 0 < (star i ∩ inside S).card by rw [inside_card S hs i hi]; decide)
    have k := sum_lt_sum_of_nonempty ne (fun v hv => each i v (mem_inter.mp hv).1)
    simpa only [sum_const,inside_card S hs i hi,nsmul_eq_mul,Nat.cast_ofNat,mass] using k
  have ne := card_pos.mp (show 0 < S.card by rw [hs]; decide)
  have k := sum_lt_sum_of_nonempty ne upper
  rw [inside_twice,← mul_sum,sum_add_distrib,sum_const,hs,nsmul_eq_mul,Nat.cast_ofNat] at k
  linarith only [k,gapSub x nn S]

private lemma cross (S : Finset Pt) (f : V → ℚ) (pos : ∀ v, 0 ≤ f v) :
    (∑ i ∈ S, mass f (star i \ inside S)) ≤ ∑ v, f v := by
  have eq (i : Pt) : mass f (star i \ inside S) =
      ∑ v, if i ∈ ends v ∧ ¬ ends v ⊆ S then f v else 0 := by
    rw [← sum_filter]
    congr 1
    ext v
    simp [star,inside]
  simp_rw [eq]
  rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  by_cases sub : ends v ⊆ S
  · simpa [sub] using pos v
  simp only [sub,not_false_eq_true,and_true]
  have b : (S ∩ ends v).card < 2 := by
    rw [← ends_size v]
    exact card_lt_card ⟨inter_subset_right,fun e => sub (e.trans inter_subset_left)⟩
  rw [← sum_filter,filter_mem_eq_inter,sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left (pos v) (by exact_mod_cast (show (S ∩ ends v).card ≤ 1 by omega))

private lemma from_minima (x : V → ℚ) (nn : ∀ i, 0 ≤ gap x i)
    (f : V → ℚ) (fp : ∀ v, 0 ≤ f v)
    (small : (∑ v, f v) ≤ 1/6) (low : ∀ v, 1/22 ≤ x v + f v)
    (S : Finset Pt) (hs : S.card = 5) : mass x (inside S) < 1 + total x := by
  have per : ∀ i ∈ S, mass x (star i ∩ inside S) ≤
      gap x i + (1 - 14/22) + mass f (star i \ inside S) := by
    intro i hi
    have sz : (star i \ inside S).card = 14 := by
      rw [card_sdiff,star_size,inter_comm,inside_card S hs i hi]
    have q := sum_le_sum (s:=star i \ inside S) (fun v _ => low v)
    rw [sum_const,sz,nsmul_eq_mul,Nat.cast_ofNat,sum_add_distrib] at q
    unfold gap mass
    have c := sum_inter_add_sum_sdiff (star i) (inside S) x
    linarith only [q,c]
  have k := sum_le_sum per
  rw [inside_twice,sum_add_distrib,sum_add_distrib,sum_const,hs,nsmul_eq_mul,Nat.cast_ofNat] at k
  have pos : 0 ≤ total x := sum_nonneg fun i _ => nn i
  linarith only [k,gapSub x nn S,(cross S f fp).trans small,pos]


private lemma obstruction (W : Finset (Seat h)) (extraIn : ∃ S : Finset Pt, seat (.inr S) ∈ W)
    (x : V → ℚ) (nn : ∀ i, 0 ≤ gap x i)
    (cost : (∑ v, (22*(h : ℚ) - hits W v) * x v) + W.card ≤ 132*(h : ℚ))
    (K : ℚ) (hk : 1 ≤ K) (size : W.card*K ≤ 11*(h : ℚ))
    (under : ∀ S : Finset Pt, S.card = 5 → mass x (inside S) < 1 + K*total x) : False := by
  have pos : 0 ≤ total x := sum_nonneg fun i _ => nn i
  have pk : total x ≤ K*total x := le_mul_of_one_le_left pos hk
  have weak (i : Pt) : gap x i ≤ total x :=
    (single_le_sum (s:=univ) (f:=gap x) (fun j _ => nn j) (mem_univ i))
  have strict (S : Finset Pt) : mass x (supp (h:=h) (seat (.inr S))) < 1 + K*total x := by
    simp only [supp,Equiv.symm_apply_apply,Sum.elim_inr]
    by_cases hs : S.card = 5
    · rw [if_pos hs]
      exact under S hs
    · rw [if_neg hs,mass,sum_empty]
      linarith only [pos,pk]
  have each (c : Seat h) : mass x (supp c) ≤ 1 + K*total x := by
    obtain ⟨z,rfl⟩ := (seat (h:=h)).surjective c
    rcases z with ⟨i,j⟩ | S
    · simp only [supp,Equiv.symm_apply_apply,Sum.elim_inl]
      have t := (weak i).trans pk
      unfold gap at t
      linarith only [t]
    · exact (strict S).le
  obtain ⟨S,hs⟩ := extraIn
  have diff := sum_lt_sum (s:=W) (fun c _ => each c) ⟨seat (.inr S),hs,strict S⟩
  rw [supportCost,sum_const,nsmul_eq_mul] at diff
  simp only [sub_mul,sum_sub_distrib,← mul_sum] at cost
  have z := congrArg (fun w : ℚ => 11*h*w) (twice x)
  linarith only [z,cost,diff,mul_le_mul_of_nonneg_right size pos]

private lemma deletion_ratio (H u q : ℚ) (ph : 0 < H) (small : u < 2*H) (nn : 0 ≤ q) :
    (19 / 20) * (q / (21*H-u)) ≤ q / (22*H-u) ∧
      (0 < q → (19 / 20) * (q / (21*H-u)) < q / (22*H-u)) := by
  have h₁ : 0 < 21*H-u := by linarith
  have h₂ : 0 < 22*H-u := by linarith
  have h₃ : 19 / 20 * (22*H-u) < 21*H-u := by linarith
  rw [← mul_div_assoc]
  constructor
  · rw [div_le_div_iff₀ h₁ h₂]
    linarith only [mul_le_mul_of_nonneg_right h₃.le nn]
  intro pq
  rw [div_lt_div_iff₀ h₁ h₂]
  linarith only [mul_lt_mul_of_pos_right h₃ pq]

private lemma price_minimum (H u q : ℚ) (ph : 0 < H) (small : u ≤ 11*H)
    (pu : 0 ≤ u) (minq : H - 7*u/132 ≤ q) :
    1/22 ≤ q/(22*H-u) + u/(132*(11*H)) := by
  have h₁ : 0 < 22*H-u := by linarith
  have h₂ : 0 < 132*(11*H) := by positivity
  have aux : u/(132*(22*H-u)) ≤ u/(132*(11*H)) :=
    div_le_div_of_nonneg_left pu h₂ (by linarith)
  apply le_trans _ (add_le_add_right aux _)
  rw [← div_div, ← add_div, le_div_iff₀ h₁]
  linarith only [minq]


private def claims (W : Finset (Seat h)) (q : V → ℚ) (r : ℕ) :=
    ∀ G, is_ejr_cohesive_group (A h) (132*h) r G →
      (∀ v ∈ G, hits W v < r) →
      1 ≤ ∑ v ∈ G, q v / ((r - hits W v : ℕ) : ℚ)

private lemma coStar (i : Pt) (G : Finset V) (H : G ⊆ star i) (d : ℕ) (eq : G.card = d) :
    is_ejr_cohesive_group (A h) (132*h) (d*h) G := by
  constructor
  · rw [eq]; exact le_of_eq (by ring)
  exact (Nat.mul_le_mul_right h (eq ▸ ((card_le_card H).trans_eq (star_size i)) : d ≤ 22)).trans
    (tall i G H)

private lemma price (W : Finset (Seat h)) (q : V → ℚ) {d : ℕ} (ok : claims W q (d*h))
    (bound : W.card < d*h) (i : Pt) (G : Finset V) (sub : G ⊆ star i) (size : G.card = d) :
    1 ≤ ∑ v ∈ G, q v / (d*(h : ℚ) - hits W v) := by
  have ub (v : V) : hits W v < d*h :=
    (card_le_card (inter_subset_right (s₁:=A h v) (s₂:=W))).trans_lt bound
  have k := ok G (coStar i G sub d size) (fun v _ => ub v)
  simpa only [Nat.cast_sub (ub _).le, Nat.cast_mul] using k

private lemma bound (W : Finset (Seat h)) (extraIn : ∃ S : Finset Pt, seat (.inr S) ∈ W)
    (q : V → ℚ) (nn : ∀ v, 0 ≤ q v) (budget : (∑ v, q v) + W.card ≤ 132*(h : ℚ))
    (top : claims W q (22*h)) :
    (claims W q (21*h) → 2*h ≤ W.card) ∧
    ((∀ v, (h : ℚ) - 7*(hits W v : ℚ)/132 ≤ q v) → 11*h ≤ W.card) := by
  by_cases big : 11*h ≤ W.card
  · exact ⟨fun _ => by omega,fun _ => big⟩
  have ph : (0 : ℚ) < h := by exact_mod_cast (show 0 < h by omega)
  have wq : (W.card : ℚ) < 11*h := by exact_mod_cast lt_of_not_ge big
  have ub (v : V) : (hits W v : ℚ) ≤ W.card := by
    exact_mod_cast (show hits W v ≤ W.card from card_le_card inter_subset_right)
  let x := fun v : V => q v / (22*(h : ℚ) - hits W v)
  have pos (i : Pt) : 0 ≤ gap x i := by
    apply sub_nonneg.mpr
    simpa only [Nat.cast_ofNat,mass,x] using
      price W q top (by omega) i (star i) Subset.rfl (star_size i)
  have cost : (∑ v, (22*(h : ℚ) - hits W v)*x v) + W.card ≤ 132*(h : ℚ) := by
    have eq (v : V) : (22*(h : ℚ) - hits W v)*x v = q v := by
      have ne : 22*(h : ℚ) - hits W v ≠ 0 := by linarith only [wq,ph,ub v]
      exact mul_div_cancel₀ _ ne
    simp_rw [eq]
    exact budget
  constructor
  · intro second
    by_contra! small
    have b : (W.card : ℚ) < 2*h := by exact_mod_cast small
    apply obstruction W extraIn x pos cost 4 (by norm_num) (by linarith only [b,ph])
    apply from_deletions x pos
    intro i v hv
    let T := (star i).erase v
    have sz : T.card = 21 := by unfold T; rw [card_erase_of_mem hv,star_size]
    let y := fun w : V => q w / (21*(h : ℚ) - hits W w)
    have hit : 1 ≤ ∑ w ∈ T, y w := by
      simpa only [Nat.cast_ofNat] using price W q second (by omega) i T (erase_subset ..) sz
    obtain ⟨u,hu,pu⟩ : ∃ u ∈ T, 0 < q u := by
      by_contra! none
      have zero : ∑ w ∈ T, y w = 0 := by
        refine sum_eq_zero fun w hw => ?_
        unfold y
        rw [le_antisymm (none w hw) (nn w),zero_div]
      linarith only [hit,zero]
    have ratio (w : V) : 19/20*y w ≤ x w ∧ (0 < q w → 19/20*y w < x w) :=
      deletion_ratio _ _ _ ph ((ub w).trans_lt b) (nn w)
    have k := sum_lt_sum (s:=T) (fun w _ => (ratio w).1) ⟨u,hu,(ratio u).2 pu⟩
    rw [← mul_sum] at k
    have totalStar : (∑ w ∈ T, x w) + x v = mass x (star i) := sum_erase_add _ _ hv
    unfold gap
    linarith only [totalStar,k,hit]
  · intro minq
    exfalso
    apply obstruction W extraIn x pos cost 1 (by norm_num) (by linarith only [wq])
    simp only [one_mul]
    let f : V → ℚ := fun v => hits W v / (132*(11*(h : ℚ)))
    apply from_minima x pos f (fun v => by unfold f; positivity)
    · have c : (∑ v, hits W v) ≤ 22*W.card := by
        rw [loss_count]
        have k := sum_le_sum (s:=W) (fun c _ => loss_degree c)
        simpa only [sum_const,smul_eq_mul,Nat.mul_comm] using k
      have s : (∑ v, (hits W v : ℚ)) ≤ 22*W.card := by exact_mod_cast c
      unfold f
      rw [← sum_div,div_le_iff₀ (by positivity : (0 : ℚ) < 132*(11*h))]
      linarith only [s,wq]
    · intro v
      exact price_minimum _ _ _ ph ((ub v).trans wq.le) (Nat.cast_nonneg _) (minq v)


private lemma nested (h : ℕ) (ph : 0 < h) :
    ∃ U L, is_ejr_committee (A h) 7 U ∧ is_ejr_committee (A h) (132*h) L ∧ U ⊆ L := by
  have hm : 132*h ≤ M h := by
    unfold M C
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨U,L,size,sub,late,early⟩ :=
    ejr_two_sizes_crossing_bound (a:=7) (A h) (by decide) (by omega) hm
  refine ⟨U,L,⟨size,?_⟩,late,sub⟩
  intro r hr G co
  have hi := smallG hr co
  have k : r*132 ≤ G.card*7 := co.1
  exact early r hr G co (Or.inl (by omega))

end EJRScale
end

open Finset EJRScale

theorem ejr_linear_pooled_delay (h : ℕ) (ph : 0 < h) :
    ∃ (m : ℕ) (B : Fin 132 → Finset (Fin m)),
      (∃ U L, is_ejr_committee B 7 U ∧ is_ejr_committee B (132*h) L ∧ U ⊆ L) ∧
      (∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group B (132*h) r G → r ≤ 22*h) ∧
      ∀ U W : Finset (Fin m), U.card ≤ 7 → U ⊆ W →
        (∀ G, is_ejr_cohesive_group B 7 1 G → ∃ v ∈ G, 1 ≤ (B v ∩ U).card) →
        ∀ q : Fin 132 → ℚ, (∀ v, 0 ≤ q v) →
          (∑ v, q v) + W.card ≤ 132*(h : ℚ) →
          let pays := fun (r : ℕ) => ∀ G, is_ejr_cohesive_group B (132*h) r G →
            (∀ v ∈ G, (B v ∩ W).card < r) →
            1 ≤ ∑ v ∈ G, q v / ((r - (B v ∩ W).card : ℕ) : ℚ)
          pays (22*h) →
            (pays (21*h) → 2*h ≤ W.card) ∧
            ((∀ v, ((B v ∩ W).card + 1)*7 ≤ 132*h →
                (h : ℚ) - 7*((B v ∩ W).card : ℚ)/132 ≤ q v) → 11*h ≤ W.card) := by
  refine ⟨M h,A h,nested h ph,?_,?_⟩
  · intro r hr G co
    have e : r*132 ≤ 22*(132*h) :=
      co.1.trans (Nat.mul_le_mul_right _ (smallG hr co))
    omega
  intro U W small sub jr q nn budget pays top
  obtain ⟨S,hs⟩ := loss U small jr
  have k := EJRScale.bound W ⟨S,sub hs⟩ q nn budget top
  refine ⟨k.1,fun minq => ?_⟩
  by_cases big : 11*h ≤ W.card
  · exact big
  apply k.2
  intro v
  have inc : (A h v ∩ W).card ≤ W.card := card_le_card inter_subset_right
  exact minq v (by omega)
