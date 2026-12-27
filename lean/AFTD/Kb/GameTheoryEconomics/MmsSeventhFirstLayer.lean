import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSeventhAuction
import AFTD.Kb.GameTheoryEconomics.MmsSeventhClassPriceBound
import AFTD.Kb.GameTheoryEconomics.MmsSingleDeletionOrientation
import AFTD.Kb.GameTheoryEconomics.MmsSeventhThreePickingBoards
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFourColorRegions
import AFTD.Kb.GameTheoryEconomics.MmsSeventhTwoFailedTrials
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.SocialChoiceVotingProfileExt

/-!
# mms_seventh_first_layer

Topic: fair_division   Node: 9ec2b2f87953

Provenance: helper lemma. OP-4106, IN-2882. Uses the picking games of mms_single_deletion_orientation, mms_seventh_three_picking_boards and mms_seventh_two_four_color_regions. See state/campaigns/subadditive_one_seventh_mms/layers.md.

Under the two-rank class hypotheses with losing pairs and nonempty finite goods, fix optimal deletion prices for both turns of the picking game, their normalized mean p for first moves, and q ≤ p satisfying the capped second-move equation. There are disjoint boards with total charge at most n. A second-player win costs zero, a remaining first-player win within one class costs min(2,1/p), and every other board costs 1/q.
-/

open scoped Classical
noncomputable section
namespace MmsVII
open Finset MmsPicking
variable {α : Type} [DecidableEq α]

def Tariff (F : Finset α → Prop) (D : Finset α) (d : ℝ) : Prop :=
  0 < d ∧ d < 1 ∧
  (∃ w : α → ℝ, (∀ x, 0 ≤ w x) ∧ (∑ x ∈ D, w x) ≤ 1 ∧
    ∀ S ⊆ D, ¬ F S → d ≤ ∑ x ∈ D \ S, w x) ∧
  ∀ w : α → ℝ, (∀ x, 0 ≤ w x) →
    ∃ S ⊆ D, ¬ F S ∧ (∑ x ∈ D \ S, w x) ≤ d * ∑ x ∈ D, w x

structure Profile (n : ℕ) (W : Finset α → Prop) (C : Finset (Finset α)) where
  rate : Bool → Finset α → ℝ
  q : ℝ
  p : ℝ
  tariff : ∀ t D, D ∈ C → Tariff (fun S => play S W t) D (rate t D)
  ord : ∀ D ∈ C, rate false D ≤ rate true D
  pos : 0 < q
  le : q ≤ p
  qsum : (∑ D ∈ C, min (rate false D) (2*q)) = n*q
  psum : (∑ D ∈ C, rate true D) = n*p

def LocalWin (W : Finset α → Prop) (C : Finset (Finset α)) (S : Finset α) :=
  ∃ D ∈ C, play (S ∩ D) W true

def charge (W : Finset α → Prop) (C : Finset (Finset α)) (q p : ℝ) (S : Finset α) :=
  if play S W false then (0 : ℝ) else if LocalWin W C S then min 2 (1/p) else 1/q

end MmsVII
end

set_option maxHeartbeats 700000

def MmsVII.Affords (z h : ℝ) : Prop :=
  ∃ (k : ℕ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ ((k:ℝ)+u)*z = 1 ∧
    h * ((1-u)/((k:ℝ)+1) + u/((k:ℝ)+2)) ≤ 1

open MmsVII

private theorem seventh_interpolate_aux {z h : ℝ} (hz : 0 < z)
    (test : ∀ J : ℝ, 0 ≤ J → J ≤ z →
      (∀ t : ℕ, ((t:ℝ)+1)*J ≤ 1 ∨ ((t:ℝ)+1)*J ≤ t*z) → h*J ≤ 1) :
    Affords z h := by
  let k := ⌊1/z⌋₊
  let u := 1/z - (k:ℝ)
  have u0 : 0 ≤ u := sub_nonneg.mpr (Nat.floor_le (by positivity))
  have u1 : u ≤ 1 := by
    have h : 1/z < (k:ℝ)+1 := Nat.lt_floor_add_one _
    unfold u
    linarith only [h]
  have exact_price : ((k:ℝ)+u)*z = 1 := by
    dsimp only [u]
    rw [add_comm, sub_add_cancel, div_mul_cancel₀ _ hz.ne']
  refine ⟨k,u,u0,u1,exact_price,?_⟩
  let J := (1-u)/((k:ℝ)+1) + u/((k:ℝ)+2)
  have J0 : 0 ≤ J := add_nonneg
    (div_nonneg (sub_nonneg.mpr u1) (by positivity)) (by positivity)
  have upper : J*((k:ℝ)+1) ≤ 1 := by
    have u2 : u/((k:ℝ)+2) ≤ u/((k:ℝ)+1) :=
      div_le_div_of_nonneg_left u0 (by positivity) (by linarith)
    have first : J ≤ 1/((k:ℝ)+1) := by
      unfold J
      refine le_trans (add_le_add le_rfl u2) ?_
      rw [← add_div, sub_add_cancel]
    exact (le_div_iff₀ (by positivity)).mp first
  have lower : ((k:ℝ)+2)*J ≤ ((k:ℝ)+1)*z := by
    have eq : ((k:ℝ)+2)*J*((k:ℝ)+u) + (1-u)^2/((k:ℝ)+1) = (k:ℝ)+1 := by
      unfold J
      field_simp
      ring
    have a : ((k:ℝ)+2)*J*((k:ℝ)+u) ≤ (k:ℝ)+1 := by
      linarith only [eq, show 0 ≤ (1-u)^2/((k:ℝ)+1) by positivity]
    have b := mul_le_mul_of_nonneg_right a hz.le
    rw [mul_assoc _ ((k:ℝ)+u),exact_price,mul_one] at b
    exact b
  have below : J ≤ z := by
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
    linarith only [lower,J0]
  refine test J J0 below ?_
  intro t
  rcases le_or_gt t k with ht|ht
  · left
    have a : (t:ℝ) ≤ k := by exact_mod_cast ht
    linarith only [upper,mul_le_mul_of_nonneg_right a J0]
  right
  have a : (k:ℝ)+1 ≤ t := by exact_mod_cast (show k+1 ≤ t from ht)
  linarith only [lower,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr below)]

theorem mms_seventh_interpolate_D {q p : ℝ} (hq : 0 < q) (hp : 0 < p) :
    Affords (if q ≤ 1/3 then q else min (3*q/2) (max (1/3) (2*p/3)))
      (max (1/q) (2*min 2 (1/p))) := by
  let z := if q ≤ 1/3 then q else min (3*q/2) (max (1/3) (2*p/3))
  have hz : 0 < z := by
    unfold z
    split <;> positivity
  have zq : z ≤ 3*q/2 := by
    unfold z
    split
    · linarith only [hq]
    exact min_le_left _ _
  have zp : z ≤ max (1/3) (2*p/3) := by
    unfold z
    split
    · exact le_max_of_le_left (by assumption)
    exact min_le_right _ _
  refine seventh_interpolate_aux (z := z) hz ?_
  intro J J0 below bd
  rw [max_mul_of_nonneg _ _ J0]
  refine max_le ?_ ?_
  · rw [div_mul_eq_mul_div,div_le_iff₀ hq,one_mul,one_mul]
    by_cases low : q ≤ 1/3
    · simpa only [z, if_pos low] using below
    have b := bd 2
    norm_num only at b
    rcases b with b|b <;> linarith only [b,low,zq]
  have b := bd 3
  norm_num only at b
  have cut : 4*J ≤ 1 ∨ 4*J ≤ 2*p := by
    rcases b with b|b
    · exact Or.inl b
    rcases le_max_iff.mp zp with c|c
    · left; linarith only [b,c]
    right; linarith only [b,c]
  rcases cut with c|c
  · have d := mul_le_mul_of_nonneg_right (min_le_left (2:ℝ) (1/p)) J0
    linarith only [c,d]
  have d : 1/p * J ≤ 1/2 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [c]
  linarith only [d,mul_le_mul_of_nonneg_right (min_le_right (2:ℝ) (1/p)) J0]

theorem mms_seventh_interpolate_H {q : ℝ} (hq : 1/3 < q) :
    Affords (3*q/2) (1/q) := by
  have q0 : 0 < q := by linarith only [hq]
  refine seventh_interpolate_aux (by positivity) ?_
  intro J _ _ bd
  have b := bd 2
  norm_num at b
  rw [div_mul_eq_mul_div,div_le_iff₀ q0]
  rcases b with b|b <;> linarith only [b,hq]

theorem mms_seventh_interpolate_pair {q : ℝ} (hq : 0 < q) :
    Affords (if q ≤ 1/3 then q/2 else 3*q/5) (2*(1/q)) := by
  refine seventh_interpolate_aux (by split <;> positivity) ?_
  intro J _ below bd
  rw [← mul_div_assoc, mul_one,div_mul_eq_mul_div,div_le_iff₀ hq]
  split at below
  · linarith only [below]
  rename_i high
  have b := bd 5
  rw [if_neg high] at b
  norm_num at b
  rcases b with b|b <;> linarith only [b,high]

set_option maxHeartbeats 1400000

open Finset MmsVII MmsPicking

def MmsVII.Trial {α : Type} [DecidableEq α] (f : Finset α → ℝ)
    (D : Finset α) (h : ℝ) : Prop :=
  ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D ⊆ U j ∪ U t) → ∑ j, f (U j) ≤ h

theorem mms_seventh_price_rule {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} (hn : 0 < n)
    (C strong : Finset (Finset α)) (W : Finset α → Prop)
    (d : Profile n W C) (ss : strong ⊆ C) (count : strong.card + C.card = 2*n)
    (dis : Set.PairwiseDisjoint (C : Set (Finset α)) id)
    (trialP : ∀ D ∈ strong, ∀ S ⊆ D, ¬ play S W true →
      Trial (charge W C d.q d.p) (D \ S) (1/d.q))
    (trialQ : ∀ D ∈ strong, ∀ S ⊆ D, ¬ play S W false →
      Trial (charge W C d.q d.p) (D \ S) (max (1/d.q) (2*min 2 (1/d.p))))
    (trialPair : ∀ D ∈ C, ∀ E ∈ C, D ∉ strong → E ∉ strong → D ≠ E →
      ∀ S ⊆ D, ¬ play S W false → ∀ T ⊆ E, ¬ play T W false →
      Trial (charge W C d.q d.p) ((D \ S) ∪ (E \ T)) (2*(1/d.q)))
    (w : α → ℝ) (nn : ∀ e, 0 ≤ w e) :
    ∃ (D : Finset α) (k : ℕ) (u h : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ 0 ≤ h ∧
      ((k:ℝ)+u) * (∑ e ∈ D, w e) * ((n:ℝ)-7/8) ≤ ∑ e, w e ∧
      h * ((1-u)/((k:ℝ)+1) + u/((k:ℝ)+2)) ≤ 1 ∧
      ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D ⊆ U j ∪ U t) →
        ∑ j, charge W C d.q d.p (U j) ≤ h := by
  classical
  have hq := d.pos
  have hp := hq.trans_le d.le
  let c : ℝ := (n:ℝ) - 7/8
  let T := ∑ e, w e
  let total (D : Finset α) := ∑ e ∈ D, w e
  have T0 : 0 ≤ T := sum_nonneg fun e _ => nn e
  have c0 : 0 ≤ c := by
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold c
    linarith only [one]
  have sub (D) : total D ≤ T :=
    sum_le_sum_of_subset_of_nonneg (subset_univ D) fun e _ _ => nn e
  have nn' (D) : 0 ≤ total D := sum_nonneg fun e _ => nn e
  let r (j : ↥C) := total j.val * c / T
  have r0 (j) : 0 ≤ r j := div_nonneg (mul_nonneg (nn' _) c0) T0
  have scale (j : ↥C) : r j * T = total j.val * c := by
    by_cases zero : T = 0
    · have b : total j.val = 0 := le_antisymm ((sub j.val).trans_eq zero) (nn' _)
      rw [zero,mul_zero,b,zero_mul]
    exact div_mul_cancel₀ _ zero
  have budget : (∑ j, r j) ≤ c := by
    by_cases zero : T = 0
    · simpa only [r,zero,div_zero,sum_const_zero] using c0
    have all : ∑ j : ↥C, total j.val ≤ T := by
      calc
        _ = ∑ D ∈ C, total D := sum_attach C total
        _ = ∑ e ∈ C.biUnion id, w e := (sum_biUnion dis).symm
        _ ≤ T := sub _
    apply le_of_mul_le_mul_right _ (lt_of_le_of_ne T0 (Ne.symm zero))
    rw [sum_mul,sum_congr rfl fun j _ => scale j,← sum_mul,mul_comm c]
    exact mul_le_mul_of_nonneg_right all c0
  by_contra failed
  have costly {D z h} (h0 : 0 ≤ h) (a : Affords z h)
      (test : Trial (charge W C d.q d.p) D h) :
      z * T < total D * c := by
    obtain ⟨k,u,u0,u1,mass,fee⟩ := a
    by_contra! cheap
    apply failed
    refine ⟨D,k,u,h,u0,u1,h0,?_,fee,test⟩
    have b := mul_le_mul_of_nonneg_left cheap (add_nonneg (Nat.cast_nonneg k) u0)
    rw [← mul_assoc _ z T,mass,one_mul,← mul_assoc] at b
    exact b
  have deletion (j : ↥C) (t : Bool) : ∃ S ⊆ j.val, ¬ play S W t ∧
      total (j.val \ S) * c ≤ (r j * d.rate t j.val) * T := by
    obtain ⟨S,hS,lose,price⟩ := (d.tariff t j.val j.property).2.2.2 w nn
    refine ⟨S,hS,lose,?_⟩
    have sc := congrArg (fun x => x * d.rate t j.val) (scale j)
    change total (j.val \ S) ≤ d.rate t j.val * total j.val at price
    linarith only [sc,mul_le_mul_of_nonneg_right price c0]
  let s (j : ↥C) : Prop := j.val ∈ strong
  have scard : (univ.filter s).card = strong.card := by
    refine card_bij (fun j _ => j.val) ?_ ?_ ?_
    · exact fun j hj => (mem_filter.mp hj).2
    · exact fun _ _ _ _ e => Subtype.ext e
    exact fun D hD => ⟨⟨D,ss hD⟩,mem_filter.mpr ⟨mem_univ _,hD⟩,rfl⟩
  have size : 2 * (univ.filter s).card + (univ.filter (fun j => ¬ s j)).card = 2*n := by
    have a := card_filter_add_card_filter_not (s := univ) s
    rw [card_univ,Fintype.card_coe] at a
    omega
  have lower : (n:ℝ) - 3/4 ≤ ∑ j, r j := by
    refine mms_seventh_class_price_bound n s size d.q d.p
      (fun j => d.rate false j.val) (fun j => d.rate true j.val) r hq
      (fun j => (d.tariff false _ j.property).1) (fun j => d.ord _ j.property)
      (fun j => (d.tariff true _ j.property).2.1.le) ?_ ?_ r0 ?_ ?_
    · exact (sum_attach C (fun D => min (d.rate false D) (2*d.q))).trans d.qsum
    · exact (sum_attach C (d.rate true)).trans d.psum
    · intro j hj
      obtain ⟨S,subS,lose,cost⟩ := deletion j false
      have qprice := lt_of_mul_lt_mul_right
        ((costly (by positivity) (mms_seventh_interpolate_D hq hp)
          (trialQ j.val hj S subS lose)).trans_le cost) T0
      split
      next low =>
        rw [if_pos low] at qprice
        exact qprice.le
      next high =>
        rw [if_neg high] at qprice
        obtain ⟨X,subX,bad,px⟩ := deletion j true
        have pprice := lt_of_mul_lt_mul_right
          ((costly (by positivity) (mms_seventh_interpolate_H (not_le.mp high))
            (trialP j.val hj X subX bad)).trans_le px) T0
        exact ⟨pprice.le,qprice.le⟩
    intro j k hj hk ne
    have dv : j.val ≠ k.val := fun e => ne (Subtype.ext e)
    obtain ⟨S,subS,loseS,costS⟩ := deletion j false
    obtain ⟨X,subX,loseX,costX⟩ := deletion k false
    have both := costly (by positivity) (mms_seventh_interpolate_pair hq)
      (trialPair j.val j.property k.val k.property hj hk dv S subS loseS X subX loseX)
    have sep : Disjoint (j.val \ S) (k.val \ X) :=
      (dis j.property k.property dv).mono sdiff_subset sdiff_subset
    have plus : total ((j.val \ S) ∪ (k.val \ X)) =
        total (j.val \ S) + total (k.val \ X) := sum_union sep
    rw [plus,add_mul] at both
    apply le_of_lt
    apply lt_of_mul_lt_mul_right _ T0
    rw [add_mul]
    exact both.trans_le (add_le_add costS costX)
  unfold c at budget
  linarith only [budget,lower]

open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
namespace MmsVII
open Finset MmsPicking MmsDenials MmsSeventhOpenings
variable {α : Type} [DecidableEq α] {W : Finset α → Prop} {C : Finset (Finset α)}
  {D S : Finset α} {p q : ℝ}

lemma low_high (hq : 0 < q) (hp : q ≤ p) : min 2 (1 / p) ≤ 1 / q :=
  (min_le_right _ _).trans (one_div_le_one_div_of_le hq hp)

lemma charge_ge (hq : 0 < q) (hp : q ≤ p) (W : Finset α → Prop) (C : Finset (Finset α))
    (S : Finset α) : 0 ≤ charge W C q p S := by
  have b := hq.trans_le hp
  unfold charge
  split_ifs <;> positivity

lemma charge_le (hq : 0 < q) (hp : q ≤ p) (W : Finset α → Prop) (C : Finset (Finset α))
    (S : Finset α) : charge W C q p S ≤ 1/q := by
  unfold charge
  split_ifs
  · positivity
  · exact low_high hq hp
  exact le_rfl

lemma charge_anti (hq : 0 < q) (hp : q ≤ p) (m : Monotone W) (C : Finset (Finset α)) :
    Antitone (charge W C q p) := by
  intro A B sub
  by_cases w : play B W false
  · simpa only [charge, if_pos w] using charge_ge hq hp W C A
  have f : ¬ play A W false := fun k => w (enlarge m sub false k)
  by_cases t : LocalWin W C A
  · obtain ⟨E,hE,b⟩ := t
    have a : LocalWin W C A := ⟨E,hE,b⟩
    have c : LocalWin W C B :=
      ⟨E,hE,enlarge m (inter_subset_inter sub (Subset.refl _)) true b⟩
    simp only [charge, if_neg w, if_neg f, if_pos a, if_pos c, le_refl]
  simpa only [charge, if_neg f, if_neg t] using charge_le hq hp W C B

lemma bound {H : ℝ} (nn : 0 ≤ H) (unit : ∀ A, charge W C q p A ≤ H)
    (two : ∀ A B, pair D A B → ¬ play A W false → ¬ play B W false →
      charge W C q p A + charge W C q p B ≤ H)
    (three : ∀ A B E, pair D A B → pair D B E → pair D E A →
      play A W false ∨ play B W false ∨ play E W false) :
    ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D ⊆ U j ∪ U t) →
      ∑ j, charge W C q p (U j) ≤ H := by
  intro r U cov
  have cp {i j} (ne : i ≠ j) : pair D (U i) (U j) :=
    fun _ hx => mem_union.mp (cov i j ne hx)
  have zero (i) (h : play (U i) W false) : charge W C q p (U i) = 0 := if_pos h
  by_cases yes : ∀ i, play (U i) W false
  · rw [sum_eq_zero (fun i _ => zero i (yes i))]
    exact nn
  obtain ⟨i,f⟩ := not_forall.mp yes
  by_cases rest : ∀ j, j ≠ i → play (U j) W false
  · rw [sum_eq_single i (fun j _ ne => zero j (rest j ne)) (by simp)]
    exact unit _
  push Not at rest
  obtain ⟨j,ji,g⟩ := rest
  have sub : ({i,j} : Finset (Fin r)) ⊆ univ := subset_univ _
  rw [← sum_subset sub (by
    intro l _ nl
    simp only [mem_insert, mem_singleton,not_or] at nl
    exact zero _ (((three _ _ _ (cp ji.symm) (cp (Ne.symm nl.2)) (cp nl.1)).resolve_left f).resolve_left g)),
    sum_pair ji.symm]
  exact two _ _ (cp ji.symm) f g

omit [DecidableEq α] in
lemma noSeven
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (A B E F G H I : Finset α)
    (a : ¬W A) (b : ¬W B) (c : ¬W E) (d : ¬W F) (e : ¬W G) (f : ¬W H) (g : ¬W I) :
    ∃ x ∈ D, x ∉ A ∧ x ∉ B ∧ x ∉ E ∧ x ∉ F ∧ x ∉ G ∧ x ∉ H ∧ x ∉ I := by
  obtain ⟨x,hx,h⟩ := rank ![A,B,E,F,G,H,I] (by
    intro j; fin_cases j <;> first | exact a | exact b | exact c | exact d | exact e | exact f | exact g)
  exact ⟨x,hx,h 0,h 1,h 2,h 3,h 4,h 5,h 6⟩

variable [Nonempty α]

lemma noSplit (m : Monotone W) (sm : ∀ a b, ¬W {a,b})
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (A B E : Finset α) (a : ¬ play A W true) (b : ¬ play B W false) (c : ¬ play E W false)
    (cov : ∀ x ∈ D, x ∈ A ∨ x ∈ B ∨ x ∈ E) : False := by
  have loss : ¬ ∀ U ⊆ A, W U ∨ W (A \ U) := fun h => a (start m h)
  push Not at loss
  obtain ⟨U,_,u,v⟩ := loss
  obtain ⟨y,P,Q,hp,hq,s⟩ := denial m (Classical.arbitrary α) B b
  obtain ⟨z,R,T,hr,ht,t⟩ := denial m y E c
  obtain ⟨x,hx,xu,xv,xp,xq,xr,xt,xy⟩ := noSeven rank _ _ _ _ _ _ _ u v hp hq hr ht (sm y z)
  simp only [mem_insert,mem_singleton,not_or] at xy
  rcases cov x hx with h | h | h
  · exact xv (mem_sdiff.mpr ⟨h,xu⟩)
  · exact ((s x h).resolve_left xy.1).elim xp xq
  exact ((t x h).resolve_left xy.2).elim xr xt

lemma weak (m : Monotone W) (s : ∀ a, ¬W {a})
    (rank : ∀ f : Fin 6 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (bad : ¬play S W false) : MmsFourthColors.four W (D \ S) := by
  obtain ⟨y,P,Q,hp,hq,t⟩ := denial m (Classical.arbitrary α) S bad
  intro A B E a b c
  obtain ⟨x,hx,h⟩ := rank ![A,B,E,P,Q,{y}] (by
    intro j; fin_cases j <;> first | exact a | exact b | exact c | exact hp | exact hq | exact s y)
  refine ⟨x,mem_sdiff.mpr ⟨hx,fun u => ?_⟩,h 0,h 1,h 2⟩
  exact (t x u).elim (fun e => h 5 (show x ∈ ({y} : Finset α) from mem_singleton.mpr e))
    (fun v => v.elim (h 3) (h 4))

lemma strong (m : Monotone W) (s : ∀ a, ¬W {a})
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (bad : ¬play S W false) : hard W (D \ S) := by
  obtain ⟨y,P,Q,hp,hq,t⟩ := denial m (Classical.arbitrary α) S bad
  intro A B E F a b c d
  obtain ⟨x,hx,ha,hb,hc,hd,u,v,w⟩ := noSeven rank _ _ _ _ _ _ _ a b c d hp hq (s y)
  exact ⟨x,mem_sdiff.mpr ⟨hx,fun k => (t x k).elim (fun e => w (mem_singleton.mpr e))
    (fun j => j.elim u v)⟩,ha,hb,hc,hd⟩

lemma trialP (m : Monotone W) (sm : ∀ a b, ¬W {a,b}) (hq : 0 < q) (hp : q ≤ p)
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (bad : ¬play S W true) :
    ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D \ S ⊆ U j ∪ U t) →
      ∑ j, charge W C q p (U j) ≤ 1/q := by
  have two (A B) (u : pair (D \ S) A B) (a : ¬play A W false) (b : ¬play B W false) :
      False := by
    apply noSplit m sm rank S A B bad a b
    intro x hx
    exact or_iff_not_imp_left.mpr fun h => u x (mem_sdiff.mpr ⟨hx,h⟩)
  apply bound (by positivity) (charge_le hq hp W C)
  · exact fun A B u a b => (two A B u a b).elim
  intro A B E u _ _
  by_contra! h
  exact two A B u h.1 h.2.1

lemma trialQ (m : Monotone W) (sm : ∀ a b, ¬W {a,b}) (hq : 0 < q) (hp : q ≤ p)
    (hd : D ∈ C)
    (rank : ∀ f : Fin 7 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (bad : ¬play S W false) :
    ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → D \ S ⊆ U j ∪ U t) →
      ∑ j, charge W C q p (U j) ≤ max (1/q) (2*min 2 (1/p)) := by
  have s (x) : ¬W {x} := by simpa using sm x x
  have both (A B) (u : pair (D \ S) A B) (b : ¬play B W false) : LocalWin W C A := by
    refine ⟨D,hd,?_⟩
    by_contra no
    apply noSplit m sm rank _ _ _ no bad b
    intro x hx
    by_cases t : x ∈ S
    · exact .inr (.inl t)
    exact (u x (mem_sdiff.mpr ⟨hx,t⟩)).imp (fun i => mem_inter.mpr ⟨i,hx⟩) Or.inr
  apply bound (le_max_of_le_left (by positivity)) (fun A => le_max_of_le_left (charge_le hq hp W C A))
  · intro A B u a b
    simp only [charge,if_neg a,if_neg b,if_pos (both A B u b),if_pos (both B A (flip u) a)]
    rw [←two_mul]
    exact le_max_right _ _
  exact fun A B E => mms_seventh_three_picking_boards W m s _ A B E (strong m s rank bad)

lemma trialPair {E T : Finset α} (m : Monotone W) (s : ∀ a, ¬W {a})
    (hq : 0 < q) (hp : q ≤ p) (dis : Disjoint D E)
    (rD : ∀ f : Fin 6 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ D, ∀ j, x ∉ f j)
    (rE : ∀ f : Fin 6 → Finset α, (∀ j, ¬ W (f j)) → ∃ x ∈ E, ∀ j, x ∉ f j)
    (bad : ¬play S W false) (fail : ¬play T W false) :
    ∀ (r : ℕ) (U : Fin r → Finset α), (∀ j t, j ≠ t → (D \ S) ∪ (E \ T) ⊆ U j ∪ U t) →
      ∑ j, charge W C q p (U j) ≤ 2*(1/q) := by
  have unit := charge_le hq hp W C
  have v : 0 < 1/q := by positivity
  apply bound (by positivity) (fun A => (unit A).trans (by linarith only [v]))
  · intro A B _ _ _
    linarith only [unit A, unit B]
  exact mms_seventh_two_four_color_regions W m _ _ (weak m s rD bad) (weak m s rE fail)
    (Disjoint.mono sdiff_subset sdiff_subset dis)

end MmsVII
end

open Finset MmsVII MmsPicking
set_option maxHeartbeats 1800000

theorem mms_seventh_first_layer {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {n : ℕ} (hn : 0 < n) (W : Fin n → Finset α → Prop)
    (C large : Fin n → Finset (Finset α)) (m : ∀ i, Monotone (W i))
    (sm : ∀ i x y, ¬ W i {x,y}) (ss : ∀ i, large i ⊆ C i)
    (count : ∀ i, (large i).card + (C i).card = 2*n)
    (dis : ∀ i, Set.PairwiseDisjoint (C i : Set (Finset α)) id)
    (weakRank : ∀ i D, D ∈ C i → ∀ f : Fin 6 → Finset α,
      (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j)
    (strongRank : ∀ i D, D ∈ large i → ∀ f : Fin 7 → Finset α,
      (∀ j, ¬ W i (f j)) → ∃ z ∈ D, ∀ j, z ∉ f j)
    (d : ∀ i, Profile n (W i) (C i)) :
    ∃ S : Fin n → Finset α, (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∑ i, charge (W i) (C i) (d i).q (d i).p (S i) ≤ n := by
  classical
  have small (i) (a) : ¬ W i {a} := by simpa using sm i a a
  let f (i) := charge (W i) (C i) (d i).q (d i).p
  have nn (i S) : 0 ≤ f i S := charge_ge (d i).pos (d i).le (W i) (C i) S
  have anti (i) : Antitone (f i) := charge_anti (d i).pos (d i).le (m i) (C i)
  have firstLayer : ∃ S : Fin n → Finset α, (Pairwise fun i j => Disjoint (S i) (S j)) ∧
      ∑ i, f i (S i) ≤ n := by
    apply mms_seventh_auction hn f nn anti
    intro i
    refine mms_seventh_price_rule hn (C i) (large i) (W i) (d i) (ss i) (count i) (dis i) ?_ ?_ ?_
    · intro D hD U _ b
      exact trialP (m i) (sm i) (d i).pos (d i).le (strongRank i D hD) b
    · intro D hD U _ b
      exact trialQ (m i) (sm i) (d i).pos (d i).le (ss i hD) (strongRank i D hD) b
    intro D hD F hF _ _ ne U _ b V _ c
    exact trialPair (m i) (small i) (d i).pos (d i).le (dis i hD hF ne)
      (weakRank i D hD) (weakRank i F hF) b c
  exact firstLayer
