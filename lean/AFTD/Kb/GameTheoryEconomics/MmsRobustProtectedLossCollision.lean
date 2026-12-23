import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# mms_robust_protected_loss_collision

Topic: fair_division   Node: 46fd073b5104

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here from protected losses and forbidden pairs. Compare arXiv:2612.31277 §4 on the unrestricted half question and arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. Example of the incidence conditions in experiment 75609.

Let n be at least 100000. At n coordinates with n labels each, forbid a symmetric set of pairs of labels on different coordinates. Each label forbids at most ten choices per other coordinate. At most n squared divided by 100000 ordered pairs are forbidden. Let p be a map of the coordinates such that each has a preimage different from itself. For every coloring f of words of length n over n symbols by coordinate indices, there exist words x,y avoiding the forbidden pairs, both of color i, agreeing at i and differing everywhere outside i and p(i).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
namespace MmsLarge
noncomputable section
open Finset
open Classical

abbrev Ban (I : Type) (q : ℕ) := I → I → Fin q → Finset (Fin q)

variable {I : Type} [Fintype I] [DecidableEq I] {q : ℕ} [NeZero q]

def links (R : Ban I q) := univ.filter fun e : L I q × L I q =>
  e.1.1 ≠ e.2.1 ∧ e.2.2 ∈ R e.1.1 e.2.1 e.1.2

def respects (R : Ban I q) (T : Finset I) (x : X I q) :=
  ∀ i ∈ T, ∀ j ∈ T, i ≠ j → x j ∉ R i j (x i)

lemma flag_or (a b : Prop) : flag (a ∨ b) ≤ flag a + flag b := by
  by_cases h : a <;> by_cases g : b <;> simp [flag,h,g] <;> norm_num

lemma flag_bounded (p : Prop) : flag p ≤ 1 := by
  rcases flag_bit p with h|h <;> simp [h]

lemma flag_union {A : Type} (s : Finset A) (P : A → Prop) {Q : Prop}
    (h : Q → ∃ a ∈ s, P a) : flag Q ≤ ∑ a ∈ s, flag (P a) := by
  by_cases r : Q
  · obtain ⟨a,ha,e⟩ := h r
    exact (flag_le (fun _ => e)).trans (single_le_sum (f := fun b => flag (P b))
      (fun _ _ => flag_nonneg _) ha)
  rw [show flag Q = 0 from if_neg r]
  exact sum_nonneg fun _ _ => flag_nonneg _

lemma bad_measure {r : ℕ} [NeZero r] (R : Ban I q) (T : Finset I)
    (v : I → Fin r → Fin q) (inj : ∀ i ∈ T, Function.Injective (v i)) :
    av (fun z : X I r => flag (¬ respects R T (fun i => v i (z i)))) ≤
      ((links R).card:ℝ) * unit r := by
  let H (z : X I r) (e : L I q × L I q) := e.1.1 ∈ T ∧ e.2.1 ∈ T ∧
    v e.1.1 (z e.1.1) = e.1.2 ∧ v e.2.1 (z e.2.1) = e.2.2
  have le (z : X I r) : flag (¬ respects R T (fun i => v i (z i))) ≤
      ∑ e ∈ links R, flag (H z e) := by
    apply flag_union
    unfold respects
    intro h
    push Not at h
    obtain ⟨i,hi,j,hj,ne,e⟩ := h
    exact ⟨((i,v i (z i)),(j,v j (z j))),mem_filter.mpr ⟨mem_univ _,ne,e⟩,hi,hj,rfl,rfl⟩
  apply (mono le).trans
  rw [distribute,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro e he
  by_cases some : ∃ z, H z e
  case neg =>
    push Not at some
    simp only [flag,some,if_false,zero,unit]
    positivity
  obtain ⟨z,i,j,a,b⟩ := some
  let l : L I r := (e.1.1,z e.1.1)
  let t (_ : L I r) : L I r := (e.2.1,z e.2.1)
  rw [← active_mass t l (Ne.symm (mem_filter.mp he).2.1)]
  exact mono fun x => flag_le fun h => ⟨inj _ i (a.trans h.2.2.1.symm),
    inj _ j (b.trans h.2.2.2.symm)⟩

lemma avoid_few {r : ℕ} [NeZero r] (R : Ban I q) (T : Finset I)
    (v : I → Fin r → Fin q) (inj : ∀ i ∈ T, Function.Injective (v i))
    (small : (links R).card < r*r) :
    ∃ z : X I r, respects R T (fun i => v i (z i)) := by
  by_contra! no
  have e := bad_measure R T v inj
  have a (z : X I r) : flag (¬ respects R T (fun i => v i (z i))) = 1 := if_pos (no z)
  simp only [a,const,unit] at e
  have pos : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  field_simp at e
  exact (show ((links R).card:ℝ) < (r:ℝ)*r by exact_mod_cast small).not_ge (by linarith)

end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {r q : ℕ} [NeZero r] [NeZero q]

def sat (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I) (z : X I r) :=
  respects R T (fun i => v i (z i))
def chance (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I) :=
  av fun z => flag (sat v R T z)

lemma sub_sat {v : I → Fin r → Fin q} {R : Ban I q} {S T : Finset I}
    {z : X I r} (h : sat v R T z) (s : S ⊆ T) : sat v R S z :=
  fun i hi j hj => h i (s hi) j (s hj)

lemma rare (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (i j : I) (ij : i ≠ j) (hj : j ∉ T)
    (inj : Function.Injective (v j)) (small : ∀ a, (R i j a).card ≤ 11) :
    av (fun z : X I r => flag (sat v R T z ∧ v j (z j) ∈ R i j (v i (z i)))) ≤
      (11/(r:ℝ))*chance v R T := by
  unfold chance
  rw [refresh j,←scale]
  apply mono
  intro z
  have ig (a : Fin r) : sat v R T (Function.update z j a) ↔ sat v R T z := by
    have eq (k : I) (hk : k ∈ T) : Function.update z j a k = z k :=
      Function.update_of_ne (fun e : k = j => hj (e ▸ hk)) _ _
    constructor
    · intro h k hk l hl ne
      simpa only [eq k hk,eq l hl] using h k hk l hl ne
    · intro h k hk l hl ne
      simpa only [eq k hk,eq l hl] using h k hk l hl ne
  by_cases hz : sat v R T z
  case neg => simp [ig,hz,flag,zero]
  simp only [ig,hz,true_and,Function.update_self,Function.update_of_ne ij,
    show flag True = 1 from if_pos trivial,mul_one]
  let U := univ.filter (fun a => v j a ∈ R i j (v i (z i)))
  have le : U.card ≤ 11 := by
    refine le_trans ?_ (small (v i (z i)))
    refine card_le_card_of_injOn (v j) ?_ inj.injOn
    exact fun a ha => (mem_filter.mp ha).2
  have e : ∑ a, flag (v j a ∈ R i j (v i (z i))) = (U.card:ℝ) := by
    simp only [flag_eq,←sum_filter,sum_const,nsmul_eq_mul,mul_one,U]
  unfold av
  rw [e,Fintype.card_fin]
  exact div_le_div_of_nonneg_right (by exact_mod_cast le) (by positivity)

lemma insertion (v : I → Fin r → Fin q) (R : Ban I q) (T : Finset I)
    (i : I) (hi : i ∉ T)
    (inj : ∀ j ∈ insert i T, Function.Injective (v j))
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 11) :
    chance v R T ≤ chance v R (insert i T) + ∑ j ∈ T, 22/(r:ℝ)*chance v R (T.erase j) := by
  let A (z : X I r) (j : I) := sat v R (T.erase j) z ∧ v j (z j) ∈ R i j (v i (z i))
  let B (z : X I r) (j : I) := sat v R (T.erase j) z ∧ v i (z i) ∈ R j i (v j (z j))
  have le (z) : flag (sat v R T z) ≤ flag (sat v R (insert i T) z) +
      ∑ j ∈ T, (flag (A z j)+flag (B z j)) := by
    have step : sat v R T z ∧ ¬ sat v R (insert i T) z → ∃ j ∈ T, A z j ∨ B z j := by
      rintro ⟨s,n⟩
      unfold sat respects at n
      push Not at n
      obtain ⟨j,hj,k,hk,ne,hit⟩ := n
      rcases mem_insert.mp hj with rfl|a
      · have b : k ∈ T := (mem_insert.mp hk).resolve_left ne.symm
        exact ⟨_,b,Or.inl ⟨sub_sat s (erase_subset _ _),hit⟩⟩
      rcases mem_insert.mp hk with rfl|b
      · exact ⟨_,a,Or.inr ⟨sub_sat s (erase_subset _ _),hit⟩⟩
      exact False.elim (s _ a _ b ne hit)
    have res := (flag_union T (fun j => A z j ∨ B z j) step).trans
      (sum_le_sum fun j _ => flag_or _ _)
    refine le_trans ?_ (add_le_add le_rfl res)
    by_cases a : sat v R T z <;> by_cases b : sat v R (insert i T) z <;>
      simp [flag,a,b]
  have t := mono le
  rw [plus,distribute] at t
  apply t.trans
  refine add_le_add le_rfl (sum_le_sum ?_)
  intro j hj
  have ne : i ≠ j := fun e => hi (e.symm ▸ hj)
  have a : av (fun z => flag (A z j)) ≤ 11/(r:ℝ)*chance v R (T.erase j) :=
    rare v R _ i j ne (notMem_erase _ _) (inj j (mem_insert_of_mem hj)) (small _ _ ne)
  have b : av (fun z => flag (B z j)) ≤ 11/(r:ℝ)*chance v R (T.erase j) :=
    rare v R _ j i ne.symm (fun h => hi (mem_erase.mp h).2)
      (inj i (mem_insert_self _ _)) (small _ _ ne.symm)
  rw [plus]
  simp only [div_eq_mul_inv] at a b ⊢
  linarith only [a,b]

lemma positive_chance (v : I → Fin r → Fin q) (R : Ban I q)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 11)
    (T : Finset I) (inj : ∀ i ∈ T, Function.Injective (v i))
    (size : 88*T.card ≤ r) :
    0 < chance v R T ∧ ∀ i ∈ T, chance v R (T.erase i) ≤ 2*chance v R T := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases empty : T = ∅
    · subst T; simp [chance,sat,respects,flag,const]
    have step (i : I) (hi : i ∈ T) : 0 < chance v R T ∧
        chance v R (T.erase i) ≤ 2*chance v R T := by
      let U := T.erase i
      have ss : U ⊂ T := erase_ssubset hi
      have sz : 88*U.card ≤ r := le_trans (Nat.mul_le_mul_left 88 (card_le_card ss.1)) size
      obtain ⟨pos,est⟩ := ih U ss (fun j hj => inj _ (ss.1 hj)) sz
      have eq : insert i U = T := insert_erase hi
      have le := insertion v R U i (notMem_erase _ _) (by rwa [eq]) small
      rw [eq] at le
      have h : (∑ j ∈ U, 22/(r:ℝ)*chance v R (U.erase j)) ≤ chance v R U / 2 := by
        have a := sum_le_sum (s := U) fun j hj =>
          mul_le_mul_of_nonneg_left (est _ hj) (show 0 ≤ 22/(r:ℝ) by positivity)
        rw [sum_const,nsmul_eq_mul] at a
        apply a.trans
        have z : 88*(U.card:ℝ) ≤ r := by exact_mod_cast sz
        have pr : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
        field_simp
        <;> nlinarith only [mul_le_mul_of_nonneg_right z pos.le,z]
      change 0 < chance v R T ∧ chance v R U ≤ 2*chance v R T
      constructor <;> linarith only [pos,le,h]
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
    exact ⟨(step k hk).1,fun i hi => (step i hi).2⟩

lemma avoid_local (v : I → Fin r → Fin q) (R : Ban I q)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 11)
    (T : Finset I) (inj : ∀ i ∈ T, Function.Injective (v i))
    (size : 88*T.card ≤ r) : ∃ z, sat v R T z := by
  by_contra! no
  have h := (positive_chance v R small T inj size).1
  simp [chance,flag,no,zero] at h

end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def Partial (d : I) (p : I → I) (f : Loss I q) : Prop :=
  ∀ x y, f x ≠ d → own f x = own f y → ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j

lemma partial_weak (hq : 100 ≤ q) (size : Fintype.card I ≤ q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    {l : L I q} (weak : l ∉ stars p f) (ne : l.1 ≠ d) : mass f l ≤ 19/20 * unit q := by
  have nq : (0:ℝ) < q := by positivity
  by_cases e : ∃ x, own f x = l
  case neg =>
    push Not at e
    simp only [mass,flag, e, if_false,zero,unit]
    positivity
  let R (x : X I q) := ∃ y, own f y = l ∧ ∀ j, j ≠ l.1 → j ≠ p l.1 → y j = x j
  let g (x) := flag (R x)
  have projection (x : X I q) (j : I) (nj : j = l.1 ∨ j = p l.1) (a : Fin q) :
      g (Function.update x j a) = g x := by
    apply congrArg flag
    apply propext
    have eq (i) (hi : i ≠ l.1) (hp : i ≠ p l.1) :
        (Function.update x j a) i = x i :=
      Function.update_of_ne (fun e => nj.elim (fun t => hi (e.trans t)) (fun t => hp (e.trans t))) _ _
    simp only [R]
    exact exists_congr fun y => and_congr_right fun _ =>
      forall_congr' fun i => forall_congr' fun hi => forall_congr' fun hp => by rw [eq i hi hp]
  have h1 (x y) (hx : g x ≠ 0) (hy : g y ≠ 0) : ∃ i, x i = y i := by
    obtain ⟨a,ha,ea⟩ := (show R x from flag_ne hx)
    obtain ⟨b,hb,eb⟩ := (show R y from flag_ne hy)
    obtain ⟨j,ne,np,eq⟩ := ok a b (fun e => ne ((own_src ha).1.symm.trans e)) (ha.trans hb.symm)
    rw [(own_src ha).1] at ne np
    exact ⟨j,(ea j ne np).symm.trans (eq.trans (eb j ne np))⟩
  have proj (x) (hx : own f x = l) : g x = 1 :=
    if_pos (show R x from ⟨x,hx,fun _ _ _ => rfl⟩)
  have h2 (j : I) (a : Fin q) : ∃ x, g x ≠ 0 ∧ x j ≠ a := by
    by_cases nj : j = l.1 ∨ j = p l.1
    · haveI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
      obtain ⟨b,hb⟩ := exists_ne a
      obtain ⟨x,hx⟩ := e
      exact ⟨Function.update x j b,by rw [projection _ _ nj,proj x hx]; norm_num, by simpa⟩
    push Not at nj
    by_contra! bad
    exact weak (mem_filter.mpr ⟨mem_univ _,(j,a),nj.1,nj.2,fun x hx =>
      bad x (by rw [proj x hx]; norm_num)⟩)
  have small := gap g hq size (fun _ => flag_bit _) h1 h2
  have bound (x : X I q) : flag (own f x = l) ≤ flag (l.2=x l.1) * g x := by
    by_cases hx : own f x = l
    · rw [proj x hx]; simp [flag,hx,(own_src hx).2]
    rw [show flag (own f x = l) = 0 by simp [flag,hx]]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  have r := mono bound
  rw [fixed _ _ g (fun x => projection x _ (Or.inl rfl))] at r
  apply r.trans
  unfold unit
  field_simp
  <;> linarith

lemma relaxed (hq : 100000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (rareD : av (fun x => flag (f x = d)) ≤ 1/100000)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    99961/100000 ≤ total f (stars p f) ∧
    ((stars p f).card:ℝ)*unit q - total f (stars p f) ≤ 2/100000 := by
  let S := stars p f
  let W := Sᶜ
  have tot : total f S + total f W = 1 := (sum_add_sum_compl S _).trans (msum f)
  have e' : (S.card:ℝ)*unit q + (W.card:ℝ)*unit q ≤ 1 + 1/100000 := by
    rw [←add_mul,←Nat.cast_add,show S.card + W.card = Fintype.card (L I q) from card_add_card_compl S]
    simp only [L,Fintype.card_prod,size,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,unit]
    have h : (q:ℝ) ≥ 100000 := by exact_mod_cast hq
    have pq : (0:ℝ) < q := by positivity
    field_simp
    <;> nlinarith
  have a : total f S ≤ (S.card:ℝ)*unit q := by
    simpa only [sum_const,nsmul_eq_mul,total] using
      sum_le_sum (s := S) (fun l hl => star_mass (cert l hl))
  have lim : ∑ l ∈ W, mass f l * flag (l.1 = d) ≤ 1/100000 := by
    simp only [mass,←right,←distribute]
    refine le_trans (mono ?_) rareD
    intro x
    simp only [flag_eq,ite_mul,one_mul,zero_mul,sum_ite_eq]
    split
    · rfl
    split <;> norm_num
  have bd (l : L I q) (hl : l ∈ W) :
      mass f l ≤ 19/20 * unit q + mass f l * flag (l.1 = d) := by
    by_cases ne : l.1 = d
    · rw [show flag (l.1 = d) = 1 from if_pos ne,mul_one]
      exact le_add_of_nonneg_left (by unfold unit; positivity)
    rw [show flag (l.1 = d) = 0 from if_neg ne,mul_zero,add_zero]
    exact partial_weak (by omega) size.le ok (mem_compl.mp hl) ne
  have b := sum_le_sum bd
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at b
  have pos : 0 ≤ (W.card:ℝ)*unit q := by unfold unit; positivity
  change 99961/100000 ≤ total f S ∧ (S.card:ℝ)*unit q - total f S ≤ 2/100000
  unfold total at *
  constructor <;> linarith only [tot,e',a,b,pos,lim]

lemma zero_target (hq : 100000 ≤ q) {p : I → I} {f : Loss I q} {d : I}
    (ind : ∀ x a, f (Function.update x d a) = f x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    load f (stars p f) (fun l => (t l).1) d = 0 := by
  haveI : Nontrivial (Fin q) := Fin.nontrivial_iff_two_le.mpr (by omega)
  apply sum_eq_zero
  intro l hl
  by_cases e : (t l).1 = d
  case neg => simp [flag,e]
  have ne : l.1 ≠ d := fun u => (cert _ hl).1 (e.trans u.symm)
  obtain ⟨b,nb⟩ := exists_ne (t l).2
  have no (x) : own f x ≠ l := by
    intro r
    have y : own f (Function.update x d b) = l := by
      unfold own
      rw [ind,(own_src r).1,Function.update_of_ne ne,(own_src r).2]
    have hh := (cert _ hl).2.2 _ y
    rw [e,Function.update_self] at hh
    exact nb hh
  simp [mass,flag,no,zero]

lemma dominant (hq : 100000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (rareD : av (fun x => flag (f x = d)) ≤ 1/100000)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    ∃ i : I, i ≠ d ∧ 1999 * (q*q) ≤ 2000*((stars p f).filter (fun l => (t l).1 = i)).card := by
  haveI : Nonempty I := ⟨d⟩
  let S := stars p f
  let P := total f S
  let g (l : L I q) := (t l).1
  let D := load f S g
  obtain ⟨h,_,Max⟩ := exists_max_image (univ : Finset I) D univ_nonempty
  have lower (l : L I q) :
      mass f l * P ≤ mass f l * av (fun x => flag (rival S t l x)) +
        mass f l * (2/(q:ℝ)) + mass f l * D l.1 + mass f l * D h := by
    simp only [←mul_add]
    exact mul_le_mul_of_nonneg_left ((rival_lower cert l).trans
      (add_le_add le_rfl (Max (t l).1 (mem_univ _)))) (mpos _ _)
  have a := sum_le_sum (s := S) fun l _ => lower l
  simp only [sum_add_distrib,←sum_mul] at a
  have b : ∑ l ∈ S, mass f l * D l.1 ≤ 1/(q:ℝ)*P := inbound f S g (source_limit cert)
  have c : ∑ l ∈ S, mass f l * av (fun x => flag (rival S t l x)) ≤ 4/100000 := by
    apply (overlap cert).trans
    linarith only [(relaxed hq size ok rareD cert).2]
  have r : P*P ≤ 4/100000+P*(2/(q:ℝ)) + 1/(q:ℝ)*P + P*D h := by
    simpa only [P,total] using a.trans (add_le_add (add_le_add (add_le_add c le_rfl) b) le_rfl)
  have big : (100000:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by positivity
  have low : 99961/100000 ≤ P := (relaxed hq size ok rareD cert).1
  have high : 1/(q:ℝ) ≤ 1/100000 := one_div_le_one_div_of_le (by norm_num) big
  have dense : 1999/2000 ≤ D h := by
    have p0 : 0 < P := by linarith
    apply le_of_mul_le_mul_left _ p0
    have l1 := mul_le_mul_of_nonneg_left low p0.le
    have l2 := mul_le_mul_of_nonneg_right high p0.le
    simp only [div_eq_mul_inv] at r l1 l2 ⊢
    linarith only [r,l1,l2,low]
  have est := dense.trans (load_limit cert g h)
  unfold unit at est
  field_simp at est
  refine ⟨h,?_,?_⟩
  · intro e
    have z : D d = 0 := zero_target hq ind cert
    rw [e,z] at dense
    norm_num at dense
  exact_mod_cast (show (1999:ℝ) * ((q:ℝ)*q) ≤ 2000*((S.filter (fun l => g l = h)).card:ℝ) by
    linarith only [est])

lemma few_exceptions (hq : 100000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l)) (h : I)
    (pre : ∃ i, i ≠ h ∧ p i = h)
    (many : 1999 * (q*q) ≤ 2000*(S.filter (fun l => (t l).1=h)).card) :
    h ∉ good S t h ∧ (good S t h).card < q ∧ 900*((good S t h)ᶜ).card ≤ q := by
  let G := good S t h
  let B := Gᶜ
  have ex (i) (e : i = h ∨ p i = h) : i ∉ G := by
    have eq : directed S t h i = ∅ := by
      ext a
      simp only [directed,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
      rintro ⟨a,b⟩
      have r := cert _ a
      exact e.elim (fun v => r.1 (b.trans v.symm)) (fun v => r.2.1 (b.trans v.symm))
    intro m
    have z := (mem_filter.mp m).2
    rw [eq,card_empty] at z
    omega
  have nh := ex h (Or.inl rfl)
  obtain ⟨k,ne,hk⟩ := pre
  have low : 1 < B.card := one_lt_card.mpr
    ⟨k,mem_compl.mpr (ex k (Or.inr hk)),h,mem_compl.mpr nh,ne⟩
  have card : G.card + B.card = q+1 := (card_add_card_compl G).trans size
  refine ⟨nh,show G.card < q by omega,?_⟩
  have e (i) : 2 * (directed S t h i).card + (if i ∈ B then q else 0) ≤ 2*q := by
    have u := card_le_univ (directed S t h i)
    rw [Fintype.card_fin] at u
    by_cases hi : i ∈ B
    · have a : ¬ q ≤ 2*(directed S t h i).card := fun r => (mem_compl.mp hi)
        (mem_filter.mpr ⟨mem_univ _,r⟩)
      rw [if_pos hi]
      omega
    rw [if_neg hi]
    omega
  have r := sum_le_sum (s := univ) fun i _ => e i
  rw [sum_add_distrib,← mul_sum,split_count,← sum_filter,filter_mem_eq_inter,
    univ_inter,sum_const,sum_const,card_univ,size] at r
  simp only [smul_eq_mul] at r
  have est : (900*B.card)*q ≤ q*q := by
    have hq' : 100000*q ≤ q*q := Nat.mul_le_mul_right q hq
    nlinarith only [r,many,hq',show 0 ≤ q by omega]
  exact le_of_mul_le_mul_right est (by omega)

lemma partial_witness {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l))
    (h : I) (b : Fin q) (i : I) (a : Fin q)
    (ni : i ≠ d) (free : a ∉ directed (stars p f) t h i) :
    ∃ v : X I q, ∀ x, x h = b → own f x = (i,a) →
      ∃ j, j ≠ i ∧ j ≠ h ∧ x j = v j := by
  by_cases star : (i,a) ∈ stars p f
  · have tg := cert (i,a) star
    refine ⟨fun _ => (t (i,a)).2,fun x _ hx => ⟨_,tg.1,?_,tg.2.2 _ hx⟩⟩
    exact fun e => free (mem_filter.mpr ⟨mem_univ _,star,e⟩)
  by_cases any : ∃ y, own f y = (i,a)
  case neg => exact ⟨fun _ => b,fun x _ hx => False.elim (any ⟨_,hx⟩)⟩
  have w : ∃ y, own f y = (i,a) ∧ (h = i ∨ h = p i ∨ y h ≠ b) := by
    by_contra! no
    obtain ⟨y,hy⟩ := any
    exact star (mem_filter.mpr ⟨mem_univ _,(h,b),(no y hy).1,(no y hy).2.1,
        fun z hz => (no z hz).2.2⟩)
  obtain ⟨y,hy,alt⟩ := w
  refine ⟨y,?_⟩
  intro x xb hx
  obtain ⟨j,ji,jp,eq⟩ := ok x y (fun e => ni ((own_src hx).1.symm.trans e)) (hx.trans hy.symm)
  have e : f x = i := (own_src hx).1
  rw [e] at ji jp
  refine ⟨j,ji,?_,eq⟩
  rintro rfl
  exact alt.elim ji (fun a => a.elim jp (fun d => d (eq.symm.trans xb)))

end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

lemma samples (r : ℕ) (A : Finset (Fin q)) (size : r ≤ A.card) :
    ∃ v : Fin r → Fin q, Function.Injective v ∧ ∀ a, v a ∈ A := by
  have h : Fintype.card (Fin r) ≤ Fintype.card A := by simpa
  let u := Classical.choice (Function.Embedding.nonempty_of_card_le h)
  exact ⟨fun a => (u a).val,fun _ _ e => u.injective (Subtype.ext e),fun a => (u a).property⟩

lemma bad_agents (hq : 100000 ≤ q) (S : Finset (L I q)) (t : L I q → L I q)
    (h : I) (b : Fin q) (hB : h ∉ good S t h) (fewB : 900*((good S t h)ᶜ).card ≤ q)
    (Q : Ban I q) (small : ∀ i j, i ≠ j → ∀ a, (Q i j a).card ≤ 11) :
    ∃ y : X I q, y h = b ∧
      (∀ i ∉ good S t h, i ≠ h → y i ∉ directed S t h i) ∧
      ∀ i ∉ good S t h, ∀ j ∉ good S t h, i ≠ j → j ≠ h → y j ∉ Q i j (y i) := by
  let B := (good S t h)ᶜ
  let T := B.erase h
  let r := q/8
  haveI : NeZero r := ⟨by unfold r; omega⟩
  have many (i : I) (hi : i ∈ T) :
      r ≤ ((directed S t h i)ᶜ \ Q h i b).card := by
    have ne := (mem_erase.mp hi).1
    have nh := mem_compl.mp (mem_erase.mp hi).2
    have e : ¬q ≤ 2*(directed S t h i).card := fun u => nh (mem_filter.mpr ⟨mem_univ _,u⟩)
    have c := le_card_sdiff (Q h i b) (directed S t h i)ᶜ
    have k := small h i ne.symm b
    rw [card_compl,Fintype.card_fin] at c
    unfold r
    omega
  choose! v inj goodV using fun i hi => samples r _ (many i hi)
  have bound : 88*T.card ≤ r := by
    have a := card_le_card (erase_subset h B)
    change T.card ≤ B.card at a
    change 900*B.card ≤ q at fewB
    unfold r
    omega
  obtain ⟨z,hz⟩ := avoid_local v Q small T inj bound
  let y (i) := if i=h then b else v i (z i)
  refine ⟨y,if_pos rfl,?_,?_⟩
  · intro i hi ne
    have m : i ∈ T := mem_erase.mpr ⟨ne,mem_compl.mpr hi⟩
    rw [show y i = v i (z i) from if_neg ne]
    exact mem_compl.mp (mem_sdiff.mp (goodV i m (z i))).1
  intro i hi j hj ne jh
  have mj : j ∈ T := mem_erase.mpr ⟨jh,mem_compl.mpr hj⟩
  rw [show y j = v j (z j) from if_neg jh]
  by_cases ih : i = h
  · subst i
    rw [show y h = b from if_pos rfl]
    exact (mem_sdiff.mp (goodV j mj (z j))).2
  rw [show y i = v i (z i) from if_neg ih]
  exact hz i (mem_erase.mpr ⟨ih,mem_compl.mpr hi⟩) j mj ne

lemma combine_agents (hq : 100000 ≤ q) (G : Finset I) (fewB : 900*(Gᶜ).card ≤ q)
    (A : I → Finset (Fin q)) (many : ∀ i ∈ G, q ≤ 4*(A i).card)
    (R Q : Ban I q) (cost : 100000*(links R).card ≤ q*q)
    (small : ∀ i j, i ≠ j → ∀ a, (Q i j a).card ≤ 11)
    (y : X I q) :
    ∃ x : X I q, (∀ i ∉ G, x i = y i) ∧ (∀ i ∈ G, x i ∈ A i) ∧
      respects R G x ∧ ∀ i ∉ G, ∀ j ∈ G, x j ∉ Q i j (x i) := by
  let B := Gᶜ
  let r := q/8
  haveI : NeZero r := ⟨by unfold r; omega⟩
  let E (j) := B.biUnion fun i => Q i j (y i)
  have sz (j) (hj : j ∈ G) : r ≤ (A j \ E j).card := by
    have k : (E j).card ≤ B.card*11 := by
      refine (card_biUnion_le).trans ?_
      simpa only [sum_const,smul_eq_mul] using
        sum_le_sum (s := B) fun i hi => small i j
          (fun e => mem_compl.mp hi (e.symm ▸ hj)) (y i)
    have := many j hj
    have := le_card_sdiff (E j) (A j)
    change 900*B.card ≤ q at fewB
    unfold r
    omega
  choose! v inj goodV using fun j hj => samples r _ (sz j hj)
  have low : (links R).card < r*r := by
    have l : q ≤ 9*r := by unfold r; omega
    have l2 := Nat.mul_le_mul l l
    nlinarith only [cost,l2,show 1 ≤ r by unfold r; omega]
  obtain ⟨z,hz⟩ := avoid_few R G v inj low
  let x (i) := if i ∈ G then v i (z i) else y i
  refine ⟨x,fun i hi => if_neg hi,?_,?_,?_⟩
  · intro i hi
    rw [show x i = v i (z i) from if_pos hi]
    exact (mem_sdiff.mp (goodV i hi _)).1
  · intro i hi j hj ne
    rw [show x i = v i (z i) from if_pos hi,show x j = v j (z j) from if_pos hj]
    exact hz i hi j hj ne
  intro i hi j hj
  rw [show x i = y i from if_neg hi,show x j = v j (z j) from if_pos hj]
  exact fun m => (mem_sdiff.mp (goodV j hj _)).2
    (mem_biUnion.mpr ⟨i,mem_compl.mpr hi,m⟩)

lemma obstructed (hq : 100000 ≤ q) (size : Fintype.card I = q+1)
    (R : Ban I q) (cost : 100000*(links R).card ≤ q*q)
    (sym : ∀ i j, i ≠ j → ∀ a b, b ∈ R i j a → a ∈ R j i b)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 10)
    (d : I) (p : I → I) (pre : ∀ h, h ≠ d → ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (ok : Partial d p f)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    (rule : ∀ x, respects R univ x → f x ≠ d) : False := by
  obtain ⟨t,cert⟩ := heads p f
  have lim : av (fun x => flag (f x = d)) ≤ 1/100000 := by
    have e := bad_measure R univ (fun _ a => a) (fun _ _ => Function.injective_id)
    have r := mono (fun x => flag_le (show f x = d → ¬ respects R univ x from
      fun h hx => rule x hx h))
    apply (r.trans e).trans
    have c : 100000*((links R).card:ℝ) ≤ (q:ℝ)*q := by exact_mod_cast cost
    have pos : (0:ℝ) < q := by positivity
    unfold unit
    field_simp
    <;> linarith
  obtain ⟨h,hd,many⟩ := dominant hq size ok lim ind cert
  obtain ⟨nh,fewG,fewB⟩ := few_exceptions hq size cert h (pre h hd) many
  let S := stars p f
  let G := good S t h
  obtain ⟨b,safeCard⟩ := choose_safe S t h fewG
  have witness' (i : I) (a : Fin q) : ∃ v : X I q,
      i ≠ d → a ∉ directed S t h i → ∀ x, x h = b → own f x = (i,a) →
        ∃ j, j ≠ i ∧ j ≠ h ∧ x j = v j := by
    by_cases ne : i ≠ d ∧ a ∉ directed S t h i
    · obtain ⟨v,hv⟩ := partial_witness ok cert h b i a ne.1 ne.2
      exact ⟨v,fun _ _ => hv⟩
    exact ⟨fun _ => b,fun r u => (ne ⟨r,u⟩).elim⟩
  choose w pivotal using witness'
  let Q (i j) (a) := insert (w i a j) (R i j a)
  have light (i j) (ne : i ≠ j) (a) : (Q i j a).card ≤ 11 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (small _ _ ne a) 1)
  obtain ⟨y,yh,free,sep⟩ := bad_agents hq S t h b nh fewB Q light
  obtain ⟨x,agree,inside,dis,cross⟩ := combine_agents hq G fewB (safe S t h b) safeCard R Q
    cost light y
  have xb : x h = b := (agree h nh).trans yh
  have any (i) (hi : i ∉ G) (j) (ne : i ≠ j) (jh : j ≠ h) :
      x j ∉ Q i j (x i) := by
    by_cases hj : j ∈ G
    · exact cross i hi j hj
    rw [agree _ hi,agree _ hj]
    exact sep i hi j hj ne jh
  have both (i) (hi : i ∉ G) (j) (ne : i ≠ j) : x j ∉ R i j (x i) := by
    by_cases jh : j = h
    · subst j
      exact fun r => any h nh i ne.symm ne (mem_insert_of_mem (sym _ _ ne _ _ r))
    exact fun r => any i hi j ne jh (mem_insert_of_mem r)
  have proper : respects R univ x := by
    intro i _ j _ ne
    by_cases hi : i ∈ G
    · by_cases hj : j ∈ G
      · exact dis i hi j hj ne
      exact fun r => both j hj i ne.symm (sym _ _ ne _ _ r)
    exact both i hi j ne
  let i := f x
  have xi : own f x = (i,x i) := rfl
  by_cases gi : i ∈ G
  · obtain ⟨dir,ne⟩ := mem_filter.mp (inside _ gi)
    obtain ⟨l,head⟩ := (mem_filter.mp dir).2
    have eq := (cert _ l).2.2 _ xi
    rw [head,xb] at eq
    exact ne eq.symm
  have a : x i ∉ directed S t h i := by
    by_cases ih : i = h
    · intro m
      obtain ⟨l,e⟩ := (mem_filter.mp m).2
      exact (cert _ l).1 (e.trans ih.symm)
    rw [agree _ gi]
    exact free _ gi ih
  obtain ⟨j,ji,jh,eq⟩ := pivotal i (x i) (rule x proper) a x xb xi
  exact any i gi j ji.symm jh (mem_insert.mpr (Or.inl eq))

end
end MmsLarge
namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def liftR (R : Ban I q) : Ban (Option I) q
  | some i, some j => R i j
  | _, _ => fun _ => ∅

lemma liftcost (R : Ban I q) : (links (liftR R)).card ≤ (links R).card := by
  let g (e : L I q × L I q) : L (Option I) q × L (Option I) q :=
    ((some e.1.1,e.1.2),(some e.2.1,e.2.2))
  refine le_trans (card_le_card (t := (links R).image g) ?_) card_image_le
  rintro ⟨⟨i,a⟩,⟨j,b⟩⟩ e
  have ee := (mem_filter.mp e).2
  cases i <;> cases j <;> simp [liftR] at ee
  rename_i i j
  exact mem_image.mpr ⟨((i,a),(j,b)),mem_filter.mpr ⟨mem_univ _,ee⟩,rfl⟩

lemma partial_lift (hq : 100000 ≤ q) (size : Fintype.card I = q)
    (R : Ban I q) (cost : 100000*(links R).card ≤ q*q)
    (sym : ∀ i j, i ≠ j → ∀ a b, b ∈ R i j a → a ∈ R j i b)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 10)
    (p : I → I) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (bad : ∀ x y, respects R univ x → respects R univ y →
      own f x = own f y → ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j) : False := by
  let drop (x : X (Option I) q) (i) := x (some i)
  let F (x) := if respects R univ (drop x) then some (f (drop x)) else none
  have e : Fintype.card (Option I) = q+1 := by simp [size]
  apply obstructed hq e (liftR R) ((Nat.mul_le_mul_left _ (liftcost R)).trans cost)
    _ _ none (Option.map p) _ F
  · intro x y hx eq
    have g : F x = F y := (own_src eq).1
    have rx : respects R univ (drop x) := by
      by_contra no; exact hx (if_neg no)
    have ry : respects R univ (drop y) := by
      by_contra no; exact hx (g.trans (if_neg no))
    have fx : F x = some (f (drop x)) := if_pos rx
    have fy : F y = some (f (drop y)) := if_pos ry
    have a : f (drop x) = f (drop y) := Option.some.inj (fx.symm.trans (g.trans fy))
    have b : x (F x) = y (F y) := congrArg Prod.snd eq
    rw [fx,fy] at b
    obtain ⟨j,ne,np,r⟩ := bad _ _ rx ry (Prod.ext a b)
    rw [fx]
    exact ⟨some j,fun u => ne (Option.some.inj u),fun u => np (Option.some.inj u),r⟩
  · intro x a
    have r : drop (Function.update x none a) = drop x := by funext i; simp [drop]
    simp only [F,r]
  · intro x h
    have e : respects R univ (drop x) := fun i _ j _ ne =>
      h (some i) (mem_univ _) (some j) (mem_univ _) (fun g => ne (Option.some.inj g))
    simp [F,e]
  · intro i j
    cases i <;> cases j <;> simp [liftR]
    exact sym _ _
  · intro i j
    cases i <;> cases j <;> simp [liftR]
    exact small _ _
  · rintro (_|h) hd
    · exact (hd rfl).elim
    obtain ⟨i,ne,r⟩ := pre h
    exact ⟨some i,by simpa using ne,by simp [r]⟩

end
end MmsLarge

theorem mms_robust_protected_loss_collision (n : ℕ) (hn : 100000 ≤ n)
    (R : Fin n → Fin n → Fin n → Finset (Fin n))
    (sym : ∀ i j, i ≠ j → ∀ a b, b ∈ R i j a → a ∈ R j i b)
    (small : ∀ i j, i ≠ j → ∀ a, (R i j a).card ≤ 10)
    (cost : 100000*(Finset.univ.filter (fun e : (Fin n × Fin n) × (Fin n × Fin n) =>
      e.1.1 ≠ e.2.1 ∧ e.2.2 ∈ R e.1.1 e.2.1 e.1.2)).card ≤ n*n)
    (p : Fin n → Fin n) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : (Fin n → Fin n) → Fin n) :
    ∃ x y : Fin n → Fin n, (∀ i j, i ≠ j → x j ∉ R i j (x i)) ∧
      (∀ i j, i ≠ j → y j ∉ R i j (y i)) ∧
      ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
        ∀ j, j ≠ i → j ≠ p i → x j ≠ y j := by
  haveI : NeZero n := ⟨by omega⟩
  by_contra no
  apply MmsLarge.partial_lift hn (Fintype.card_fin _) R cost sym small p pre f
  intro x y hx hy e
  have ei : f x = f y := congrArg Prod.fst e
  have ex : x (f x) = y (f y) := congrArg Prod.snd e
  rw [←ei] at ex
  by_contra! bad
  exact no ⟨x,y,fun i j => hx i (Finset.mem_univ _) j (Finset.mem_univ _),
    fun i j => hy i (Finset.mem_univ _) j (Finset.mem_univ _),f x,rfl,ei.symm,ex,bad⟩
