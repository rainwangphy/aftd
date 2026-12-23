import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsMatchingRestrictedWordGap
import AFTD.Kb.GameTheoryEconomics.MmsRobustProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsLargeProtectedLossCollision
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.Matching

/-!
# mms_matching_protected_loss_collision

Topic: fair_division   Node: cda69c5e47d4

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign. Proposed combination of mms_matching_restricted_word_gap and mms_robust_protected_loss_collision to escape the small global pair budget.

For n at least two million, at n coordinates with n symbols each forbid a matching of coordinate-symbol pairs, represented in both orders, each joining two different coordinates. Suppose each coordinate has a preimage other than itself under a map p on coordinates. For every coloring of length-n words on n symbols by coordinate indices, some words x,y avoiding the forbidden pairs have the same color i, agree at i, and differ at every coordinate outside i and p(i).
-/

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000
namespace MmsLarge.Matching
noncomputable section
open Classical Finset

variable {I : Type} {q : ℕ} [Fintype I] [DecidableEq I] [NeZero q]
variable (M : Matching I q)

def away (i j : I) : Matching I q where
  rel u a v b := u ≠ i ∧ u ≠ j ∧ v ≠ i ∧ v ≠ j ∧ M.rel u a v b
  ne _ _ _ _ h := M.ne _ _ _ _ h.2.2.2.2
  rev _ _ _ _ h := ⟨h.2.2.1,h.2.2.2.1,h.1,h.2.1,M.rev _ _ _ _ h.2.2.2.2⟩
  uniq _ _ _ _ _ _ h k := M.uniq _ _ _ _ _ _ h.2.2.2.2 k.2.2.2.2

lemma away_agree (i j : I) (x y : X I q) (e : ∀ k, k ≠ i → k ≠ j → x k = y k)
    (h : M.free x) : (M.away i j).free y := by
  rintro u v ⟨ui,uj,vi,vj,w⟩
  apply h u v
  rw [e u ui uj,e v vi vj]
  exact w

lemma off (i j : I) (u : I) (hu : u = i ∨ u = j) (x : X I q) (a : Fin q) :
    (M.away i j).G (Function.update x u a) = (M.away i j).G x := by
  have e (k) (ki : k ≠ i) (kj : k ≠ j) : Function.update x u a k = x k :=
    Function.update_of_ne (fun r => hu.elim (fun t => ki (r.trans t)) (fun t => kj (r.trans t))) _ _
  apply congrArg flag
  apply propext
  constructor
  · rintro h b c ⟨bi,bj,ci,cj,w⟩
    exact h b c ⟨bi,bj,ci,cj,by rw [e _ bi bj,e _ ci cj]; exact w⟩
  rintro h b c ⟨bi,bj,ci,cj,w⟩
  rw [e _ bi bj,e _ ci cj] at w
  exact h b c ⟨bi,bj,ci,cj,w⟩

def cap := av M.G + 2/(q:ℝ)

def touch (l : L I q) (j : I) (x : X I q) :=
  (M.away j j).H l.1 (Function.update x l.1 l.2)

lemma touch_free (l : L I q) (j u : I) (hu : u = l.1 ∨ u = j) (x : X I q) (a : Fin q) :
    M.touch l j (Function.update x u a) = M.touch l j x := by
  rcases hu with rfl'|rfl
  · subst u
    simp only [touch,Function.update_idem]
  apply congrArg flag
  apply propext
  unfold incident
  apply exists_congr
  intro k
  by_cases kj : k = u
  · simp [away,kj]
  by_cases ki : k = l.1
  · simp only [ki,Function.update_self]
  simp only [Function.update_self,Function.update_of_ne ki,Function.update_of_ne kj]

lemma touch_cost (l : L I q) (j : I) :
    av (M.touch l j) ≤ 1/(q:ℝ) := (M.away j j).hit_given _ _

lemma fixed_hit (l k : L I q) (x : X I q) (diff : l.1 ≠ k.1)
    (lx : l.2 = x l.1) (kx : k.2 = x k.1) (ok : ¬ M.rel l.1 l.2 k.1 k.2) :
    M.H l.1 x ≤ M.touch l k.1 x := by
  apply flag_le
  rintro ⟨v,h⟩
  have vk : v ≠ k.1 := by
    rintro e
    rw [e,←kx,←lx] at h
    exact ok h
  rw [lx,Function.update_eq_self]
  exact ⟨v,diff,diff,vk,vk,h⟩

lemma away_fails (i j : I) (x : X I q) :
    (M.away i j).G x ≤ M.G x + M.H i x + M.H j x := by
  have e : (M.away i j).G x - (M.away j j).G x ≤ M.H i x := by
    have h := ((M.away j j).remove i x).2
    have hij : ((M.away j j).A i x) = (M.away i j).G x := by
      apply congrArg flag
      apply propext
      constructor
      · rintro a u v ⟨ui,uj,vi,vj,w⟩
        exact a _ _ ui vi ⟨uj,uj,vj,vj,w⟩
      rintro a u v ui vi ⟨uj,_,vj,_,w⟩
      exact a _ _ ⟨ui,uj,vi,vj,w⟩
    rw [hij] at h
    exact h.trans (flag_le (fun ⟨k,g⟩ => ⟨k,g.2.2.2.2⟩))
  have hi : (M.away j j).G x = M.A j x := by
    apply congrArg flag
    apply propext
    constructor
    · exact fun h u v uv vv w => h u v ⟨uv,uv,vv,vv,w⟩
    rintro h u v ⟨uv,_,vv,_,w⟩
    exact h u v uv vv w
  rw [hi] at e
  linarith only [e,(M.remove j x).2]

lemma away_cost (i j : I) : av (M.away i j).G ≤ M.cap := by
  have r := mono (M.away_fails i j)
  rw [plus,plus] at r
  unfold cap
  rw [show 2/(q:ℝ) = 1/(q:ℝ) + 1/(q:ℝ) by ring,←add_assoc]
  exact r.trans (add_le_add (add_le_add le_rfl (M.hit_all i)) (M.hit_all j))

lemma relative_weak (hq : 100000 ≤ q) (size : Fintype.card I ≤ q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d → M.free x)
    {l : L I q} (weak : l ∉ stars p f) (ne : l.1 ≠ d) : mass f l ≤ 99/100 * (M.cap * unit q) := by
  have nq : (0:ℝ) < q := by positivity
  have pos := (M.alpha hq size).1
  have pc : 0 ≤ M.cap := by unfold cap; exact add_nonneg (by linarith) (by positivity)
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
  let N := M.away l.1 (p l.1)
  have v (x) (hx : g x ≠ 0) : N.free x := by
    obtain ⟨y,hy,eq⟩ := (show R x from flag_ne hx)
    exact M.away_agree _ _ y x eq (valid _ (fun h => ne ((own_src hy).1.symm.trans h)))
  have small := (N.relative g hq size (fun _ => flag_bit _) v h1 h2).trans
    (mul_le_mul_of_nonneg_left (M.away_cost l.1 (p l.1)) (by norm_num))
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
  <;> nlinarith only [small]

def paid (t : L I q → L I q) (l : L I q) (x : X I q) :=
  flag (active t l x) * M.G x

lemma pay_bound (t : L I q → L I q) (l : L I q) (ne : (t l).1 ≠ l.1) :
    av (M.paid t l) ≤ M.cap * unit q := by
  let N := M.away l.1 (t l).1
  have r := independent_event t l ne N.G (M.off _ _)
  have b (x) : M.paid t l x ≤ flag (active t l x) * N.G x :=
    mul_le_mul_of_nonneg_left (flag_le (M.away_agree _ _ x x (fun _ _ _ => rfl))) (flag_nonneg _)
  rw [mul_comm]
  exact (mono b).trans (r.le.trans
    (mul_le_mul_of_nonneg_left (M.away_cost _ _) (by unfold unit; positivity)))

lemma paid_mass {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (h : Points p f l (t l)) (valid : ∀ x, own f x = l → M.free x) :
    mass f l ≤ M.cap * unit q := by
  refine le_trans ?_ (M.pay_bound t l h.1)
  apply mono
  intro x
  by_cases e : own f x = l
  · simp [paid,flag,e,capture h x e,G,valid x e]
  rw [show flag (own f x = l) = 0 from if_neg e]
  exact mul_nonneg (flag_nonneg _) (flag_nonneg _)

def rivalV (S : Finset (L I q)) (t : L I q → L I q) (l : L I q) (x : X I q) :=
  flag (rival S t l x) * M.G x

lemma rival_off (S : Finset (L I q)) (t : L I q → L I q) (l : L I q)
    (i : I) (hi : i = l.1 ∨ i = (t l).1) (x : X I q) (b : Fin q) :
    flag (rival S t l (Function.update x i b)) = flag (rival S t l x) := by
  apply congrArg flag
  apply propext
  unfold rival
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  apply and_congr_right
  intro sep
  have nd : misses t d i := hi.elim (fun h => h.symm ▸ sep.1) (fun h => h.symm ▸ sep.2)
  unfold active
  rw [Function.update_of_ne nd.1.symm,Function.update_of_ne nd.2.symm]

lemma discount {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (S : Finset (L I q)) (h : Points p f l (t l))
    (valid : ∀ x, own f x = l → M.free x) :
    mass f l * av (M.rivalV S t l) ≤
      av (fun x => flag (active t l x) * flag (rival S t l x) * M.G x) +
        unit q * (2/(q:ℝ)) := by
  have un : 0 ≤ unit q := by unfold unit; positivity
  by_cases ex : ∃ x, own f x = l
  case neg =>
    push Not at ex
    rw [show mass f l = 0 by simp [mass,flag,ex,zero],zero_mul]
    exact add_nonneg (nn fun x => mul_nonneg
      (mul_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _))
      (mul_nonneg un (by positivity))
  obtain ⟨w,hw⟩ := ex
  have ok : ¬ M.rel l.1 l.2 (t l).1 (t l).2 := by
    obtain ⟨e,g⟩ := capture h w hw
    rw [e,g]
    exact valid w hw _ _
  let N := M.away l.1 (t l).1
  let r (x) := flag (rival S t l x)
  let a (x) := flag (active t l x)
  let B := M.touch l (t l).1
  let C := M.touch (t l) l.1
  have c1 := independent_event t l h.1 (fun x => r x * N.G x) (by
    intro i hi x b
    exact congrArg₂ (· * ·) (rival_off S t l i hi x b) (M.off _ _ i hi x b))
  have c2 := independent_event t l h.1 B (M.touch_free _ _)
  have c3 := independent_event t l h.1 C (fun i hi => M.touch_free _ _ i hi.symm)
  have e (x) : a x * (r x * N.G x) ≤ a x * r x * M.G x + a x * B x + a x * C x := by
    by_cases ax : active t l x
    case neg => simp only [a,show flag _ = 0 from if_neg ax,zero_mul,add_zero,le_refl]
    have one : a x = 1 := if_pos ax
    rw [one,one_mul,one_mul,one_mul,one_mul]
    rcases (show r x = 0 ∨ r x = 1 from flag_bit _) with u|u
    · rw [u,zero_mul,zero_mul,zero_add]
      exact add_nonneg (flag_nonneg _) (flag_nonneg _)
    rw [u,one_mul,one_mul]
    have c := M.fixed_hit l (t l) x h.1.symm ax.1 ax.2 ok
    have d := M.fixed_hit (t l) l x h.1 ax.2 ax.1 (fun v => ok (M.rev _ _ _ _ v))
    exact (M.away_fails _ _ _).trans (add_le_add (add_le_add le_rfl c) d)
  have le := mono e
  rw [plus,plus,c1,c2,c3] at le
  have up : av (M.rivalV S t l) ≤ av (fun x => r x * N.G x) :=
    mono fun x => mul_le_mul_of_nonneg_left
      (flag_le (M.away_agree _ _ x x (fun _ _ _ => rfl))) (flag_nonneg _)
  refine (mul_le_mul (star_mass h) up
    (nn fun _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)) un).trans ?_
  refine le.trans ?_
  rw [add_assoc,←mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (show av B + av C ≤ 2/(q:ℝ) by
    unfold B C
    rw [show 2/(q:ℝ) = 1/(q:ℝ) + 1/(q:ℝ) by ring]
    exact add_le_add (M.touch_cost _ _) (M.touch_cost _ _)) un)

def realSet (d : I) (q : ℕ) : Finset (L I q) := (univ.erase d) ×ˢ univ
def live (d : I) (p : I → I) (f : Loss I q) :=
  (realSet d q).filter fun l => l ∈ stars p f

lemma real_mem {d : I} {l : L I q} : l ∈ realSet d q ↔ l.1 ≠ d := by
  simp [realSet]

lemma live_sub (d : I) (p : I → I) (f : Loss I q) : live d p f ⊆ stars p f :=
  fun _ h => (mem_filter.mp h).2

lemma budget (hq : 2000000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d ↔ M.free x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    M.cap - 200/(q:ℝ) ≤ total f (live d p f) ∧
    ((live d p f).card:ℝ)*(M.cap * unit q) - total f (live d p f) ≤ 2/(q:ℝ) ∧
    ((live d p f).card:ℝ)*unit q ≤ 1 := by
  let S := live d p f
  let W := (realSet d q).filter fun l => l ∉ stars p f
  have size' : (realSet d q).card = q*q := by
    simp [realSet,card_erase_of_mem,size]
  have cs : S.card + W.card = q*q :=
    (card_filter_add_card_filter_not _).trans size'
  have ss : total f S + total f W = av M.G := by
    unfold total S W live
    rw [sum_filter_add_sum_filter_not]
    unfold mass
    rw [←distribute (realSet d q) (fun x l => flag (own f x = l))]
    apply cong
    intro x
    simp only [flag_eq,sum_ite_eq,real_mem,own]
    by_cases hx : M.free x
    · rw [if_pos ((valid x).mpr hx),show M.G x = 1 from if_pos hx]
    rw [if_neg (mt (valid x).mp hx),show M.G x = 0 from if_neg hx]
  have pq : (0:ℝ) < q := by positivity
  have e : (S.card:ℝ)*unit q + (W.card:ℝ)*unit q = 1 := by
    rw [←add_mul,←Nat.cast_add,cs,Nat.cast_mul]
    unfold unit
    field_simp
  have r : (S.card:ℝ)*(M.cap * unit q) + (W.card:ℝ)*(M.cap * unit q) = M.cap := by
    linear_combination M.cap * e
  have a : total f S ≤ (S.card:ℝ)*(M.cap * unit q) := by
    rw [←nsmul_eq_mul,←sum_const]
    apply sum_le_sum
    intro l hl
    have ne := real_mem.mp (mem_filter.mp hl).1
    exact M.paid_mass (cert l (mem_filter.mp hl).2) fun x hx =>
      (valid x).mp (fun k => ne ((own_src hx).1.symm.trans k))
  have b : total f W ≤ (W.card:ℝ)*(99/100 * (M.cap * unit q)) := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun l hl => M.relative_weak (by omega) size.le ok
      (fun x => (valid x).mp) (mem_filter.mp hl).2 (real_mem.mp (mem_filter.mp hl).1)
  have bg : 0 ≤ total f W := sum_nonneg fun _ _ => mpos _ _
  have bw : 0 ≤ (W.card:ℝ)*unit q := by unfold unit; positivity
  have diff : M.cap = av M.G + 2/(q:ℝ) := rfl
  change M.cap - 200/(q:ℝ) ≤ total f S ∧
    (S.card:ℝ)*(M.cap * unit q) - total f S ≤ 2/(q:ℝ) ∧ (S.card:ℝ)*unit q ≤ 1
  rw [div_eq_mul_inv] at diff
  simp only [div_eq_mul_inv]
  refine ⟨?_,?_,by linarith only [e,bw]⟩ <;>
    linarith only [ss,r,a,b,bg,diff]

lemma discounted {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l))
    (valid : ∀ l ∈ S, ∀ x, own f x = l → M.free x)
    (excess : (S.card:ℝ)*(M.cap * unit q) - total f S ≤ 2/(q:ℝ))
    (cnt : (S.card:ℝ)*unit q ≤ 1) :
    ∑ l ∈ S, mass f l * av (M.rivalV S t l) ≤ 6/(q:ℝ) := by
  have e (x : X I q) :
      ∑ l ∈ S, flag (active t l x) * flag (rival S t l x) * M.G x ≤
        2 * (∑ l ∈ S, M.paid t l x - ∑ l ∈ S, flag (own f x = l)) := by
    by_cases v : M.free x
    · simpa only [paid,show M.G x = 1 from if_pos v,mul_one] using star_excess cert x
    have z : ∑ l ∈ S, flag (own f x = l) = 0 :=
      sum_eq_zero fun l hl => if_neg (fun a => v (valid l hl x a))
    simp only [z,paid,show M.G x = 0 from if_neg v,mul_zero,sum_const_zero,sub_zero,le_refl]
  have b := mono e
  rw [distribute,scale,minus,distribute,distribute] at b
  have up := sum_le_sum (s := S) fun l hl => M.pay_bound t l (cert l hl).1
  rw [sum_const,nsmul_eq_mul] at up
  have h := sum_le_sum (s := S) fun l hl => M.discount S (cert l hl) (valid l hl)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  refine h.trans ?_
  have u := mul_le_mul_of_nonneg_right cnt (show 0 ≤ 2/(q:ℝ) by positivity)
  unfold total mass at excess
  simp only [div_eq_mul_inv] at u excess ⊢
  linarith only [b,up,excess,u]

lemma lower_valid {p : I → I} {f : Loss I q} {S : Finset (L I q)}
    {t : L I q → L I q} (cert : ∀ l ∈ S, Points p f l (t l))
    (valid : ∀ l ∈ S, ∀ x, own f x = l → M.free x) (l : L I q) :
    total f S ≤ av (M.rivalV S t l) + 2/(q:ℝ) +
        load f S (fun d => (t d).1) l.1 + load f S (fun d => (t d).1) (t l).1 := by
  have r :
      (∑ d ∈ S, mass f d * flag (apart t l d)) ≤ av (M.rivalV S t l) := by
    simp only [mass,←right,←distribute]
    apply mono
    intro x
    simp only [flag_eq,ite_mul,one_mul,zero_mul,sum_ite_eq]
    by_cases h : own f x ∈ S
    · rw [if_pos h]
      rw [rivalV,show M.G x = 1 from if_pos (valid _ h x rfl),mul_one]
      exact flag_le fun e => ⟨_,h,e,capture (cert _ h) x rfl⟩
    rw [if_neg h]
    exact mul_nonneg (flag_nonneg _) (flag_nonneg _)
  have a (d : L I q) :
      1 ≤ flag (apart t l d) + (flag (d.1=l.1) + flag (d.1=(t l).1)) +
        flag ((t d).1=l.1) + flag ((t d).1=(t l).1) := by
    by_cases h : apart t l d
    · rw [show flag (apart t l d) = 1 from if_pos h]
      linarith only [flag_nonneg (d.1=l.1),flag_nonneg (d.1=(t l).1),
        flag_nonneg ((t d).1=l.1),flag_nonneg ((t d).1=(t l).1)]
    have b : d.1=l.1 ∨ d.1=(t l).1 ∨ (t d).1=l.1 ∨ (t d).1=(t l).1 := by
      unfold apart misses at h
      tauto
    rcases b with b|b|b|b <;>
      linarith only [show flag _ = 1 from if_pos b,flag_nonneg (apart t l d),
        flag_nonneg (d.1=l.1),flag_nonneg (d.1=(t l).1),
        flag_nonneg ((t d).1=l.1),flag_nonneg ((t d).1=(t l).1)]
  have le := sum_le_sum (s := S) fun d _ => mul_le_mul_of_nonneg_left (a d) (mpos f d)
  simp only [mul_one,mul_add,sum_add_distrib] at le
  have b := source_limit cert l.1
  have c := source_limit cert (t l).1
  simp only [total,load,div_eq_mul_inv] at b c ⊢
  linarith only [r,le,b,c]

lemma focus (hq : 2000000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {d : I} (ok : Partial d p f)
    (valid : ∀ x, f x ≠ d ↔ M.free x)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    ∃ i : I, i ≠ d ∧ 1999 * (q*q) ≤ 2000*((stars p f).filter (fun l => (t l).1 = i)).card := by
  haveI : Nonempty I := ⟨d⟩
  let S := live d p f
  let P := total f S
  let g (l : L I q) := (t l).1
  let D := load f S g
  have sub : S ⊆ stars p f := live_sub _ _ _
  have cert' : ∀ l ∈ S, Points p f l (t l) := fun l hl => cert _ (sub hl)
  have vf (l) (hl : l ∈ S) (x) (e : own f x = l) : M.free x :=
    (valid x).mp (fun h => real_mem.mp (mem_filter.mp hl).1 ((own_src e).1.symm.trans h))
  obtain ⟨h,_,Max⟩ := exists_max_image (univ : Finset I) D univ_nonempty
  have lower (l : L I q) :
      mass f l * P ≤ mass f l * av (M.rivalV S t l) +
        mass f l * (2/(q:ℝ)) + mass f l * D l.1 + mass f l * D h := by
    simp only [←mul_add]
    exact mul_le_mul_of_nonneg_left ((M.lower_valid cert' vf l).trans
      (add_le_add le_rfl (Max (t l).1 (mem_univ _)))) (mpos _ _)
  have a := sum_le_sum (s := S) fun l _ => lower l
  simp only [sum_add_distrib,←sum_mul] at a
  have b : ∑ l ∈ S, mass f l * D l.1 ≤ 1/(q:ℝ)*P := inbound f S g (source_limit cert')
  obtain ⟨low,excess,cnt⟩ := M.budget hq size ok valid cert
  have c := M.discounted cert' vf excess cnt
  have r : P*P ≤ 6/(q:ℝ)+P*(2/(q:ℝ)) + 1/(q:ℝ)*P + P*D h := by
    simpa only [P,total] using a.trans (add_le_add (add_le_add (add_le_add c le_rfl) b) le_rfl)
  have big : (2000000:ℝ) ≤ q := by exact_mod_cast hq
  have pq : (0:ℝ) < q := by positivity
  have ca : 499/1000 ≤ M.cap := (M.alpha (by omega) size.le).1.trans
    (le_add_of_nonneg_right (by positivity))
  have high : (1:ℝ)/3 ≤ P := by
    apply le_trans _ low
    have z : 200/(q:ℝ) ≤ 1/1000 := by field_simp; linarith
    linarith only [ca,z]
  have dense : M.cap-221/(q:ℝ) ≤ D h := by
    apply le_of_mul_le_mul_left _ (show 0 < P by linarith)
    have l1 := mul_le_mul_of_nonneg_left low (show 0 ≤ P by linarith)
    have l2 := mul_le_mul_of_nonneg_right high (show 0 ≤ 1/(q:ℝ) by positivity)
    change M.cap-200/(q:ℝ) ≤ P at low
    change P * (M.cap-200/(q:ℝ)) ≤ P*P at l1
    simp only [div_eq_mul_inv] at r l1 l2 ⊢
    linarith only [r,l1,l2]
  have mass_bound : 1999/2000 * M.cap ≤ D h := by
    apply le_trans _ dense
    have z : 221/(q:ℝ) ≤ 221/2000000 := by field_simp; linarith
    linarith only [ca,z]
  refine ⟨h,?_,?_⟩
  · intro e
    subst h
    have up : D d ≤ load f (stars p f) g d :=
      sum_le_sum_of_subset_of_nonneg sub fun l _ _ => mul_nonneg (mpos _ _) (flag_nonneg _)
    have z : load f (stars p f) g d = 0 := zero_target (by omega) ind cert
    linarith only [up,z,ca,mass_bound]
  have est : D h ≤ ((S.filter fun l => g l = h).card:ℝ) * (M.cap * unit q) := by
    simp only [D,load,flag,mul_ite,mul_one,mul_zero,←sum_filter]
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_le_sum fun l hl => M.paid_mass (cert' _ (mem_filter.mp hl).1) (vf _ (mem_filter.mp hl).1)
  have bound : (1999:ℝ)/2000 ≤ ((S.filter fun l => g l = h).card:ℝ) * unit q := by
    apply le_of_mul_le_mul_right _ (show 0 < M.cap by linarith)
    exact mass_bound.trans (est.trans_eq (by ring))
  unfold unit at bound
  field_simp at bound
  have count : (1999:ℝ)*((q:ℝ)*q) ≤ 2000*((S.filter fun l => g l = h).card:ℝ) := by
    linarith only [bound]
  exact le_trans (show 1999*(q*q) ≤ 2000*(S.filter fun l => g l = h).card by exact_mod_cast count)
    (Nat.mul_le_mul_left 2000 (card_le_card (filter_subset_filter _ sub)))

def pool (l : L I q) := insert l (univ.filter fun k : L I q => M.rel l.1 l.2 k.1 k.2)

lemma pool_size (l : L I q) : (M.pool l).card ≤ 2 := by
  have one : (univ.filter fun k : L I q => M.rel l.1 l.2 k.1 k.2).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    have e := M.uniq _ _ _ _ _ _ (mem_filter.mp hu).2 (mem_filter.mp hv).2
    exact Prod.ext e.1 e.2
  exact (card_insert_le _ _).trans (Nat.add_le_add_right one 1)

lemma pool_eq {l k : L I q} (r : M.rel l.1 l.2 k.1 k.2) : M.pool l = M.pool k := by
  ext x
  simp only [pool,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro (rfl|h)
    · exact Or.inr (M.rev _ _ _ _ r)
    have e := M.uniq _ _ _ _ _ _ h r
    exact Or.inl (Prod.ext e.1 e.2)
  rintro (rfl|h)
  · exact Or.inr r
  have e := M.uniq _ _ _ _ _ _ h (M.rev _ _ _ _ r)
  exact Or.inl (Prod.ext e.1 e.2)

lemma select_pairs (G : Finset I) (A : I → Finset (Fin q))
    (many : ∀ i ∈ G, 2 ≤ (A i).card) :
    ∃ z : X I q, (∀ i ∈ G, z i ∈ A i) ∧
      ∀ i ∈ G, ∀ j ∈ G, ¬ M.rel i (z i) j (z j) := by
  let T (i : ↥G) := (A i).image fun a => M.pool (i.val,a)
  choose v inj goodV using fun i : ↥G => samples 2 (A i) (many i i.property)
  let enc (x : ↥G × Fin 2) : L I q := (x.1.val,v x.1 x.2)
  have hi : Function.Injective enc := by
    rintro ⟨i,a⟩ ⟨j,b⟩ e
    obtain ⟨u,w⟩ := Prod.mk.inj e
    have h : i = j := Subtype.ext u
    subst j
    exact Prod.ext rfl (inj i w)
  have hall (s : Finset ↥G) : s.card ≤ (s.biUnion T).card := by
    have incl : ((s ×ˢ (univ : Finset (Fin 2))).image enc) ⊆ (s.biUnion T).biUnion id := by
      intro l hl
      obtain ⟨⟨i,a⟩,h,rfl⟩ := mem_image.mp hl
      exact mem_biUnion.mpr ⟨M.pool (enc (i,a)),mem_biUnion.mpr
        ⟨i,(mem_product.mp h).1,mem_image.mpr ⟨v i a,goodV i a,rfl⟩⟩,mem_insert_self _ _⟩
    have b := (card_le_card incl).trans card_biUnion_le
    have two (P) (hP : P ∈ s.biUnion T) : (id P).card ≤ 2 := by
      obtain ⟨i,_,m⟩ := mem_biUnion.mp hP
      obtain ⟨a,_,rfl⟩ := mem_image.mp m
      exact M.pool_size _
    have c := b.trans (sum_le_sum two)
    rw [card_image_of_injective _ hi,card_product,card_univ,Fintype.card_fin,sum_const,
      smul_eq_mul] at c
    omega
  obtain ⟨g,hg,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  choose a ha eq using fun i => mem_image.mp (mem i)
  let z (i : I) := if h : i ∈ G then a ⟨i,h⟩ else (0 : Fin q)
  have h (i) (hi : i ∈ G) : z i = a ⟨i,hi⟩ := dif_pos hi
  refine ⟨z,fun i hi => (h i hi).symm ▸ ha ⟨i,hi⟩,?_⟩
  intro i u j w r
  have e : M.pool (i,z i) = M.pool (j,z j) := M.pool_eq r
  rw [h i u,h j w] at e
  have gEq : g ⟨i,u⟩ = g ⟨j,w⟩ := (eq ⟨i,u⟩).symm.trans (e.trans (eq ⟨j,w⟩))
  exact M.ne _ _ _ _ r (congrArg Subtype.val (hg gEq))


def bans : Ban I q := fun i j a => univ.filter fun b => M.rel i a j b

lemma ban_mem {i j : I} {a b : Fin q} : b ∈ M.bans i j a ↔ M.rel i a j b := by
  simp [bans]

lemma ban_avoid (x : X I q) : respects M.bans univ x ↔ M.free x := by
  constructor
  · intro h i j r
    exact h i (mem_univ _) j (mem_univ _) (M.ne _ _ _ _ r) ((M.ban_mem).mpr r)
  intro h i _ j _ _ u
  exact h i j (M.ban_mem.mp u)

lemma assemble (hq : 100000 ≤ q) (G : Finset I) (fewB : 900*(Gᶜ).card ≤ q)
    (A : I → Finset (Fin q)) (many : ∀ i ∈ G, q ≤ 4*(A i).card)
    (Q : Ban I q)
    (small : ∀ i j, i ≠ j → ∀ a, (Q i j a).card ≤ 11)
    (y : X I q) :
    ∃ x : X I q, (∀ i ∉ G, x i = y i) ∧ (∀ i ∈ G, x i ∈ A i) ∧
      respects M.bans G x ∧ ∀ i ∉ G, ∀ j ∈ G, x j ∉ Q i j (x i) := by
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
  obtain ⟨z,hz,avoid⟩ := M.select_pairs G (fun j => A j \ E j)
    (fun j hj => le_trans (show 2 ≤ r by unfold r; omega) (sz j hj))
  let x (i) := if i ∈ G then z i else y i
  refine ⟨x,fun i hi => if_neg hi,?_,?_,?_⟩
  · intro i hi
    rw [show x i = z i from if_pos hi]
    exact (mem_sdiff.mp (hz i hi)).1
  · intro i hi j hj ne
    rw [show x i = z i from if_pos hi,show x j = z j from if_pos hj]
    exact fun m => avoid i hi j hj (M.ban_mem.mp m)
  intro i hi j hj
  rw [show x i = y i from if_neg hi,show x j = z j from if_pos hj]
  exact fun m => (mem_sdiff.mp (hz j hj)).2
    (mem_biUnion.mpr ⟨i,mem_compl.mpr hi,m⟩)

lemma obstructed (hq : 2000000 ≤ q) (size : Fintype.card I = q+1)
    (d : I) (p : I → I) (pre : ∀ h, h ≠ d → ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (ok : Partial d p f)
    (ind : ∀ x a, f (Function.update x d a) = f x)
    (valid : ∀ x, f x ≠ d ↔ M.free x) : False := by
  let R := M.bans
  have sym (i j : I) (_ : i ≠ j) (a b : Fin q) (m : b ∈ R i j a) : a ∈ R j i b :=
    M.ban_mem.mpr (M.rev _ _ _ _ (M.ban_mem.mp m))
  have small (i j : I) (_ : i ≠ j) (a : Fin q) : (R i j a).card ≤ 10 := by
    apply le_trans _ (show 1 ≤ 10 by decide)
    exact card_le_one.mpr fun b hb c hc =>
      (M.uniq _ _ _ _ _ _ (M.ban_mem.mp hb) (M.ban_mem.mp hc)).2
  have rule (x) (r : respects R univ x) : f x ≠ d := (valid x).mpr ((M.ban_avoid x).mp r)
  obtain ⟨t,cert⟩ := heads p f
  obtain ⟨h,hd,many⟩ := M.focus hq size ok valid ind cert
  obtain ⟨nh,fewG,fewB⟩ := few_exceptions (by omega) size cert h (pre h hd) many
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
  obtain ⟨y,yh,free,sep⟩ := bad_agents (by omega) S t h b nh fewB Q light
  obtain ⟨x,agree,inside,dis,cross⟩ := M.assemble (by omega) G fewB (safe S t h b) safeCard Q light y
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


lemma collision (hq : 2000000 ≤ q) (size : Fintype.card I = q)
    (p : I → I) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : Loss I q) (bad : ∀ x y, M.free x → M.free y →
      own f x = own f y → ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j) : False := by
  let drop (x : X (Option I) q) (i) := x (some i)
  let F (x) := if M.free (drop x) then some (f (drop x)) else none
  have e : Fintype.card (Option I) = q+1 := by simp [size]
  let N : Matching (Option I) q := {
    rel := fun u a v b => ∃ i j, u = some i ∧ v = some j ∧ M.rel i a j b
    ne := by
      rintro _ _ _ _ ⟨i,j,rfl,rfl,h⟩ eq
      exact M.ne _ _ _ _ h (Option.some.inj eq)
    rev := by
      rintro _ _ _ _ ⟨i,j,rfl,rfl,h⟩
      exact ⟨_,_,rfl,rfl,M.rev _ _ _ _ h⟩
    uniq := by
      rintro _ a _ b _ c ⟨i,j,rfl,rfl,h⟩ ⟨k,l,e,rfl,w⟩
      have eq := Option.some.inj e
      subst k
      obtain ⟨u,v⟩ := M.uniq _ _ _ _ _ _ h w
      exact ⟨congrArg some u,v⟩
  }
  apply N.obstructed hq e none (Option.map p) _ F
  · intro x y hx eq
    have g : F x = F y := (own_src eq).1
    have rx : M.free (drop x) := by
      by_contra no; exact hx (if_neg no)
    have ry : M.free (drop y) := by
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
  · intro x
    have eq : M.free (drop x) ↔ N.free x := by
      constructor
      · rintro h _ _ ⟨i,j,rfl,rfl,u⟩
        exact h i j u
      intro h i j u
      exact h (some i) (some j) ⟨_,_,rfl,rfl,u⟩
    simp [F,eq]
  · rintro (_|h) hd
    · exact (hd rfl).elim
    obtain ⟨i,ne,r⟩ := pre h
    exact ⟨some i,by simpa using ne,by simp [r]⟩

end
end MmsLarge.Matching

theorem mms_matching_protected_loss_collision (n : ℕ) (hn : 2000000 ≤ n)
    (R : Finset ((Fin n × Fin n) × (Fin n × Fin n)))
    (sep : ∀ e ∈ R, e.1.1 ≠ e.2.1)
    (sym : ∀ e ∈ R, (e.2,e.1) ∈ R)
    (unique : ∀ l k h, (l,k) ∈ R → (l,h) ∈ R → k = h)
    (p : Fin n → Fin n) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : (Fin n → Fin n) → Fin n) :
    ∃ x y : Fin n → Fin n, (∀ i j, ((i,x i),(j,x j)) ∉ R) ∧
      (∀ i j, ((i,y i),(j,y j)) ∉ R) ∧
      ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
        ∀ j, j ≠ i → j ≠ p i → x j ≠ y j := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  let M : MmsLarge.Matching (Fin n) n := {
    rel := fun i a j b => ((i,a),(j,b)) ∈ R
    ne := fun i a j b h => sep ((i,a),(j,b)) h
    rev := fun i a j b h => sym ((i,a),(j,b)) h
    uniq := fun i a j b k c h t => Prod.mk.inj (unique (i,a) (j,b) (k,c) h t)
  }
  by_contra no
  apply M.collision hn (Fintype.card_fin _) p pre f
  intro x y hx hy e
  have ei : f x = f y := congrArg Prod.fst e
  have ex : x (f x) = y (f y) := congrArg Prod.snd e
  rw [←ei] at ex
  by_contra! bad
  exact no ⟨x,y,hx,hy,f x,rfl,ei.symm,ex,bad⟩
