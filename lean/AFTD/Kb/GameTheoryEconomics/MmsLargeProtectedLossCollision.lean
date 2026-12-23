import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsIntersectingWordGap
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_large_protected_loss_collision

Topic: fair_division   Node: ef00cb24563d

Provenance: helper lemma. OP-4106, subadditive_half_mms campaign, session 3. Derived here for the protected loss reduction. Compare arXiv:2612.31277 §4, arXiv:2502.05141 on unequal partition sizes, arXiv:2506.20317 Theorem 11 on goods of interest to at most two agents. For related direct product stability see arXiv:1904.02595.

Let q be at least 6000, and p a map on q+1 coordinates such that each coordinate has a preimage different from itself. For any coloring f of words of length q+1 over a q-letter alphabet by their coordinate indices, some two words x,y of the same color i agree in coordinate i yet differ in every coordinate outside i and p(i). There is no restriction on their entries at p(i).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 30000
namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

abbrev L (I : Type) (q : ℕ) := I × Fin q
abbrev X (I : Type) (q : ℕ) := I → Fin q
abbrev Loss (I : Type) (q : ℕ) := X I q → I
def own (f : Loss I q) (x : X I q) : L I q := (f x, x (f x))
def mass (f : Loss I q) (l : L I q) := av fun x => flag (own f x = l)
def unit (q : ℕ) : ℝ := 1/(q:ℝ)^2

lemma own_src {f : Loss I q} {x : X I q} {l : L I q} (h : own f x = l) :
    f x = l.1 ∧ x l.1 = l.2 := by rw [←h]; exact ⟨rfl,rfl⟩

def Compatible (p : I → I) (f : Loss I q) : Prop :=
  ∀ x y, own f x = own f y → ∃ j, j ≠ f x ∧ j ≠ p (f x) ∧ x j = y j

def Points (p : I → I) (f : Loss I q) (l d : L I q) : Prop :=
  d.1 ≠ l.1 ∧ d.1 ≠ p l.1 ∧ ∀ x, own f x = l → x d.1 = d.2

def stars (p : I → I) (f : Loss I q) := univ.filter fun l => ∃ d, Points p f l d

lemma heads (p : I → I) (f : Loss I q) :
    ∃ t : L I q → L I q, ∀ l ∈ stars p f, Points p f l (t l) := by
  have h (l : L I q) : ∃ d, l ∈ stars p f → Points p f l d := by
    by_cases e : l ∈ stars p f
    · obtain ⟨d,hd⟩ := (mem_filter.mp e).2
      exact ⟨d,fun _ => hd⟩
    exact ⟨l,fun r => False.elim (e r)⟩
  choose t ht using h
  exact ⟨t,ht⟩

lemma mpos (f : Loss I q) (l : L I q) : 0 ≤ mass f l := nn fun _ => flag_nonneg _

lemma msum (f : Loss I q) : ∑ l, mass f l = 1 := by
  unfold mass
  rw [←distribute univ (fun x l => flag (own f x = l))]
  simp [flag_eq,const]

lemma fixed (i : I) (a : Fin q) (g : X I q → ℝ)
    (ig : ∀ x b, g (Function.update x i b) = g x) :
    av (fun x => flag (a=x i) * g x) = 1/(q:ℝ) * av g := by
  rw [refresh i]
  simp only [Function.update_self,ig,right,atom,Fintype.card_fin,scale]

lemma weak_mass (hq : 100 ≤ q) (size : Fintype.card I ≤ q+1)
    {p : I → I} {f : Loss I q} (ok : Compatible p f)
    {l : L I q} (weak : l ∉ stars p f) : mass f l ≤ 19/20 * unit q := by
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
    obtain ⟨j,ne,np,eq⟩ := ok a b (ha.trans hb.symm)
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

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def active (t : L I q → L I q) (l : L I q) (x : X I q) :=
  l.2 = x l.1 ∧ (t l).2 = x (t l).1

def misses (t : L I q → L I q) (l : L I q) (i : I) :=
  i ≠ l.1 ∧ i ≠ (t l).1

def apart (t : L I q → L I q) (l d : L I q) :=
  misses t d l.1 ∧ misses t d (t l).1

def rival (S : Finset (L I q)) (t : L I q → L I q) (l : L I q) (x : X I q) :=
  ∃ d ∈ S, apart t l d ∧ active t d x

lemma capture {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (hl : Points p f l (t l)) (x) (e : own f x = l) : active t l x :=
  ⟨(own_src e).2.symm,(hl.2.2 _ e).symm⟩

lemma independent_event (t : L I q → L I q) (l : L I q) (e : (t l).1 ≠ l.1)
    (g : X I q → ℝ) (ig : ∀ i, i = l.1 ∨ i = (t l).1 →
      ∀ x b, g (Function.update x i b) = g x) :
    av (fun x => flag (active t l x) * g x) = unit q * av g := by
  have eq (x) : flag (active t l x)*g x =
      flag (l.2=x l.1) * (flag ((t l).2=x (t l).1) * g x) := by
    by_cases a : l.2=x l.1 <;> by_cases b : (t l).2=x (t l).1 <;> simp [flag,active,a,b]
  simp only [eq]
  rw [fixed l.1 l.2 _ (fun x b => by rw [Function.update_of_ne e,ig _ (Or.inl rfl)]),
    fixed _ _ g (ig _ (Or.inr rfl))]
  unfold unit
  ring

lemma active_mass (t : L I q → L I q) (l : L I q) (e : (t l).1 ≠ l.1) :
    av (fun x => flag (active t l x)) = unit q := by
  simpa only [const,mul_one] using independent_event t l e (fun _ => 1) (fun _ _ _ _ => rfl)

lemma rival_mass (S : Finset (L I q)) (t : L I q → L I q) (l : L I q)
    (e : (t l).1 ≠ l.1) :
    av (fun x => flag (active t l x) * flag (rival S t l x)) =
      unit q * av (fun x => flag (rival S t l x)) := by
  apply independent_event t l e
  intro i hi x b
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

lemma flag_le {a b : Prop} (ab : a → b) : flag a ≤ flag b := by
  by_cases h : a
  · simp [flag,h,ab h]
  simpa only [show flag a = 0 by simp [flag,h]] using flag_nonneg b

lemma star_mass {p : I → I} {f : Loss I q} {t : L I q → L I q} {l : L I q}
    (h : Points p f l (t l)) : mass f l ≤ unit q := by
  rw [←active_mass t l h.1]
  exact mono fun x => flag_le (capture h x)

lemma star_excess {p : I → I} {f : Loss I q} {t : L I q → L I q} {S : Finset (L I q)}
    (cert : ∀ l ∈ S, Points p f l (t l)) (x : X I q) :
    ∑ l ∈ S, flag (active t l x) * flag (rival S t l x) ≤
      2 * (∑ l ∈ S, flag (active t l x) - ∑ l ∈ S, flag (own f x = l)) := by
  by_cases some : ∃ l ∈ S, active t l x ∧ rival S t l x
  · obtain ⟨l,hl,la,d,hd,sep,da⟩ := some
    have ne : l ≠ d := fun r => sep.1.1 (congrArg Prod.fst r)
    have two : 2 ≤ ∑ k ∈ S, flag (active t k x) := by
      have r : ({l,d} : Finset (L I q)) ⊆ S := by
        intro k hk
        rcases mem_insert.mp hk with rfl|e
        · exact hl
        · exact (mem_singleton.mp e).symm ▸ hd
      have h := sum_le_sum_of_subset_of_nonneg (f := fun k => flag (active t k x))
        r (fun _ _ _ => flag_nonneg _)
      rw [sum_insert (by simpa using ne),sum_singleton,
        show flag (active t l x) = 1 from if_pos la,
        show flag (active t d x) = 1 from if_pos da,one_add_one_eq_two] at h
      exact h
    have one : ∑ l ∈ S, flag (own f x = l) ≤ 1 := by
      simp only [flag_eq,sum_ite_eq]
      split <;> norm_num
    have e : ∑ l ∈ S, flag (active t l x) * flag (rival S t l x) ≤
        ∑ l ∈ S, flag (active t l x) := by
      apply sum_le_sum
      intro l _
      rcases flag_bit (rival S t l x) with h|h
      · rw [h,mul_zero]; exact flag_nonneg _
      simp [h]
    linarith
  push Not at some
  rw [sum_eq_zero (fun l hl => by
    by_cases h : active t l x
    · simp [flag,some l hl h]
    simp [flag,h])]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (sum_le_sum fun l hl =>
    flag_le (capture (cert l hl) x)))

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def total (f : Loss I q) (S : Finset (L I q)) := ∑ l ∈ S, mass f l

lemma totals (hq : 100 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} (ok : Compatible p f)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    1 - 19/(q:ℝ) ≤ total f (stars p f) ∧ total f (stars p f) ≤ 1 ∧
    ((stars p f).card:ℝ)*unit q - total f (stars p f) ≤ 1/(q:ℝ) := by
  let S := stars p f
  let W := Sᶜ
  have e : total f S + total f W = 1 := (sum_add_sum_compl S _).trans (msum f)
  have e' : (S.card:ℝ)*unit q + (W.card:ℝ)*unit q = 1 + 1/(q:ℝ) := by
    rw [←add_mul,←Nat.cast_add,show S.card + W.card = Fintype.card (L I q) from card_add_card_compl S]
    simp only [L,Fintype.card_prod,size,Fintype.card_fin,Nat.cast_mul,Nat.cast_add,Nat.cast_one,unit]
    have h : (q:ℝ) ≠ 0 := by positivity
    field_simp
    <;> ring
  have a : total f S ≤ (S.card:ℝ)*unit q := by
    simpa only [sum_const,nsmul_eq_mul,total] using
      sum_le_sum (s := S) (fun l hl => star_mass (cert l hl))
  have b : total f W ≤ (W.card:ℝ)*(19/20 * unit q) := by
    simpa only [sum_const,nsmul_eq_mul,total] using
      sum_le_sum (s := W) (fun l hl => weak_mass hq size.le ok (mem_compl.mp hl))
  have pos : 0 ≤ total f W := sum_nonneg fun _ _ => mpos _ _
  change 1 - 19/(q:ℝ) ≤ total f S ∧ total f S ≤ 1 ∧
    (S.card:ℝ)*unit q - total f S ≤ 1/(q:ℝ)
  constructor
  · rw [div_eq_mul_inv] at e' ⊢
    linarith only [e,e',a,b]
  constructor
  · linarith only [e,pos]
  linarith only [e,e',b,pos]

lemma overlap {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l)) :
    ∑ l ∈ S, mass f l * av (fun x => flag (rival S t l x)) ≤
      2 * ((S.card:ℝ)*unit q - total f S) := by
  have h := mono (star_excess cert)
  simp only [distribute,scale,minus] at h
  have a : ∑ l ∈ S, av (fun x => flag (active t l x)) = (S.card:ℝ)*unit q := by
    rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun l hl => active_mass t l (cert l hl).1
  rw [a] at h
  refine le_trans (sum_le_sum ?_) h
  intro l hl
  rw [rival_mass S t l (cert l hl).1]
  exact mul_le_mul_of_nonneg_right (star_mass (cert l hl)) (nn fun _ => flag_nonneg _)

def load (f : Loss I q) (S : Finset (L I q)) (g : L I q → I) (i : I) :=
  ∑ l ∈ S, mass f l * flag (g l = i)

lemma load_pos (f : Loss I q) (S : Finset (L I q)) (g : L I q → I) (i : I) :
    0 ≤ load f S g i := sum_nonneg fun _ _ => mul_nonneg (mpos _ _) (flag_nonneg _)

lemma load_sum (f : Loss I q) (S : Finset (L I q)) (g : L I q → I) :
    ∑ i, load f S g i = total f S := by
  unfold load
  rw [sum_comm]
  simp [flag,total]

lemma load_limit {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l)) (g : L I q → I) (i : I) :
    load f S g i ≤ ((S.filter (fun l => g l = i)).card:ℝ)*unit q := by
  simp only [load,flag,mul_ite,mul_one,mul_zero,←sum_filter]
  rw [←nsmul_eq_mul,←sum_const]
  exact sum_le_sum fun l hl => star_mass (cert l (mem_filter.mp hl).1)

lemma source_limit {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l)) (i : I) :
    load f S Prod.fst i ≤ 1/(q:ℝ) := by
  have r : (S.filter (fun l => l.1 = i)).card ≤ q := by
    apply le_trans (b := (univ : Finset (Fin q)).card) _ (by simp)
    apply card_le_card_of_injOn Prod.snd (fun _ _ => mem_univ _)
    intro a ha b hb h
    exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) h
  have e : (q:ℝ)*unit q = 1/(q:ℝ) := by
    have : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
    unfold unit
    field_simp
  rw [←e]
  exact (load_limit cert Prod.fst i).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast r) (by unfold unit; positivity))

lemma inbound (f : Loss I q) (S : Finset (L I q)) (g : L I q → I)
    (h : ∀ i, load f S Prod.fst i ≤ 1/(q:ℝ)) :
    ∑ l ∈ S, mass f l * load f S g l.1 ≤ 1/(q:ℝ)*total f S := by
  have e : ∑ l ∈ S, mass f l * load f S g l.1 =
      ∑ i, load f S Prod.fst i * load f S g i := by
    conv_rhs =>
      arg 2
      ext i
      lhs
      unfold load
    simp only [sum_mul]
    rw [sum_comm (s := univ)]
    apply sum_congr rfl
    intro l _
    simp [flag]
  rw [e,←load_sum f S g,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h i) (load_pos _ _ _ _)

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

lemma rival_lower {p : I → I} {f : Loss I q} {S : Finset (L I q)}
    {t : L I q → L I q} (cert : ∀ l ∈ S, Points p f l (t l)) (l : L I q) :
    total f S ≤ av (fun x => flag (rival S t l x)) + 2/(q:ℝ) +
        load f S (fun d => (t d).1) l.1 + load f S (fun d => (t d).1) (t l).1 := by
  have r :
      (∑ d ∈ S, mass f d * flag (apart t l d)) ≤ av (fun x => flag (rival S t l x)) := by
    simp only [mass,←right,←distribute]
    apply mono
    intro x
    simp only [flag_eq,ite_mul,one_mul,zero_mul,sum_ite_eq]
    by_cases h : own f x ∈ S
    · rw [if_pos h]
      exact flag_le fun e => ⟨_,h,e,capture (cert _ h) x rfl⟩
    rw [if_neg h]
    exact flag_nonneg _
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

lemma center (hq : 6000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} (ok : Compatible p f)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l)) :
    ∃ i : I, q * (q-26) ≤ ((stars p f).filter (fun l => (t l).1 = i)).card := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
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
  have c : ∑ l ∈ S, mass f l * av (fun x => flag (rival S t l x)) ≤ 2/(q:ℝ) := by
    apply (overlap cert).trans
    rw [show 2/(q:ℝ) = 2*(1/(q:ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left (totals (by omega) size ok cert).2.2 (by norm_num)
  have r : P*P ≤ 2/(q:ℝ)+P*(2/(q:ℝ)) + 1/(q:ℝ)*P + P*D h := by
    simpa only [P,total] using a.trans (add_le_add (add_le_add (add_le_add c le_rfl) b) le_rfl)
  have big : (6000:ℝ) ≤ q := by exact_mod_cast hq
  have pos : (0:ℝ) < q := by positivity
  have low : 1-19/(q:ℝ) ≤ P := (totals (by omega) size ok cert).1
  have high : (1:ℝ)/2 ≤ P := by apply le_trans _ low; field_simp; linarith
  have dense : 1-26/(q:ℝ) ≤ D h := by
    apply le_of_mul_le_mul_left _ (show 0 < P by linarith)
    have l1 := mul_le_mul_of_nonneg_left low (show 0 ≤ P by linarith)
    have l2 := mul_le_mul_of_nonneg_right high (show 0 ≤ 1/(q:ℝ) by positivity)
    simp only [div_eq_mul_inv] at r l1 l2 ⊢
    linarith only [r,l1,l2]
  have est := dense.trans (load_limit cert g h)
  unfold unit at est
  field_simp at est
  refine ⟨h,?_⟩
  have z : (q:ℝ) * ((q:ℝ)-26) ≤ ((S.filter (fun l => g l = h)).card:ℝ) := by
    linarith only [est]
  exact_mod_cast (show (↑(q*(q-26)) : ℝ) ≤ ((S.filter (fun l => g l = h)).card:ℝ) by
    simpa only [Nat.cast_mul,Nat.cast_sub (show 26 ≤ q by omega),Nat.cast_ofNat] using z)

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

def directed (S : Finset (L I q)) (t : L I q → L I q) (h i : I) :=
  univ.filter fun a => (i,a) ∈ S ∧ (t (i,a)).1 = h

def good (S : Finset (L I q)) (t : L I q → L I q) (h : I) :=
  univ.filter fun i => q ≤ 2 * (directed S t h i).card

lemma split_count (S : Finset (L I q)) (t : L I q → L I q) (h : I) :
    ∑ i, (directed S t h i).card = (S.filter (fun l => (t l).1=h)).card := by
  let R := S.filter fun l => (t l).1=h
  have e : R = univ.filter (fun l => l ∈ S ∧ (t l).1 = h) := by
    ext l; simp [R]
  change _ = R.card
  rw [e]
  simp only [directed,card_filter,Fintype.sum_prod_type]

lemma few (hq : 6000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} {f : Loss I q} {S : Finset (L I q)} {t : L I q → L I q}
    (cert : ∀ l ∈ S, Points p f l (t l)) (h : I)
    (pre : ∃ i, i ≠ h ∧ p i = h)
    (many : q * (q-26) ≤ (S.filter (fun l => (t l).1=h)).card) :
    h ∉ good S t h ∧ (good S t h).card < q ∧ ((good S t h)ᶜ).card ≤ 54 := by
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
  have est : B.card*q ≤ 54*q := by
    have eq : q*(q-26)+26*q = q*q := by
      rw [mul_comm 26,←mul_add,Nat.sub_add_cancel (by omega)]
    nlinarith only [r,eq,many]
  exact le_of_mul_le_mul_right est (by omega)

def safe (S : Finset (L I q)) (t : L I q → L I q) (h : I) (b : Fin q) (i : I) :=
  (directed S t h i).filter fun a => (t (i,a)).2 ≠ b

lemma abundant (S : Finset (L I q)) (t : L I q → L I q) (h : I) (i : I) :
    ∃ bad : Fin q, ∀ b, b ≠ bad →
      (directed S t h i).card ≤ 2 * (safe S t h b i).card := by
  let D := directed S t h i
  let bin (b) := D.filter fun a => (t (i,a)).2 = b
  obtain ⟨bad,_,top⟩ := exists_max_image univ (fun b => (bin b).card) univ_nonempty
  refine ⟨bad,fun b ne => ?_⟩
  have incl : bin bad ⊆ safe S t h b i := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,
      fun hb => ne (hb.symm.trans (mem_filter.mp ha).2)⟩
  have x : (bin b).card ≤ (safe S t h b i).card := (top _ (mem_univ b)).trans
    (card_le_card incl)
  have y : (bin b).card + (safe S t h b i).card = (directed S t h i).card :=
    card_filter_add_card_filter_not _
  omega

lemma outside {α β : Type} [DecidableEq β] (S : Finset α) (T : Finset β) (g : α → β)
    (r : S.card < T.card) : ∃ b ∈ T, ∀ i ∈ S, b ≠ g i := by
  by_contra! no
  have sub : T ⊆ S.image g := fun b hb => by
    obtain ⟨i,hi,eq⟩ := no b hb
    exact mem_image.mpr ⟨i,hi,eq.symm⟩
  exact (not_le.mpr r) ((card_le_card sub).trans card_image_le)

lemma choose_safe (S : Finset (L I q)) (t : L I q → L I q) (h : I)
    (fewG : (good S t h).card < q) :
    ∃ b : Fin q, ∀ i ∈ good S t h, q ≤ 4*(safe S t h b i).card := by
  choose bad ok using abundant S t h
  obtain ⟨b,_,hb⟩ := outside (good S t h) univ bad (by simpa using fewG)
  refine ⟨b,fun i hi => ?_⟩
  have := ok i b (hb i hi)
  have := (mem_filter.mp hi).2
  omega

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

lemma witness {p : I → I} {f : Loss I q} (ok : Compatible p f)
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l))
    (h : I) (b : Fin q) (i : I) (a : Fin q)
    (free : a ∉ directed (stars p f) t h i) :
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
  obtain ⟨j,ji,jp,eq⟩ := ok x y (hx.trans hy.symm)
  have e : f x = i := (own_src hx).1
  rw [e] at ji jp
  refine ⟨j,ji,?_,eq⟩
  rintro rfl
  exact alt.elim ji (fun a => a.elim jp (fun d => d (eq.symm.trans xb)))

lemma hit_bound {r : ℕ} [NeZero r] (i j : I) (ne : i ≠ j)
    (u v : Fin r → Fin q) (inj : Function.Injective v) :
    av (fun x : X I r => flag (u (x i) = v (x j))) ≤ 1/(r:ℝ) := by
  rw [refresh j]
  rw [←const (X := X I r) (1/(r:ℝ))]
  apply mono
  intro x
  simp only [Function.update_of_ne ne,Function.update_self]
  by_cases e : ∃ a, u (x i) = v a
  · obtain ⟨a,ha⟩ := e
    simp only [ha,inj.eq_iff,atom,Fintype.card_fin,le_refl]
  push Not at e
  simp only [flag,e,if_false,zero]
  positivity

lemma avoid_small (B : Finset I) (h : I) (fewB : B.card ≤ 54)
    (v : I → Fin 3000 → Fin q) (inj : ∀ j ∈ B, j ≠ h → Function.Injective (v j))
    (w : I → Fin 3000 → X I q) :
    ∃ z : X I 3000, ∀ i ∈ B, ∀ j ∈ B, i ≠ j → j ≠ h → w i (z i) j ≠ v j (z j) := by
  let d (x : X I 3000) (i j : I) :=
    flag (i ≠ j ∧ j ≠ h ∧ w i (x i) j = v j (x j))
  have one (i j) (hj : j ∈ B) : av (fun x => d x i j) ≤ 1/3000 := by
    by_cases ne : i = j
    · simp [d,ne,flag,zero]
    by_cases nh : j = h
    · simp [d,nh,flag,zero]
    simpa [d,ne,nh] using hit_bound i j ne (fun a => w i a j) (v j) (inj _ hj nh)
  let N (x) := ∑ i ∈ B, ∑ j ∈ B, d x i j
  have up : av N < 1 := by
    unfold N
    simp only [distribute]
    apply lt_of_le_of_lt (sum_le_sum fun i _ => sum_le_sum fun j hj => one i j hj)
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
    have e : (B.card:ℝ) ≤ 54 := by exact_mod_cast fewB
    nlinarith [show 0 ≤ (B.card:ℝ) by positivity]
  by_contra! bad
  have lo (x) : 1 ≤ N x := by
    obtain ⟨i,hi,j,hj,ne,nh,eq⟩ := bad x
    have a : 1 = d x i j := by simp [d,flag,ne,nh,eq]
    rw [a]
    exact (single_le_sum (f := d x i) (fun _ _ => flag_nonneg _) hj).trans
      (single_le_sum (f := fun k => ∑ l ∈ B, d x k l)
        (fun _ _ => sum_nonneg fun _ _ => flag_nonneg _) hi)
  exact up.not_ge (by simpa only [const] using mono lo)

lemma free_choices (hq : 6000 ≤ q) {p : I → I} {f : Loss I q}
    {t : L I q → L I q} (cert : ∀ l ∈ stars p f, Points p f l (t l))
    (h : I) (b : Fin q) (i : I) (hi : i ∉ good (stars p f) t h) :
    ∃ v : Fin 3000 → Fin q, (∀ a, v a ∉ directed (stars p f) t h i) ∧
      (i ≠ h → Function.Injective v) ∧ (i = h → ∀ a, v a = b) := by
  by_cases e : i = h
  · subst i
    refine ⟨fun _ => b,fun _ m => ?_,fun d => (d rfl).elim,fun _ _ => rfl⟩
    obtain ⟨s,r⟩ := (mem_filter.mp m).2
    exact (cert _ s).1 r
  let D := directed (stars p f) t h i
  have size : Fintype.card (Fin 3000) ≤ Fintype.card (↥(Dᶜ : Finset (Fin q))) := by
    have z : ¬ q ≤ 2 * D.card := fun r => hi (mem_filter.mpr ⟨mem_univ _,r⟩)
    simp only [Fintype.card_fin,Fintype.card_coe,card_compl]
    omega
  let u := Classical.choice (Function.Embedding.nonempty_of_card_le size)
  exact ⟨fun a => (u a).val,fun a => mem_compl.mp (u a).property,
    fun _ _ _ r => u.injective (Subtype.ext r),fun r => (e r).elim⟩

end
end MmsLarge

namespace MmsLarge
noncomputable section
open Finset
open Classical

variable {q : ℕ} [NeZero q] {I : Type} [Fintype I] [DecidableEq I]

lemma impossible (hq : 6000 ≤ q) (size : Fintype.card I = q+1)
    {p : I → I} (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    {f : Loss I q} (ok : Compatible p f) : False := by
  obtain ⟨t,cert⟩ := heads p f
  obtain ⟨h,many⟩ := center hq size ok cert
  let S := stars p f
  let G := good S t h
  let B := Gᶜ
  obtain ⟨nh,fewG,fewB⟩ := few hq size cert h (pre h) many
  have hB : h ∈ B := mem_compl.mpr nh
  obtain ⟨b,safeCard⟩ := choose_safe S t h fewG
  choose! v free inj atH using
    fun i (hi : i ∈ B) => free_choices hq cert h b i (mem_compl.mp hi)
  choose! w conflict using
    fun i (hi : i ∈ B) a => witness ok cert h b i (v i a) (free i hi a)
  obtain ⟨z,hz⟩ := avoid_small B h fewB v inj w
  have avail (j) (hj : j ∈ G) :
      ∃ a ∈ safe S t h b j, ∀ i ∈ B, a ≠ w i (z i) j := by
    apply outside
    have e := safeCard j hj
    change B.card ≤ 54 at fewB
    omega
  choose! u hu miss using avail
  let x (i) := if i ∈ B then v i (z i) else u i
  have xb : x h = b := by simp [x,hB,atH h hB rfl]
  let i := f x
  have xi : own f x = (i,x i) := rfl
  by_cases hi : i ∈ B
  · have ei : x i = v i (z i) := if_pos hi
    rw [ei] at xi
    obtain ⟨j,ji,jh,eq⟩ := conflict i hi (z i) x xb xi
    by_cases hj : j ∈ B
    · exact hz i hi j hj ji.symm jh (eq.symm.trans (if_pos hj))
    have gj : j ∈ G := by simpa [B] using hj
    exact miss j gj i hi ((if_neg hj : x j = u j).symm.trans eq)
  have gi : i ∈ G := by simpa [B] using hi
  have ei : x i = u i := if_neg hi
  rw [ei] at xi
  obtain ⟨dir,ne⟩ := mem_filter.mp (hu i gi)
  obtain ⟨l,head⟩ := (mem_filter.mp dir).2
  have eq := (cert _ l).2.2 _ xi
  rw [head,xb] at eq
  exact ne eq.symm

end
end MmsLarge

theorem mms_large_protected_loss_collision (q : ℕ) (hq : 6000 ≤ q)
    (p : Fin (q+1) → Fin (q+1)) (pre : ∀ h, ∃ i, i ≠ h ∧ p i = h)
    (f : (Fin (q+1) → Fin q) → Fin (q+1)) :
    ∃ x y : Fin (q+1) → Fin q, ∃ i, f x = i ∧ f y = i ∧ x i = y i ∧
      ∀ j, j ≠ i → j ≠ p i → x j ≠ y j := by
  haveI : NeZero q := ⟨by omega⟩
  by_contra no
  apply MmsLarge.impossible hq (Fintype.card_fin _) pre (f := f)
  intro x y e
  have ei : f x = f y := congrArg Prod.fst e
  have ex : x (f x) = y (f y) := congrArg Prod.snd e
  rw [←ei] at ex
  by_contra! bad
  exact no ⟨x,y,f x,rfl,ei.symm,ex,bad⟩
