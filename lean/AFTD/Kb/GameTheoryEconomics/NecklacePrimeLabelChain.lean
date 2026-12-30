import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.Tcs.CslibCCSActCoSymm

/-!
# necklace_prime_label_chain

Topic: fair_division   Node: 2c9694164057

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Section 6.2. Finite labeling lemma for the cut budget. Related to arXiv:0710.0050 on cyclic labels and arXiv:2003.11974 on combinatorial necklace splitting.

Take n beads in order, a prime number p of recipients indexed from zero modulo p, and k tags. Suppose c maps every family of allowed sets of recipients, one set per bead, to a pair of a tag and a recipient. Impose the following rule on every family with nonempty sets in which all words choosing allowed recipients have at most (p−1)k transitions on the open line. Translating all its allowed sets by the same residue i preserves the tag and adds i to the chosen recipient. Then there is a common tag and a family s(i) for each recipient i, with all sets nonempty and all allowed words within the same transition budget. The families are pairwise comparable by coordinatewise inclusion and c on s(i) returns the common tag and i.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace NeckCyclic
noncomputable section
variable {p : ℕ} [NeZero p]
local notation "R" => ZMod p
abbrev Co (p : ℕ) (X : Type) := List X → ZMod p
abbrev Ch (p : ℕ) (X : Type) := Co p X →+ ZMod p
variable {X : Type}

def d (f : Co p X) : Co p X
  | [] => 0
  | x::xs => f xs - d (fun l => f (x::l)) xs

lemma dsub (a b : Co p X) (t : List X) : d (a-b) t = d a t - d b t := by
  induction t generalizing a b with
  | nil => simp [d]
  | cons y t ih =>
    simp only [d, Pi.sub_apply]
    rw [show (fun l => a (y::l) - b (y::l)) =
        (fun l => a (y::l)) - (fun l => b (y::l)) from rfl, ih]
    abel

lemma dd (f : Co p X) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d]
    have he : (fun t => d f (x::t)) = f - d (fun t => f (x::t)) := by
      funext t; rfl
    rw [he, dsub, ih]; simp

lemma dmap (u : X → X) (a : Co p X) (t : List X) :
    d (fun s => a (s.map u)) t = d a (t.map u) := by
  induction t generalizing a with
  | nil => rfl
  | cons y t ih =>
    simp only [List.map_cons, d]
    rw [ih (fun l => a (u y::l))]

def K (u v : X → X) (f : Co p X) : Co p X
  | [] => 0
  | x::xs => f (u x :: v x :: xs.map v) - K u v (fun l => f (u x :: l)) xs

lemma Ksub (u v : X → X) (a b : Co p X) (t : List X) :
    K u v (a-b) t = K u v a t - K u v b t := by
  induction t generalizing a b with
  | nil => simp [K]
  | cons x t ih =>
    simp only [K, Pi.sub_apply]
    rw [show (fun l => a (u x :: l) - b (u x :: l)) =
        (fun l => a (u x :: l)) - (fun l => b (u x :: l)) from rfl, ih]
    abel

lemma prism (u v : X → X) (f : Co p X) (l : List X) :
    K u v (d f) l + d (K u v f) l = f (l.map v) - f (l.map u) := by
  induction l generalizing f with
  | nil => simp [K,d]
  | cons x xs ih =>
    rw [d, K, d]
    have he : (fun t => d f (u x::t)) = f - d (fun t => f (u x::t)) := by
      funext t; rfl
    have hk : (fun t => K u v f (x::t)) =
        (fun t => f (u x :: v x :: t.map v)) - K u v (fun t => f (u x::t)) := by
      funext t; rfl
    rw [he, hk, Ksub, dsub, dmap v (fun t => f (u x :: v x :: t)), d]
    have h := ih (fun t => f (u x::t))
    simp only [List.map_cons]
    linear_combination h

def push (u : X → X) (a : Ch p X) : Ch p X where
  toFun f := a fun l => f (l.map u)
  map_zero' := map_zero a
  map_add' f g := map_add a (fun l => f (l.map u)) (fun l => g (l.map u))

def tube (u v : X → X) (a : Ch p X) : Ch p X where
  toFun f := a (K u v f)
  map_zero' := by
    have : K u v (0 : Co p X) = 0 := by
      funext t
      simpa using Ksub u v (0 : Co p X) 0 t
    rw [this, map_zero]
  map_add' f g := by
    have : K u v (f+g) = K u v f + K u v g := by
      have hh : K u v (f+g-g) = K u v (f+g) - K u v g := by
        funext t; exact Ksub u v _ _ t
      rw [add_sub_cancel_right] at hh
      exact sub_eq_iff_eq_add.mp hh.symm
    rw [this, map_add]

variable [Preorder X]
def Valid (P : X → Prop) (l : List X) : Prop :=
  l.Pairwise (· ≤ ·) ∧ ∀ x ∈ l, P x
def Lives (P : X → Prop) (a : Ch p X) : Prop :=
  ∀ f : Co p X, (∀ l, Valid P l → f l = 0) → a f = 0
def Cycle (a : Ch p X) : Prop := ∀ f, a (d f) = 0

lemma valid_map {P Q : X → Prop} {u : X → X} (hu : Monotone u)
    (h : ∀ x, P x → Q (u x)) {l : List X} (hl : Valid P l) : Valid Q (l.map u) := by
  constructor
  · exact List.pairwise_map.mpr (hl.1.imp fun a => hu a)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x (hl.2 x hx)

lemma lives_push {P Q : X → Prop} {u : X → X} (hu : Monotone u)
    (h : ∀ x, P x → Q (u x)) {a : Ch p X} (ha : Lives P a) : Lives Q (push u a) := by
  intro f hf
  exact ha _ fun l hl => hf _ (valid_map hu h hl)

lemma lives_tube {P Q : X → Prop} {u v : X → X} (hu : Monotone u) (hv : Monotone v)
    (huq : ∀ x, P x → Q (u x)) (hvq : ∀ x, P x → Q (v x)) (huv : u ≤ v)
    {a : Ch p X} (ha : Lives P a) : Lives Q (tube u v a) := by
  intro f hf
  apply ha (K u v f)
  intro l hl
  suffices h : (∀ w, Valid Q w → (∀ x ∈ w, ∃ y ∈ l, u y ≤ x) → f w = 0) →
      K u v f l = 0 from h (fun w hw _ => hf w hw)
  clear hf
  induction l generalizing f with
  | nil => intro; rfl
  | cons x xs ih =>
    intro h
    obtain ⟨hp,hxs⟩ := List.pairwise_cons.mp hl.1
    have hx := hl.2 x (by simp)
    have hxl : Valid P xs := ⟨hxs, fun y hy => hl.2 _ (by simp [hy])⟩
    have he : ∀ w, Valid Q w → (∀ z ∈ w, ∃ y ∈ x::xs, u y ≤ z) → f (u x::w) = 0 := by
      intro w hw hw'
      refine h _ ⟨List.pairwise_cons.mpr ⟨?_,hw.1⟩,?_⟩ ?_
      · intro z hz
        obtain ⟨y,hy,hz⟩ := hw' z hz
        refine le_trans (hu ?_) hz
        rcases List.mem_cons.mp hy with h'|h'
        · rw [h']
        · exact hp y h'
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact huq _ hx
        · exact hw.2 _ hz
      · intro z hz
        rcases List.mem_cons.mp hz with rfl|hz
        · exact ⟨x, by simp, le_rfl⟩
        · exact hw' _ hz
    have h1 := he _ (valid_map hv hvq hl) (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact ⟨z,hz,huv z⟩)
    have h2 := ih (fun t => f (u x :: t)) hxl (by
      intro w hw hw'
      apply he _ hw
      intro z hz
      obtain ⟨y,hy,hz⟩ := hw' z hz
      exact ⟨y,List.mem_cons_of_mem _ hy,hz⟩)
    rw [K,h2,sub_zero]; exact h1

def Bounds (P : X → Prop) (a : Ch p X) : Prop :=
  ∃ b : Ch p X, Lives P b ∧ ∀ f, b (d f) = a f

lemma Lives.sub {P : X → Prop} {a b : Ch p X} (ha : Lives P a) (hb : Lives P b) :
    Lives P (a-b) := by
  intro f hf
  simp [ha f hf,hb f hf]

lemma Lives.add {P : X → Prop} {a b : Ch p X} (ha : Lives P a) (hb : Lives P b) :
    Lives P (a+b) := by
  intro f hf
  simp [ha f hf,hb f hf]

lemma Bounds.sub {P : X → Prop} {a b : Ch p X} (ha : Bounds P a) (hb : Bounds P b) :
    Bounds P (a-b) := by
  obtain ⟨u,hu,eu⟩ := ha
  obtain ⟨v,hv,ev⟩ := hb
  exact ⟨u-v,hu.sub hv,fun f => by simp [eu,ev]⟩

lemma slide {P Q : X → Prop} {u v : X → X} (hu : Monotone u) (hv : Monotone v)
    (huq : ∀ x, P x → Q (u x)) (hvq : ∀ x, P x → Q (v x)) (huv : u ≤ v)
    {a : Ch p X} (ha : Lives P a) (hc : Cycle a) :
    Bounds Q (push v a - push u a) := by
  refine ⟨tube u v a, lives_tube hu hv huq hvq huv ha, fun f => ?_⟩
  have hz : K u v (d f) + d (K u v f) =
      (fun l => f (l.map v)) - (fun l => f (l.map u)) := by
    funext l; exact prism u v f l
  have hh := congrArg a hz
  rw [map_add,map_sub,hc,add_zero] at hh
  exact hh

lemma bounds_const {P Q : X → Prop} {x : X} (hx : Q x) {a : Ch p X} (ha : Lives P a)
    (hc : Cycle a) : Bounds Q (push (fun _ => x) a) := by
  let v := fun _ : X => x
  let b : Ch p X := {
    toFun := fun f => a fun l => f (x::l.map v)
    map_zero' := map_zero a
    map_add' := fun f g => map_add a (fun l => f (x::l.map v)) (fun l => g (x::l.map v)) }
  refine ⟨b,?_,fun f => ?_⟩
  · intro f hf
    apply ha (fun l => f (x::l.map v))
    intro l hl
    apply hf
    have hm := valid_map (u := v) (Q := Q) (monotone_const) (fun _ _ => hx) hl
    constructor
    · exact List.pairwise_cons.mpr ⟨by simp [v], hm.1⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact hx
      · exact hm.2 y hy
  · have he : (fun l => d f (x::l.map v)) =
        (fun l => f (l.map v)) - d (fun l => f (x::l.map v)) := by
      funext l
      simp only [Pi.sub_apply,d]
      rw [dmap v (fun l => f (x::l))]
    change a (fun l => d f (x::l.map v)) = a (fun l => f (l.map v))
    rw [he,map_sub,hc,sub_zero]

lemma dmul (r : R) (a : Co p X) (l : List X) :
    d (fun t => r * a t) l = r * d a l := by
  induction l generalizing a with
  | nil => simp [d]
  | cons x l ih =>
    simp only [d]
    rw [ih (fun t => a (x::t)), mul_sub]

lemma Lives.congr {P : X → Prop} {a : Ch p X} (ha : Lives P a) {f w : Co p X}
    (h : ∀ l, Valid P l → f l = w l) : a f = a w := by
  have hz := ha (f-w) (fun l hl => sub_eq_zero.mpr (h l hl))
  rwa [map_sub,sub_eq_zero] at hz

lemma push_d (g : X → X) (a : Ch p X) (f : Co p X) :
    push g a (d f) = a (d (fun l => f (l.map g))) := by
  change a (fun l => d f (l.map g)) = _
  exact congrArg a (funext fun l => (dmap g f l).symm)

open Finset
lemma dcongr (a b : Co p X) (l : List X) (he : ∀ t : List X, t.Sublist l → a t = b t) :
    d a l = d b l := by
  induction l generalizing a b with
  | nil => rfl
  | cons x l ih =>
    rw [d,d, he l (List.Sublist.cons _ (.refl _))]
    rw [ih (fun t => a (x::t)) (fun t => b (x::t)) (fun t ht => he _ (.cons₂ _ ht))]

lemma dsum {ι : Type} (s : Finset ι) (f : ι → Co p X) (l : List X) :
    d (fun w => ∑ i ∈ s, f i w) l = ∑ i ∈ s, d (f i) l := by
  induction l generalizing f with
  | nil => simp [d]
  | cons x l ih =>
    simp only [d]
    rw [ih (fun i w => f i (x::w)), sum_sub_distrib]

lemma Valid.sublist {P : X → Prop} {l w : List X} (h : Valid P l) (hw : w.Sublist l) :
    Valid P w :=
  ⟨h.1.sublist hw,fun x hx => h.2 _ (hw.subset hx)⟩

lemma Lives.sum {ι : Type} (s : Finset ι) (a : ι → Ch p X)
    {P : X → Prop} (ha : ∀ i, Lives P (a i)) : Lives P (∑ i ∈ s, a i) := by
  intro f hf
  rw [AddMonoidHom.finset_sum_apply]
  exact sum_eq_zero fun i _ => ha i f hf

variable {Y : Type} [DecidableEq Y]
def keys (c : X → Y) (l : List X) := (l.map c).toFinset

lemma keys_mono {c : X → Y} {l w : List X} (h : w.Sublist l) : keys c w ⊆ keys c l := by
  intro y hy
  exact List.mem_toFinset.mpr ((h.map c).subset (List.mem_toFinset.mp hy))

structure Action (p : ℕ) (S : ℕ → X → Prop) where
  g : ℕ → X → X
  zero : g 0 = id
  cycle : g p = id
  plus : ∀ i j x, g i (g j x) = g (i+j) x
  mono : ∀ i, Monotone (g i)
  stable : ∀ j i x, S j x → S j (g i x)

namespace Action
variable {S : ℕ → X → Prop} (G : Action p S)

def slideList (i : ℕ) (l : List X) := l.map (G.g i)
lemma g0 (l : List X) : G.slideList 0 l = l := by simp [slideList,G.zero]
lemma gp (l : List X) : G.slideList p l = l := by simp [slideList,G.cycle]
lemma gg (i j : ℕ) (l : List X) : G.slideList i (G.slideList j l) = G.slideList (i+j) l := by
  rw [slideList,slideList,slideList,List.map_map]
  exact congrArg (fun h => l.map h) (funext (G.plus i j))
lemma gv {m : ℕ} (i : ℕ) {l : List X} (hl : Valid (S m) l) : Valid (S m) (G.slideList i l) :=
  valid_map (G.mono _) (G.stable _ _) hl

def tr (f : Co p X) (m : ℕ) : Co p X := fun l => ∑ i ∈ range m, f (G.slideList i l)

lemma tr_succ (f : Co p X) (m : ℕ) (l : List X) :
    G.tr f m (G.slideList 1 l) = G.tr f (m+1) l - f l := by
  unfold tr
  simp only [gg]
  rw [sum_range_succ' (fun i => f (G.slideList i l)),G.g0,add_sub_cancel_right]

lemma tr_shift (f : Co p X) (l : List X) : G.tr f p (G.slideList 1 l) = G.tr f p l := by
  rw [tr_succ]; unfold tr; rw [sum_range_succ, gp,add_sub_cancel_right]

lemma tr_diff (f : Co p X) (l : List X) :
    G.tr (fun t => f (G.slideList 1 t) - f t) p l = 0 := by
  unfold tr
  simp only [gg, Nat.add_comm 1, sum_sub_distrib]
  have h := G.tr_shift f l
  unfold tr at h
  simp only [gg] at h
  exact sub_eq_zero.mpr h

def op (e : Bool) (f : Co p X) : Co p X :=
  if e then (fun l => f (G.slideList 1 l)) - f else G.tr f p
def act (e : Bool) (a : Ch p X) : Ch p X :=
  if e then push (G.g 1) a - a else ∑ i ∈ range p, push (G.g i) a

lemma dual (e : Bool) (a : Ch p X) (f : Co p X) : G.act e a f = a (G.op e f) := by
  cases e
  · simp only [op, act, Bool.false_eq_true, if_false, AddMonoidHom.finset_sum_apply]
    have h : G.tr f p = ∑ i ∈ range p, (fun t => f (G.slideList i t)) := by
      ext t
      simp [tr]
    rw [h,map_sum]
    rfl
  · simp only [op,act,if_true,AddMonoidHom.sub_apply,map_sub]; rfl

lemma stable_act {m : ℕ} {a : Ch p X} (e : Bool) (h : Lives (S m) a) : Lives (S m) (G.act e a) := by
  cases e
  · exact Lives.sum (range p) (fun i => push (G.g i) a) fun i => lives_push (G.mono i) (G.stable m i) h
  · exact (lives_push (G.mono 1) (G.stable m 1) h).sub h

lemma op_d (e : Bool) (f : Co p X) : G.op e (d f) = d (G.op e f) := by
  funext l
  cases e
  · exact (dsum (range p) (fun i t => f (G.slideList i t)) l).trans
      (sum_congr rfl fun i _ => dmap (G.g i) f l) |>.symm
  · exact (show d ((fun t => f (G.slideList 1 t)) - f) l = _ by
      rw [dsub]; exact congrArg (· - d f l) (dmap _ f _)).symm

lemma op_op (e : Bool) (f : Co p X) : G.op e (G.op (!e) f) = 0 := by
  funext l
  cases e
  · exact G.tr_diff f l
  · exact sub_eq_zero.mpr (G.tr_shift _ _)


variable (μ : Co p X)
def lift (e : Bool) (f : Co p X) : Co p X :=
  if e then fun l => ∑ j ∈ range p, μ (G.slideList j l) * (-G.tr f j l)
  else fun l => μ l * f l

lemma lift_diff (f : Co p X) (l : List X) (hμ : G.tr μ p l = 1)
    (hf : G.tr f p l = 0) : G.op true (G.lift μ true f) l = f l := by
  let u := fun i => μ (G.slideList i l) * (-G.tr f i l)
  have h : ∑ j ∈ range p, u (j+1) = ∑ j ∈ range p, u j := by
    have hh := sum_range_succ' u p
    rw [sum_range_succ] at hh
    simp [u, hf,show G.tr f 0 l = 0 by simp [tr]] at hh
    simpa [u] using hh.symm
  simp only [op,lift,if_true, Pi.sub_apply,gg,tr_succ]
  have x (i : ℕ) : μ (G.slideList (i+1) l) * -(G.tr f (i+1) l - f l) =
      u (i+1) + μ (G.slideList (i+1) l) * f l := by unfold u; ring
  have y : ∑ i ∈ range p, μ (G.slideList (i+1) l) = 1 := by
    have hh := (G.tr_shift μ l).trans hμ
    unfold tr at hh
    simpa only [gg] using hh
  simp_rw [x]
  rw [sum_add_distrib,h,← sum_mul,y,one_mul]
  change (∑ j ∈ range p, u j) + f l - (∑ j ∈ range p, u j) = _
  abel

lemma lift_tr (f : Co p X) (l : List X) (hμ : G.tr μ p l = 1)
    (hf : ∀ i, G.op true f (G.slideList i l) = 0) : G.op false (G.lift μ false f) l = f l := by
  have h (i) : f (G.slideList i l) = f l := by
    induction i with
    | zero => rw [g0]
    | succ i ih =>
      have he : f (G.slideList 1 (G.slideList i l)) = f (G.slideList i l) := sub_eq_zero.mp (hf i)
      rwa [gg,Nat.add_comm 1,ih] at he
  simp only [op,lift,Bool.false_eq_true,if_false,tr,h,← sum_mul]
  exact (congrArg (· * f l) hμ).trans (one_mul _)

lemma lift_ok {N : ℕ} (e : Bool) (f : Co p X)
    (hμ : ∀ t, Valid (S N) t → t ≠ [] → G.tr μ p t = 1)
    (hf : ∀ t, Valid (S N) t → G.op (!e) f t = 0)
    (h0 : f [] = 0) (l : List X) (hl : Valid (S N) l) :
    G.op e (G.lift μ e f) l = f l := by
  by_cases h : l = []
  · subst l
    cases e <;> simp [op,lift,tr,slideList,h0]
  cases e
  · exact G.lift_tr μ f l (hμ l hl h) (fun i => hf _ (G.gv i hl))
  · exact G.lift_diff μ f l (hμ l hl h) (hf _ hl)

lemma dtr (f : Co p X) (j : ℕ) (l : List X) :
    d (G.tr f j) l = G.tr (d f) j l := by
  unfold tr
  exact (dsum (range j) (fun i t => f (G.slideList i t)) l).trans
      (sum_congr rfl fun i _ => dmap (G.g i) f l)

lemma lift_vanish {N : ℕ} {c : X → Y} (e : Bool) (f : Co p X) (df : d f = 0)
    (hμ : ∀ l t : List X, Valid (S N) l → t.Sublist l →
       keys c t = keys c l → ∀ i, μ (G.slideList i t) = μ (G.slideList i l))
    (hk : ∀ l, Valid (S N) l → ∀ i, (keys c (G.slideList i l)).card ≤ (keys c l).card)
    (m : ℕ) (hf : ∀ l, Valid (S N) l → (keys c l).card ≤ m → f l = 0)
    (l : List X) (hl : Valid (S N) l) (h : (keys c l).card ≤ m+1) :
    d (G.lift μ e f) l = 0 := by
  -- On deletions with unchanged labels freeze the selector. All other
  -- terms vanish by induction, including all their cyclic translates.
  have freezes (t : List X) (ht : t.Sublist l) :
      (∀ i, μ (G.slideList i t) = μ (G.slideList i l)) ∨
      (∀ i, f (G.slideList i t) = 0) := by
    by_cases he : keys c t = keys c l
    · exact Or.inl (hμ l t hl ht he)
    have lt := card_lt_card (show keys c t ⊂ keys c l from
      ⟨keys_mono ht,fun h => he (Subset.antisymm (keys_mono ht) h)⟩)
    have hv := hl.sublist ht
    exact Or.inr fun i => hf _ (G.gv _ hv) ((hk _ hv i).trans (by omega))
  cases e
  · refine (dcongr _ (fun t => μ l * f t) l ?_).trans ?_
    · intro t ht
      change μ t * f t = _
      rcases freezes t ht with e|e
      · have ee := e 0
        rw [g0,g0] at ee
        rw [ee]
      · have ee := e 0
        rw [g0] at ee
        rw [ee,mul_zero,mul_zero]
    · rw [dmul,df,Pi.zero_apply,mul_zero]
  · refine (dcongr _ (fun t => ∑ i ∈ range p, -μ (G.slideList i l) * G.tr f i t) l ?_).trans ?_
    · intro t ht
      simp only [lift,if_true]
      apply sum_congr rfl
      intro i _
      rcases freezes t ht with e|e
      · rw [e i]; ring
      · have ee : G.tr f i t = 0 := sum_eq_zero fun j _ => e j
        rw [ee,neg_zero,mul_zero,mul_zero]
    · rw [dsum (range p) (fun i t => -μ (G.slideList i l) * G.tr f i t)]
      apply sum_eq_zero
      intro i _
      rw [dmul, dtr, df]
      simp [tr]


lemma base_form : ∃ f : Co p X, d f = 0 ∧ f [] = 0 ∧ (∀ x, f [x] = 1) ∧
    ∀ l, G.op false f l = 0 := by
  let u : Co p X := fun t => if t = [] then 1 else 0
  have u0 : ∀ x : X, (fun t => u (x::t)) = 0 := by
    intro x; funext t; simp [u]
  have d0 : d (0 : Co p X) = 0 := by
    funext t
    simpa using dsub (0 : Co p X) 0 t
  have h (x : X) (t) : d u (x::t) = u t := by rw [d,u0,d0,Pi.zero_apply,sub_zero]
  refine ⟨d u,dd _,rfl,fun x => by rw [h]; simp [u],?_⟩
  intro l
  change G.tr (d u) p l = 0
  cases l with
  | nil => simp [tr,d,slideList]
  | cons x t =>
    simp [tr,slideList,h,u]

lemma obstruction [Fact p.Prime] {N : ℕ} (c : X → Y)
    (base : ∃ x, S 0 x)
    (inc : ∀ j j' x, j ≤ j' → S j x → S j' x)
    (fill : ∀ j (a : Ch p X), Lives (S j) a → Cycle a → Bounds (S (j+1)) a)
    (norm : ∀ l, Valid (S N) l → l ≠ [] → G.tr μ p l = 1)
    (flat : ∀ l t : List X, Valid (S N) l → t.Sublist l →
       keys c t = keys c l → ∀ i, μ (G.slideList i t) = μ (G.slideList i l))
    (size : ∀ l, Valid (S N) l → ∀ i, (keys c (G.slideList i l)).card ≤ (keys c l).card)
    (lim : ∀ l, Valid (S N) l → (keys c l).card ≤ N) : False := by
  have step : ∀ j ≤ N, ∃ (a : Ch p X) (e : Bool) (f : Co p X),
      Lives (S j) a ∧ Cycle (G.act e a) ∧ d f = 0 ∧
      (∀ l, Valid (S N) l → G.op (!e) f l = 0) ∧
      (∀ l, Valid (S N) l → (keys c l).card ≤ j → f l = 0) ∧ a f = 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨x,hx⟩ := base
      obtain ⟨f,hf,h0,h1,hop⟩ := G.base_form
      let a : Ch p X := {
        toFun := fun v => v [x]
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      refine ⟨a,true,f,fun v hv => hv _ ⟨by simp,by simpa using hx⟩,?_,hf,
        fun l _ => hop l,?_,h1 x⟩
      · intro v
        change d v ([x].map (G.g 1)) - d v [x] = 0
        simp [d]
      · intro l _ h
        have : l = [] := by simpa [keys] using h
        rwa [this]
    | succ j ih =>
      intro hj
      obtain ⟨a,e,f,ha,ca,df,hop,small,he⟩ := ih (by omega)
      obtain ⟨b,hb,bd⟩ := fill j _ (G.stable_act e ha) ca
      have cv : ∀ l, Valid (S N) l → G.op e (G.lift μ e f) l = f l :=
        G.lift_ok μ e f norm hop (small [] (by simp [Valid]) (by simp [keys]))
      refine ⟨b,!e,d (G.lift μ e f),hb,?_,dd _,?_,G.lift_vanish μ e f df flat size j small,?_⟩
      · intro v
        rw [dual,op_d,bd,dual,op_op,map_zero]
      · intro l hl
        rw [Bool.not_not,op_d,dcongr _ f l (fun t ht => cv _ (hl.sublist ht)),df]
        rfl
      · rw [bd,dual]
        exact (ha.congr (fun l hl => cv _ ⟨hl.1,fun x hx =>
          inc j N x (by omega) (hl.2 _ hx)⟩)).trans he
  obtain ⟨a,e,f,ha,_,_,_,small,he⟩ := step N le_rfl
  exact one_ne_zero (he.symm.trans (ha f fun l hl => small l hl (lim l hl)))

end Action
open Fin.NatCast
abbrev Supp (p n : ℕ) := Fin n → Set (Fin p)
variable {n : ℕ}
def Good (j : ℕ) (s : Supp p n) : Prop :=
  (∀ b, (s b).Nonempty) ∧ ∀ σ : Fin n → Fin p, (∀ b, σ b ∈ s b) →
    open_necklace_cuts σ ≤ j


def spin (i : ℕ) (s : Supp p n) : Supp p n := fun b a => a - (i : Fin p) ∈ s b

lemma spin_add (i j : ℕ) (s : Supp p n) : spin i (spin j s) = spin (i+j) s := by
  funext b; ext a
  change a - (i : Fin p) - (j : Fin p) ∈ s b ↔ a - ((i+j:ℕ) : Fin p) ∈ s b
  rw [Nat.cast_add, sub_sub]

lemma spin_zero : spin (p := p) (n := n) 0 = id := by
  funext s b; ext i; change i - ((_ : ℕ) : Fin p) ∈ s b ↔ i ∈ s b; simp

lemma spin_period : spin (p := p) (n := n) p = id := by
  funext s b; ext i; change i - ((_ : ℕ) : Fin p) ∈ s b ↔ i ∈ s b; simp

lemma spin_mono (i : ℕ) : Monotone (spin (p := p) (n := n) i) := by
  intro s t h b a ha
  exact h b ha

lemma spin_good {j : ℕ} (i : ℕ) (s : Supp p n) (h : Good j s) : Good j (spin i s) := by
  constructor
  · intro b
    obtain ⟨a,ha⟩ := h.1 b
    exact ⟨a+(i:Fin p),show a+(i:Fin p)-(i:Fin p) ∈ s b by simpa⟩
  intro σ hσ
  simpa [open_necklace_cuts] using h.2 (fun b => σ b - (i:Fin p)) hσ

def patch (s : Supp p n) (r : ℕ) (join : Bool) : Supp p n := fun b =>
  if b.val < r then {0} else if b.val = r ∧ join then insert 0 (s b) else s b

lemma patch_mono (r : ℕ) (j : Bool) : Monotone (fun s : Supp p n => patch s r j) := by
  intro s t h b
  simp only [patch]
  split_ifs
  · exact le_rfl
  · exact Set.insert_subset_insert (h b)
  · exact h b

lemma constGood (j : ℕ) : Good j (fun _ : Fin n => ({0} : Set (Fin p))) := by
  refine ⟨fun _ => ⟨0,rfl⟩,?_⟩
  intro σ h
  have : σ = (fun _ => 0) := funext fun i => h i
  subst σ
  simp [open_necklace_cuts]

lemma bump (σ τ : Fin n → Fin p) (r : ℕ)
    (h : ∀ b, τ b = if b.val < r then 0 else σ b) :
    open_necklace_cuts τ ≤ open_necklace_cuts σ + 1 := by
  classical
  unfold open_necklace_cuts
  let A := Finset.univ.filter (fun i : Fin n => i.val + 1 = r)
  have ha : A.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    exact Fin.ext (Nat.add_right_cancel ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm))
  refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ A)
    (Nat.add_le_add_left ha _))
  intro i hi
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  by_cases h' : i.val + 1 = r
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h'⟩)
  apply Finset.mem_union_left
  apply Finset.mem_filter.mpr
  refine ⟨hi,?_⟩
  split at hc
  · rename_i hlt
    rw [dif_pos hlt]
    rw [h,h] at hc
    dsimp only at hc
    split_ifs at hc <;> first | exact hc | contradiction | omega
  · contradiction

lemma patch_good {j : ℕ} (s : Supp p n) (hs : Good j s) (r : ℕ) (join : Bool) :
    Good (j+1) (patch s r join) := by
  constructor
  · intro b
    simp only [patch]
    split_ifs
    · exact ⟨0,rfl⟩
    · exact ⟨0,Set.mem_insert _ _⟩
    · exact hs.1 _
  intro τ hτ
  classical
  let σ := fun b => if h : τ b ∈ s b then τ b else (hs.1 b).choose
  have hσ : ∀ b, σ b ∈ s b := by
    intro b
    dsimp [σ]
    split
    · assumption
    · exact (hs.1 b).choose_spec
  have hsτ : ∀ b, τ b ∈ s b → σ b = τ b := by
    intro b hb; simp [σ,hb]
  have hrep : ∃ q : ℕ, r ≤ q ∧ q ≤ r+1 ∧
      (∀ b, τ b = if b.val < q then 0 else σ b) := by
    by_cases he : ∃ b, b.val = r ∧ τ b ∉ s b
    · obtain ⟨b,hb,hnb⟩ := he
      refine ⟨r+1,by omega,le_rfl,?_⟩
      intro i
      have hi := hτ i
      dsimp [patch] at hi
      by_cases hh : i.val = r
      · have hie : i = b := Fin.ext (hh.trans hb.symm)
        subst i
        rw [if_pos (by omega)]
        split_ifs at hi <;> simp_all only [Set.mem_insert_iff,Set.mem_singleton_iff] <;> tauto
      · split_ifs at hi ⊢ <;> first | exact hi | exact (hsτ _ hi).symm | omega
    · push Not at he
      refine ⟨r,le_rfl,by omega,?_⟩
      intro i
      have hi := hτ i
      dsimp [patch] at hi
      split_ifs at hi ⊢
      · exact hi
      · exact (hsτ i (he i (by grind))).symm
      · exact (hsτ i hi).symm
  obtain ⟨q,hrq,hqr,hq⟩ := hrep
  exact (bump σ τ q hq).trans (Nat.add_le_add_right (hs.2 σ hσ) 1)

lemma patch_fill (j : ℕ) (a : Ch p (Supp p n)) (ha : Lives (Good j) a) (hc : Cycle a) :
    Bounds (Good (j+1)) a := by
  let f (r : ℕ) (s : Supp p n) := patch s r false
  let u (r : ℕ) (s : Supp p n) := patch s r true
  have sub : ∀ r, f r ≤ u r ∧ f (r+1) ≤ u r := by
    intro r
    constructor
    · intro s b i hi
      simp only [u,f,patch] at hi ⊢
      split_ifs at hi ⊢ <;> simp_all only [Set.mem_singleton_iff, Set.mem_insert_iff] <;> tauto
    · intro s b i hi
      rcases lt_trichotomy b.val r with h|h|h
      · have h' : b.val < r+1 := by omega
        simpa [f,u,patch,h,h'] using hi
      · have hi' : i = 0 := by simpa [f,patch,h] using hi
        subst i
        simp [u,patch,h]
      · have h' : ¬b.val < r+1 := by omega
        simpa [u,f,patch,h',h.ne',not_lt.mpr h.le] using hi
  have step : ∀ r, Bounds (Good (j+1)) (push (f (r+1)) a) → Bounds (Good (j+1)) (push (f r) a) := by
    intro r hr
    have h1 := slide (patch_mono _ _) (patch_mono _ _) (fun x hx => patch_good x hx _ _)
      (fun x hx => patch_good x hx _ _) (sub r).1 ha hc
    have h2 := slide (patch_mono _ _) (patch_mono _ _) (fun x hx => patch_good x hx _ _)
      (fun x hx => patch_good x hx _ _) (sub r).2 ha hc
    have he : push (f (r+1)) a - (push (u r) a - push (f r) a -
        (push (u r) a - push (f (r+1)) a)) = push (f r) a := by abel
    rw [← he]
    exact hr.sub (h1.sub h2)
  have hh : ∀ i, i ≤ n → Bounds (Good (j+1)) (push (f (n-i)) a) := by
    intro i
    induction i with
    | zero =>
      intro _
      have he : f (n-0) = (fun _ => fun _ => {0}) := by
        funext s b; simp [f,patch,b.isLt]
      rw [he]
      exact bounds_const (constGood _) ha hc
    | succ i ih =>
      intro hi
      apply step
      rw [show n - (i+1) + 1 = n - i by omega]
      exact ih (by omega)
  have ht := hh n le_rfl
  have he : f (n-n) = id := by
    funext s b; simp [f,patch]
  rw [he, show push id a = a by
    apply AddMonoidHom.ext
    intro w
    change a (fun l => w (l.map id)) = a w
    simp] at ht
  exact ht

lemma good_up (j : ℕ) (s : Supp p n) (h : Good j s) : Good (j+1) s := by
  exact ⟨h.1,fun σ hσ => (h.2 σ hσ).trans (by omega)⟩

def orbit : Action p (Good (n := n) (p := p)) where
  g := spin
  zero := spin_zero
  cycle := spin_period
  plus := spin_add
  mono := spin_mono
  stable := fun _ => spin_good

variable {k : ℕ}

def fiber (T : Finset (Fin k × Fin p)) (a : Fin k) : Finset (Fin p) :=
  univ.filter fun i => (a,i) ∈ T

def tags (T : Finset (Fin k × Fin p)) := T.image Prod.fst
def rotate (i : ℕ) (v : Fin k × Fin p) : Fin k × Fin p := (v.1,v.2+(i:Fin p))
def weight (T : Finset (Fin k × Fin p)) : R :=
  if h : (tags T).Nonempty then
    let J := fiber T ((tags T).min' h)
    if 0 ∈ J then (J.card : R)⁻¹ else 0
  else 0

lemma rot_tags (T : Finset (Fin k × Fin p)) (i : ℕ) :
    tags (T.image (rotate i)) = tags T := by
  simp [tags,image_image,Function.comp_def,rotate]

lemma rot_fiber (T : Finset (Fin k × Fin p)) (a : Fin k) (i : ℕ) :
    fiber (T.image (rotate i)) a = (fiber T a).image (· + (i : Fin p)) := by
  ext b
  simp [fiber,rotate,Prod.ext_iff]
  constructor
  · rintro ⟨d,hd,rfl⟩
    simpa using hd
  · exact fun h => ⟨_,h,by simp⟩

lemma weight_rot (T : Finset (Fin k × Fin p)) (h : (tags T).Nonempty) (i : ℕ) :
    weight (T.image (rotate i)) =
      if -(i : Fin p) ∈ fiber T ((tags T).min' h)
      then ((fiber T ((tags T).min' h)).card : R)⁻¹ else 0 := by
  unfold weight
  simp only [rot_tags,dif_pos h,rot_fiber,card_image_of_injective _ (add_left_injective _)]
  simp [eq_neg_iff_add_eq_zero, add_eq_zero_iff_eq_neg]

lemma weight_orbit [Fact p.Prime] (T : Finset (Fin k × Fin p)) (h : T.Nonempty)
    (absent : ∀ a, ∃ i, (a,i) ∉ T) :
    ∑ i ∈ range p, weight (T.image (rotate i)) = (1 : R) := by
  have ht : (tags T).Nonempty := h.image _
  let a := (tags T).min' ht
  let J := fiber T a
  have pos : 0 < J.card := by
    have he := min'_mem _ ht
    obtain ⟨⟨x,y⟩,hy,hxy⟩ := mem_image.mp he
    change x = a at hxy
    subst x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  have lt : J.card < p := by
    obtain ⟨i,hi⟩ := absent a
    have hj : J ⊂ (univ : Finset (Fin p)) := by
      refine ⟨subset_univ _,fun he => hi ?_⟩
      exact (mem_filter.mp (he (mem_univ i))).2
    simpa using card_lt_card hj
  have nz : (J.card : R) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun he => lt.not_ge (Nat.le_of_dvd pos he)
  simp_rw [weight_rot T ht]
  let f : Fin p → R := fun i => if i ∈ J then (J.card : R)⁻¹ else 0
  calc
    _ = ∑ i : Fin p, f (-i) := by
      simpa using (Fin.sum_univ_eq_sum_range (fun m => f (-(m : Fin p))) p).symm
    _ = ∑ i : Fin p, f i := Equiv.sum_comp (Equiv.neg (Fin p)) f
    _ = 1 := by
      unfold f
      rw [← sum_filter]
      have hj : univ.filter (fun i => i ∈ J) = J := by ext; simp
      rw [hj,sum_const,nsmul_eq_mul,mul_inv_cancel₀ nz]

lemma keys_bound (T : Finset (Fin k × Fin p))
    (absent : ∀ a, ∃ i, (a,i) ∉ T) : T.card ≤ (p-1)*k := by
  have count (a : Fin k) : (T.filter fun v => v.1 = a).card ≤ p-1 := by
    obtain ⟨i,hi⟩ := absent a
    let u := T.filter fun v => v.1 = a
    have inj : Set.InjOn Prod.snd (↑u : Set (Fin k × Fin p)) := by
      intro x hx y hy eq
      exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
    have sub : u.image Prod.snd ⊆ univ.erase i := by
      intro j hj
      obtain ⟨⟨b,d⟩,hd,rfl⟩ := mem_image.mp hj
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro he
      exact hi (by simpa [show b = a from (mem_filter.mp hd).2,show d = i from he]
        using (mem_filter.mp hd).1)
    rw [← card_image_of_injOn inj]
    simpa using card_le_card sub
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (s := T) (fun _ _ => mem_univ _)]
  exact (sum_le_sum fun i _ => count i).trans (by simp [Nat.mul_comm])

lemma rot_keys {N : ℕ} (c : Supp p n → Fin k × Fin p)
    (hc : ∀ s, Good N s → ∀ i, c (spin i s) = rotate i (c s))
    (l : List (Supp p n)) (hl : Valid (Good N) l) (i : ℕ) :
    keys c (orbit.slideList i l) = (keys c l).image (rotate i) := by
  ext z
  simp only [keys,Action.slideList,orbit,List.mem_toFinset,List.mem_map,mem_image]
  constructor
  · rintro ⟨x,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨c s,⟨s,hs,rfl⟩,(hc s (hl.2 _ hs) i).symm⟩
  · rintro ⟨x,⟨s,hs,rfl⟩,rfl⟩
    exact ⟨spin i s,⟨s,hs,rfl⟩,hc s (hl.2 _ hs) i⟩


end
end NeckCyclic

open NeckCyclic Finset Fin.NatCast in
theorem necklace_prime_label_chain {n p k : ℕ} [NeZero p] [Fact p.Prime]
    (c : (Fin n → Set (Fin p)) → Fin k × Fin p)
    (hc : ∀ s, (∀ b, (s b).Nonempty) →
      (∀ σ : Fin n → Fin p, (∀ b, σ b ∈ s b) → open_necklace_cuts σ ≤ (p-1)*k) →
      ∀ i : Fin p, c (fun b a => a - i ∈ s b) = ((c s).1, (c s).2 + i)) :
    ∃ (t : Fin k) (s : Fin p → Fin n → Set (Fin p)),
      (∀ i b, (s i b).Nonempty) ∧
      (∀ i (σ : Fin n → Fin p), (∀ b, σ b ∈ s i b) → open_necklace_cuts σ ≤ (p-1)*k) ∧
      (∀ i j, s i ≤ s j ∨ s j ≤ s i) ∧ (∀ i, c (s i) = (t,i)) := by
  let N := (p-1)*k
  have hc' : ∀ s, Good N s → ∀ i, c (spin i s) = rotate i (c s) :=
    fun s hs => fun i => hc s hs.1 hs.2 (i:Fin p)
  by_contra hn
  have absent (l : List (Supp p n)) (hl : Valid (Good N) l) (a : Fin k) :
      ∃ i, (a,i) ∉ keys c l := by
    by_contra! h
    have he : ∀ i, ∃ s ∈ l, c s = (a,i) := by
      intro i; exact List.mem_map.mp (List.mem_toFinset.mp (h i))
    choose s hs ec using he
    apply hn
    refine ⟨a,s,fun i => (hl.2 _ (hs i)).1,fun i => (hl.2 _ (hs i)).2,?_,ec⟩
    intro i j
    suffices ∀ x ∈ l, ∀ y ∈ l, x ≤ y ∨ y ≤ x from this _ (hs i) _ (hs j)
    have ht := hl.1
    clear hs ec s h hl
    induction l with
    | nil => simp
    | cons x t ih =>
      obtain ⟨hv,ht⟩ := List.pairwise_cons.mp ht
      intro u hu v hvs
      rcases List.mem_cons.mp hu with rfl|hrest <;> rcases List.mem_cons.mp hvs with rfl|hv'
      · exact Or.inl le_rfl
      · exact Or.inl (hv _ hv')
      · exact Or.inr (hv _ hrest)
      · exact ih ht _ hrest _ hv'
  let μ : Co p (Supp p n) := fun l => weight (keys c l)
  refine orbit.obstruction (N := N) μ c ⟨_,constGood _⟩
    (fun _ _ _ hj hs => ⟨hs.1,fun σ hσ => (hs.2 σ hσ).trans hj⟩) patch_fill ?_ ?_ ?_
    (fun l hl => keys_bound _ (absent l hl))
  · intro l hl hn
    have h : (keys c l).Nonempty := by
      obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hn
      exact ⟨c x, by simp [keys]⟩
    simp only [Action.tr,μ,rot_keys c hc' l hl]
    exact weight_orbit _ h (absent _ hl)
  · intro l t hl ht he i
    unfold μ
    rw [rot_keys c hc' t (hl.sublist ht),rot_keys c hc' l hl,he]
  · intro l hl i
    rw [rot_keys c hc' _ hl]
    exact card_image_le
