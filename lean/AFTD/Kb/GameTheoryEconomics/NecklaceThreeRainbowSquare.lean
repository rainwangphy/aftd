import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklaceHighCountsRealization
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.GameTheoryEconomics.IsFairNecklaceSplitting
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.Tcs.CslibCCSActCoSymm

/-!
# necklace_three_rainbow_square

Topic: fair_division   Node: 09ebee22219e

Provenance: original. Related work: OP-3243, arXiv:2612.09956 Conjecture 1.2 and Section 6.2. A discrete local obstruction for three recipients. Compare the combinatorial necklace proof arXiv:2003.11974 and cyclic chain calculations arXiv:0710.0050.

Let n and k be natural numbers and color a map from the n ordered beads into k colors, such that every color count is divisible by three. Suppose L labels every assignment of beads to the three recipients 0,1,2 by one of the three recipients. Adding one modulo three to every letter of any assignment adds one modulo three to its label. Then there are nonempty sets s(i) of allowed recipients, one per bead, with the following properties. Every assignment x choosing a recipient from s(i) at each position i has at most 2(k+1) adjacent changes on the open line. For every such x, changing just its letter at any one position i with at least two allowed recipients to any of the three recipients gives at most 2(k+1)+1 adjacent changes. There are four assignments a,b,c,d using these sets, each fair (each color occurs equally often for every recipient). Consecutive assignments in the cycle a,b,c,d,a differ at no more than three positions. Their labels satisfy L(a)=L(b) and L(a), L(c), L(d) are pairwise distinct. The four assignments need not be distinct.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
namespace NeckPrism
noncomputable section
abbrev R := ZMod 3
abbrev Co (X : Type) := List X → R
abbrev Ch (X : Type) := Co X →+ R
variable {X : Type}

def d (f : Co X) : Co X
  | [] => 0
  | x::xs => f xs - d (fun l => f (x::l)) xs

lemma dsub (a b : Co X) (t : List X) : d (a-b) t = d a t - d b t := by
  induction t generalizing a b with
  | nil => simp [d]
  | cons y t ih =>
    simp only [d, Pi.sub_apply]
    rw [show (fun l => a (y::l) - b (y::l)) =
        (fun l => a (y::l)) - (fun l => b (y::l)) from rfl, ih]
    abel

lemma dd (f : Co X) : d (d f) = 0 := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    rw [d]
    have he : (fun t => d f (x::t)) = f - d (fun t => f (x::t)) := by
      funext t; rfl
    rw [he, dsub, ih]; simp

lemma dmap (u : X → X) (a : Co X) (t : List X) :
    d (fun s => a (s.map u)) t = d a (t.map u) := by
  induction t generalizing a with
  | nil => rfl
  | cons y t ih =>
    simp only [List.map_cons, d]
    rw [ih (fun l => a (u y::l))]

def K (u v : X → X) (f : Co X) : Co X
  | [] => 0
  | x::xs => f (u x :: v x :: xs.map v) - K u v (fun l => f (u x :: l)) xs

lemma Ksub (u v : X → X) (a b : Co X) (t : List X) :
    K u v (a-b) t = K u v a t - K u v b t := by
  induction t generalizing a b with
  | nil => simp [K]
  | cons x t ih =>
    simp only [K, Pi.sub_apply]
    rw [show (fun l => a (u x :: l) - b (u x :: l)) =
        (fun l => a (u x :: l)) - (fun l => b (u x :: l)) from rfl, ih]
    abel

lemma prism (u v : X → X) (f : Co X) (l : List X) :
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

def push (u : X → X) (a : Ch X) : Ch X where
  toFun f := a fun l => f (l.map u)
  map_zero' := map_zero a
  map_add' f g := map_add a (fun l => f (l.map u)) (fun l => g (l.map u))

def tube (u v : X → X) (a : Ch X) : Ch X where
  toFun f := a (K u v f)
  map_zero' := by
    have : K u v (0 : Co X) = 0 := by
      funext t
      simpa using Ksub u v (0 : Co X) 0 t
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
def Lives (P : X → Prop) (a : Ch X) : Prop :=
  ∀ f : Co X, (∀ l, Valid P l → f l = 0) → a f = 0
def Cycle (a : Ch X) : Prop := ∀ f, a (d f) = 0

lemma valid_map {P Q : X → Prop} {u : X → X} (hu : Monotone u)
    (h : ∀ x, P x → Q (u x)) {l : List X} (hl : Valid P l) : Valid Q (l.map u) := by
  constructor
  · exact List.pairwise_map.mpr (hl.1.imp fun a => hu a)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x (hl.2 x hx)

lemma lives_push {P Q : X → Prop} {u : X → X} (hu : Monotone u)
    (h : ∀ x, P x → Q (u x)) {a : Ch X} (ha : Lives P a) : Lives Q (push u a) := by
  intro f hf
  exact ha _ fun l hl => hf _ (valid_map hu h hl)

lemma lives_tube {P Q : X → Prop} {u v : X → X} (hu : Monotone u) (hv : Monotone v)
    (huq : ∀ x, P x → Q (u x)) (hvq : ∀ x, P x → Q (v x)) (huv : u ≤ v)
    {a : Ch X} (ha : Lives P a) : Lives Q (tube u v a) := by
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

def Bounds (P : X → Prop) (a : Ch X) : Prop :=
  ∃ b : Ch X, Lives P b ∧ ∀ f, b (d f) = a f

lemma Lives.sub {P : X → Prop} {a b : Ch X} (ha : Lives P a) (hb : Lives P b) :
    Lives P (a-b) := by
  intro f hf
  simp [ha f hf,hb f hf]

lemma Lives.add {P : X → Prop} {a b : Ch X} (ha : Lives P a) (hb : Lives P b) :
    Lives P (a+b) := by
  intro f hf
  simp [ha f hf,hb f hf]

lemma Bounds.sub {P : X → Prop} {a b : Ch X} (ha : Bounds P a) (hb : Bounds P b) :
    Bounds P (a-b) := by
  obtain ⟨u,hu,eu⟩ := ha
  obtain ⟨v,hv,ev⟩ := hb
  exact ⟨u-v,hu.sub hv,fun f => by simp [eu,ev]⟩

lemma slide {P Q : X → Prop} {u v : X → X} (hu : Monotone u) (hv : Monotone v)
    (huq : ∀ x, P x → Q (u x)) (hvq : ∀ x, P x → Q (v x)) (huv : u ≤ v)
    {a : Ch X} (ha : Lives P a) (hc : Cycle a) :
    Bounds Q (push v a - push u a) := by
  refine ⟨tube u v a, lives_tube hu hv huq hvq huv ha, fun f => ?_⟩
  have hz : K u v (d f) + d (K u v f) =
      (fun l => f (l.map v)) - (fun l => f (l.map u)) := by
    funext l; exact prism u v f l
  have hh := congrArg a hz
  rw [map_add,map_sub,hc,add_zero] at hh
  exact hh

lemma bounds_const {P Q : X → Prop} {x : X} (hx : Q x) {a : Ch X} (ha : Lives P a)
    (hc : Cycle a) : Bounds Q (push (fun _ => x) a) := by
  let v := fun _ : X => x
  let b : Ch X := {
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

def pt (c : X → R) (f : Co X) : Co X
  | [] => 0
  | x::l => c x * f (x::l)

def edge (B : X → X → R) (f : Co X) : Co X
  | x :: y :: l => B x y * f (y::l)
  | _ => 0

lemma dmul (r : R) (a : Co X) (l : List X) :
    d (fun t => r * a t) l = r * d a l := by
  induction l generalizing a with
  | nil => simp [d]
  | cons x l ih =>
    simp only [d]
    rw [ih (fun t => a (x::t)), mul_sub]

lemma dpt (c : X → R) {f : Co X} (hf : d f = 0) (x y : X) (l : List X) :
    d (pt c f) (x::y::l) = (c y - c x) * f (y::l) := by
  have hz : f (y::l) - d (fun t => f (x::t)) (y::l) = 0 := congrFun hf (x::y::l)
  rw [d, show (fun t => pt c f (x::t)) = (fun t => c x * f (x::t)) from rfl,
    dmul (a := fun t => f (x::t)), ← sub_eq_zero.mp hz, pt, sub_mul]

lemma dedge (B : X → X → R) {f : Co X} (hf : d f = 0) (x y z : X) (l : List X) :
    d (edge B f) (x::y::z::l) = (B y z - B x z + B x y) * f (z::l) := by
  have hz : f (z::l) - d (fun t => f (y::t)) (z::l) = 0 := congrFun hf (y::z::l)
  rw [d, d]
  simp only [edge]
  rw [dmul (a := fun t => f (y::t)), ← sub_eq_zero.mp hz]
  ring

def tower (B : X → X → R) : ℕ → Co X
  | 0 => fun l => if l.length = 1 then 1 else 0
  | m+1 => d (edge B (tower B m))

lemma closed (B : X → X → R) (m : ℕ) : d (tower B m) = 0 := by
  cases m with
  | succ m => exact dd _
  | zero =>
    have h : tower B 0 = d (fun l => if l.length = 0 then 1 else 0) := by
      funext l
      cases l with
      | nil => simp [d,tower]
      | cons x t =>
        have hh : (fun s : List X => if (x::s).length = 0 then (1:R) else 0) = 0 := by
          funext s; simp
        have hz : d (0 : Co X) t = 0 := by simpa using dsub (0 : Co X) 0 t
        rw [d,hh,hz]
        simp [tower]
    rw [h,dd]

lemma tower_nil (B : X → X → R) (m : ℕ) : tower B m [] = 0 := by
  cases m <;> simp [tower,d]

lemma tower_one (B : X → X → R) (m : ℕ) (x : X) : tower B (m+1) [x] = 0 := by
  simp [tower,d,edge]
lemma tower_two (B : X → X → R) (m : ℕ) (x y : X) : tower B (m+1) [x,y] = 0 := by
  simp [tower,d,edge]
lemma tower_three (B : X → X → R) (m : ℕ) (x y z : X) (l : List X) :
    tower B (m+1) (x::y::z::l) = (B y z - B x z + B x y) * tower B m (z::l) :=
  dedge B (closed B m) x y z l

structure Data (P : X → Prop) (g : X → X) (c : X → R) (B : X → X → R) : Prop where
  gm : Monotone g
  gp : ∀ x, P x → P (g x)
  eqv : ∀ x, P x → c (g x) = c x + 1
  norm : ∀ x y, P x → P y → x ≤ y →
    B (g (g x)) (g (g y)) + B (g x) (g y) + B x y = c y - c x
  inv : ∀ x y z, P x → P y → P z → x ≤ y → y ≤ z →
    B (g y) (g z) - B (g x) (g z) + B (g x) (g y) = B y z - B x z + B x y

variable {P : X → Prop} {g : X → X} {c : X → R} {B : X → X → R}

lemma Valid.cons {x : X} {l : List X} (hl : Valid P (x::l)) :
    P x ∧ Valid P l ∧ ∀ z ∈ l, x ≤ z :=
  ⟨hl.2 x (by simp), ⟨(List.pairwise_cons.mp hl.1).2,fun y hy => hl.2 _ (by simp [hy])⟩,
    (List.pairwise_cons.mp hl.1).1⟩

lemma Data.tinv (h : Data P g c B) (m : ℕ) (l : List X) (hl : Valid P l) :
    tower B m (l.map g) = tower B m l := by
  induction m generalizing l with
  | zero => simp [tower]
  | succ m ih =>
    match l with
    | [] => simp [tower_nil]
    | [x] => simp [tower_one]
    | [x,y] => simp [tower_two]
    | x::y::z::l =>
      obtain ⟨hx,hyz,hxy⟩ := hl.cons
      obtain ⟨hy,hzl,hyz⟩ := hyz.cons
      simp only [List.map_cons,tower_three]
      rw [h.inv _ _ _ hx hy hzl.cons.1 (hxy y (by simp)) (hyz z (by simp))]
      exact congrArg (fun r => (B y z - B x z + B x y) * r) (ih (z::l) hzl)

lemma Data.inc (h : Data P g c B) (m : ℕ) (l : List X) (hl : Valid P l) :
    pt c (tower B m) (l.map g) - pt c (tower B m) l = tower B m l := by
  cases l with
  | nil => simp [pt,tower_nil]
  | cons x l =>
    simp only [List.map_cons,pt,h.eqv x hl.cons.1]
    rw [show tower B m (g x::l.map g) = tower B m (x::l) from h.tinv m (x::l) hl]
    ring

lemma Data.trace (h : Data P g c B) (m : ℕ) (l : List X) (hl : Valid P l) :
    edge B (tower B m) ((l.map g).map g) + edge B (tower B m) (l.map g) +
    edge B (tower B m) l = d (pt c (tower B m)) l := by
  match l with
  | [] => simp [edge,d]
  | [x] => simp [edge,d,pt]
  | x::y::l =>
    rw [dpt c (closed B m)]
    obtain ⟨hx,hyl,hxy⟩ := hl.cons
    have h1 := h.tinv m _ hyl
    have h2 := h.tinv m _ (valid_map h.gm h.gp hyl)
    simp only [List.map_cons,edge] at h1 h2 ⊢
    rw [h2,h1,← add_mul,← add_mul, h.norm x y hx hyl.cons.1 (hxy _ (by simp))]

lemma Lives.congr {a : Ch X} (ha : Lives P a) {f w : Co X}
    (h : ∀ l, Valid P l → f l = w l) : a f = a w := by
  have hz := ha (f-w) (fun l hl => sub_eq_zero.mpr (h l hl))
  rwa [map_sub,sub_eq_zero] at hz

lemma push_d (g : X → X) (a : Ch X) (f : Co X) :
    push g a (d f) = a (d (fun l => f (l.map g))) := by
  change a (fun l => d f (l.map g)) = _
  exact congrArg a (funext fun l => (dmap g f l).symm)

lemma push3 (hg : ∀ x, g (g (g x)) = x) (a : Ch X) : push g (push g (push g a)) = a := by
  have he : (g ∘ (g ∘ g)) = id := funext hg
  apply AddMonoidHom.ext
  intro f
  change a (fun l => f (((l.map g).map g).map g)) = a f
  simp only [List.map_map,he,List.map_id_fun,id_eq]

lemma eval_even {S : ℕ → X → Prop} (base : ∃ x, S 0 x)
    (up : ∀ j x, S j x → S (j+1) x)
    (fill : ∀ j a, Lives (S j) a → Cycle a → Bounds (S (j+1)) a)
    (hg : ∀ x, g (g (g x)) = x) (hs : ∀ j x, S j x → S j (g x))
    (m : ℕ) (h : Data (S (2*m)) g c B) :
    ∃ a : Ch X, Lives (S (2*m)) a ∧ Cycle (push g a - a) ∧ a (tower B m) = 1 := by
  induction m with
  | zero =>
    obtain ⟨x,hx⟩ := base
    let a : Ch X := {
      toFun := fun f => f [x]
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
    refine ⟨a,fun f hf => hf _ ⟨by simp,by simpa using hx⟩,?_,by simp [a,tower]⟩
    intro f
    change d f ([x].map g) - d f [x] = 0
    simp [d]
  | succ m ih =>
    rw [Nat.mul_succ] at h ⊢
    have hu : ∀ x, S (2*m) x → S (2*m+2) x := fun x hx => up _ _ (up _ _ hx)
    obtain ⟨a,ha,hca,he⟩ := ih ⟨h.gm,hs _,fun x hx => h.eqv x (hu x hx),
      fun x y hx hy => h.norm x y (hu _ hx) (hu _ hy),
      fun x y z hx hy hz => h.inv x y z (hu _ hx) (hu _ hy) (hu _ hz)⟩
    obtain ⟨b,hb,eb⟩ := fill _ _ ((lives_push h.gm (hs _) ha).sub ha) hca
    have hb' := lives_push h.gm (hs _) hb
    have hb'' := lives_push h.gm (hs _) hb'
    have en : ∀ f, (push g (push g b) + push g b + b) (d f) = 0 := by
      intro f
      simp only [AddMonoidHom.add_apply,push_d,eb,AddMonoidHom.sub_apply]
      change (push g (push g (push g a)) f - push g (push g a) f) +
        (push g (push g a) f - push g a f) + (push g a f - a f) = 0
      rw [push3 hg]
      abel
    obtain ⟨w,hw,ew⟩ := fill _ _ ((hb''.add hb').add hb) en
    refine ⟨w,hw,?_,?_⟩
    · intro f
      rw [AddMonoidHom.sub_apply,push_d,ew,ew]
      change (push g (push g (push g b)) f + push g (push g b) f + push g b f) -
        (push g (push g b) f + push g b f + b f) = 0
      rw [push3 hg]
      abel
    · rw [tower, ew]
      let e := edge B (tower B m)
      let p := pt c (tower B m)
      have et : b ((fun l => e ((l.map g).map g)) + (fun l => e (l.map g)) + e) = b (d p) := by
        apply hb.congr
        exact fun l hl => h.trace m l ⟨hl.1,fun x hx => up _ _ (hl.2 _ hx)⟩
      have ei : a ((fun l => p (l.map g)) - p) = a (tower B m) := by
        apply ha.congr
        exact fun l hl => h.inc m l ⟨hl.1,fun x hx => hu _ (hl.2 _ hx)⟩
      rw [map_add,map_add,eb] at et
      rw [map_sub,he] at ei
      exact et.trans ei

lemma obstruction {S : ℕ → X → Prop} (base : ∃ x, S 0 x)
    (up : ∀ j x, S j x → S (j+1) x)
    (fill : ∀ j a, Lives (S j) a → Cycle a → Bounds (S (j+1)) a)
    (hg : ∀ x, g (g (g x)) = x) (hs : ∀ j x, S j x → S j (g x))
    (m : ℕ) (h : Data (S (2*m)) g c B)
    (tag : X → ℕ) (ht : ∀ x, S (2*m) x → tag x < m)
    (hm : ∀ x y, S (2*m) x → S (2*m) y → x ≤ y → tag x ≤ tag y)
    (flat : ∀ x y z, S (2*m) x → S (2*m) y → S (2*m) z → x ≤ y → y ≤ z →
      tag x = tag z → B y z - B x z + B x y = 0) : False := by
  obtain ⟨a,ha,_,e⟩ := eval_even base up fill hg hs m h
  have vanish : ∀ j x l, Valid (S (2*m)) (x::l) → m ≤ j + tag x → tower B j (x::l) = 0 := by
    intro j
    induction j with
    | zero =>
      intro x l hl hj
      have := ht _ hl.cons.1
      omega
    | succ j ih =>
      intro x l hl hj
      match l with
      | [] => exact tower_one _ _ _
      | [y] => exact tower_two _ _ _ _
      | y::z::l =>
        obtain ⟨hx,hl,hxy⟩ := hl.cons
        obtain ⟨hy,hzl,hyz⟩ := hl.cons
        have hz := hzl.cons.1
        have hxz := hm x z hx hz (hxy _ (by simp))
        rw [tower_three]
        by_cases he : tag x = tag z
        · rw [flat _ _ _ hx hy hz (hxy _ (by simp)) (hyz _ (by simp)) he,zero_mul]
        · rw [ih _ _ hzl (by omega),mul_zero]
  have hz := ha (tower B m) (by
    intro l hl
    cases l with
    | nil => exact tower_nil _ _
    | cons x l => exact vanish _ _ _ hl (by omega))
  exact one_ne_zero (e.symm.trans hz)


abbrev Supp (n : ℕ) := Fin n → Set (Fin 3)
variable {n : ℕ}
def Good (j : ℕ) (s : Supp n) : Prop :=
  (∀ b, (s b).Nonempty) ∧ ∀ σ : Fin n → Fin 3, (∀ b, σ b ∈ s b) →
    open_necklace_cuts σ ≤ j ∧
    ∀ b, (s b).Nontrivial → ∀ i : Fin 3, open_necklace_cuts (Function.update σ b i) ≤ j + 1

def rot (s : Supp n) : Supp n := fun b i => i - 1 ∈ s b

lemma rot3 (s : Supp n) : rot (rot (rot s)) = s := by
  funext b; ext i
  change i - 1 - 1 - 1 ∈ s b ↔ i ∈ s b
  rw [show i - 1 - 1 - 1 = i by fin_cases i <;> decide]

lemma mono_rot : Monotone (@rot n) := by
  intro s t h b i hi
  exact h b hi

lemma rotGood {j : ℕ} (s : Supp n) (h : Good j s) : Good j (rot s) := by
  have he : ∀ σ : Fin n → Fin 3, open_necklace_cuts (fun i => σ i - 1) = open_necklace_cuts σ := by
    intro σ; simp [open_necklace_cuts]
  constructor
  · intro b
    obtain ⟨i,hi⟩ := h.1 b
    exact ⟨i+1,show i+1-1 ∈ s b by simpa⟩
  intro σ hσ
  obtain ⟨h1,h2⟩ := h.2 (fun i => σ i-1) hσ
  refine ⟨by rwa [he] at h1,?_⟩
  intro b hn i
  obtain ⟨u,hu,v,hv,huv⟩ := hn
  have hh := h2 b ⟨u-1,hu,v-1,hv,by simpa⟩ (i-1)
  rw [← he]
  convert hh using 2
  funext z
  by_cases hz : z = b <;> simp [hz]

def patch (s : Supp n) (r : ℕ) (join : Bool) : Supp n := fun b =>
  if b.val < r then {0} else if b.val = r ∧ join then insert 0 (s b) else s b

lemma patch_mono (r : ℕ) (j : Bool) : Monotone (fun s : Supp n => patch s r j) := by
  intro s t h b
  simp only [patch]
  split_ifs
  · exact le_rfl
  · exact Set.insert_subset_insert (h b)
  · exact h b

lemma constGood (j : ℕ) : Good j (fun _ : Fin n => ({0} : Set (Fin 3))) := by
  refine ⟨fun _ => ⟨0,rfl⟩,?_⟩
  intro σ h
  have : σ = (fun _ => 0) := funext fun i => h i
  subst σ
  simp [open_necklace_cuts,Set.not_nontrivial_singleton]

lemma bump (σ τ : Fin n → Fin 3) (r : ℕ)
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

lemma bump2 (σ τ : Fin n → Fin 3) (r : ℕ)
    (h : ∀ b, b.val ≠ r → τ b = if b.val < r then 0 else σ b) :
    open_necklace_cuts τ ≤ open_necklace_cuts σ + 1 + 1 := by
  classical
  unfold open_necklace_cuts
  let A := fun q => Finset.univ.filter (fun i : Fin n => i.val + 1 = q)
  have ha : ∀ q, (A q).card ≤ 1 := by
    intro q
    rw [Finset.card_le_one]
    intro i hi j hj
    exact Fin.ext (Nat.add_right_cancel ((Finset.mem_filter.mp hi).2.trans
      (Finset.mem_filter.mp hj).2.symm))
  rw [Nat.add_assoc]
  refine le_trans (Finset.card_le_card ?_) (le_trans (Finset.card_union_le _ (A r ∪ A (r+1)))
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add (ha r) (ha (r+1)))) _))
  intro i hi
  obtain ⟨hi,hc⟩ := Finset.mem_filter.mp hi
  by_cases h' : i.val + 1 = r
  · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hi,h'⟩))
  by_cases h'' : i.val = r
  · exact Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨hi,by omega⟩))
  apply Finset.mem_union_left
  apply Finset.mem_filter.mpr
  refine ⟨hi,?_⟩
  split at hc
  · rename_i hlt
    rw [dif_pos hlt]
    rw [h i h'',h _ h'] at hc
    dsimp only at hc
    split_ifs at hc <;> first | exact hc | contradiction | omega
  · contradiction

lemma patch_good {j : ℕ} (s : Supp n) (hs : Good j s) (r : ℕ) (join : Bool) :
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
  obtain ⟨h1,h2⟩ := hs.2 σ hσ
  refine ⟨(bump σ τ q hq).trans (by omega),?_⟩
  intro b hn i
  have hr : r ≤ b.val := by
    by_contra! hlt
    simp [patch,hlt] at hn
  by_cases he : r = b.val
  · refine le_trans (bump2 σ (Function.update τ b i) r ?_) (by omega)
    intro z hz
    rw [Function.update_of_ne (by intro heq; subst z; omega),hq]
    split_ifs <;> first | rfl | omega
  · have hnb : (s b).Nontrivial := by
      simpa [patch,not_lt.mpr hr,Ne.symm he] using hn
    refine le_trans (bump (Function.update σ b i) (Function.update τ b i) q ?_)
      (Nat.add_le_add_right (h2 b hnb i) 1)
    intro z
    by_cases hzb : z = b
    · subst z; simp [show ¬b.val < q by omega]
    · simp [hzb,hq z]

lemma patch_fill (j : ℕ) (a : Ch (Supp n)) (ha : Lives (Good j) a) (hc : Cycle a) :
    Bounds (Good (j+1)) a := by
  let f (r : ℕ) (s : Supp n) := patch s r false
  let u (r : ℕ) (s : Supp n) := patch s r true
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

lemma good_up (j : ℕ) (s : Supp n) (h : Good j s) : Good (j+1) s := by
  refine ⟨h.1,fun σ hσ => ⟨(h.2 σ hσ).1.trans (by omega),?_⟩⟩
  intro b hb i
  exact ((h.2 σ hσ).2 b hb i).trans (by omega)

end
end NeckPrism

open NeckPrism in
theorem necklace_three_carry_obstruction {n m : ℕ}
    (c : Supp n → ZMod 3) (B : Supp n → Supp n → ZMod 3) (tag : Supp n → ℕ)
    (ht : ∀ x, Good (2*m) x → tag x < m)
    (hm : ∀ x y, Good (2*m) x → Good (2*m) y → x ≤ y → tag x ≤ tag y)
    (hc : ∀ x, Good (2*m) x → c (rot x) = c x + 1)
    (hn : ∀ x y, Good (2*m) x → Good (2*m) y → x ≤ y →
      B (rot (rot x)) (rot (rot y)) + B (rot x) (rot y) + B x y = c y - c x)
    (he : ∀ x y z, Good (2*m) x → Good (2*m) y → Good (2*m) z → x ≤ y → y ≤ z →
      B (rot y) (rot z) - B (rot x) (rot z) + B (rot x) (rot y) = B y z - B x z + B x y)
    (hz : ∀ x y z, Good (2*m) x → Good (2*m) y → Good (2*m) z → x ≤ y → y ≤ z →
      tag x = tag z → B y z - B x z + B x y = 0) : False :=
  obstruction (S := Good) (g := rot) (c := c) (B := B)
    ⟨_, constGood _⟩ good_up patch_fill rot3 (fun _ => rotGood) m
    ⟨mono_rot,rotGood,hc,hn,he⟩ tag ht hm hz


namespace NeckPrism
noncomputable section
open Finset
open scoped Classical
variable {n k : ℕ}

def reach (s : Supp n) (A : Finset (Fin n)) (i : Fin 3) :=
  (A.filter fun b => i ∈ s b).card

def forced (s : Supp n) (A : Finset (Fin n)) (i : Fin 3) :=
  (A.filter fun b => s b ⊆ {i}).card

def ok (s : Supp n) (A : Finset (Fin n)) (q : ℕ) :=
  ∀ i, forced s A i ≤ q ∧ q ≤ reach s A i

lemma moves {s t : Supp n} (h : s ≤ t) (A : Finset (Fin n)) (i : Fin 3) :
    forced t A i ≤ forced s A i ∧ reach s A i ≤ reach t A i := by
  constructor
  · exact card_le_card (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, (h b : s b ⊆ t b).trans (mem_filter.mp hb).2⟩)
  · exact card_le_card (fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1, h b (mem_filter.mp hb).2⟩)

lemma ok_up {s t : Supp n} (h : s ≤ t) {A : Finset (Fin n)} {q : ℕ} (hs : ok s A q) :
    ok t A q := fun i => ⟨(moves h A i).1.trans (hs i).1, (hs i).2.trans (moves h A i).2⟩

lemma move_rot (s : Supp n) (A : Finset (Fin n)) (i : Fin 3) :
    forced (rot s) A (i+1) = forced s A i ∧ reach (rot s) A (i+1) = reach s A i := by
  constructor
  · have he : ∀ b, rot s b ⊆ {i+1} ↔ s b ⊆ {i} := by
      intro b
      constructor
      · intro h y hy
        have : y+1 = i+1 := h (show y+1-1 ∈ s b by simpa)
        exact add_right_cancel this
      · intro h y hy
        have : y-1 = i := h hy
        exact sub_eq_iff_eq_add.mp this
    simp [forced,he]
  · have he : ∀ b, i+1 ∈ rot s b ↔ i ∈ s b := by
      intro b; change i+1-1 ∈ s b ↔ i ∈ s b; rw [add_sub_cancel_right]
    simp [reach,he]

lemma ok_rot (s : Supp n) (A : Finset (Fin n)) (q : ℕ) :
    ok (rot s) A q ↔ ok s A q := by
  constructor
  · intro h i
    have hh := h (i+1)
    rwa [(move_rot _ _ _).1,(move_rot _ _ _).2] at hh
  · intro h i
    obtain ⟨j,rfl⟩ : ∃ j : Fin 3, i = j+1 := ⟨i-1,by simp⟩
    rw [(move_rot _ _ _).1,(move_rot _ _ _).2]
    exact h _

lemma quota_hall {s : Supp n} (hne : ∀ b, (s b).Nonempty)
    {A : Finset (Fin n)} {q : ℕ} (hq : A.card = 3*q) (ho : ok s A q)
    (U : Finset (Fin n)) (hu : U ⊆ A) :
    U.card ≤ (univ.filter (fun i : Fin 3 => ∃ b ∈ U, i ∈ s b)).card * q := by
  let R := univ.filter (fun i : Fin 3 => ∃ b ∈ U, i ∈ s b)
  have hs : ∀ b ∈ U, ∀ i ∈ s b, i ∈ R :=
    fun b hb i hi => mem_filter.mpr ⟨mem_univ _,b,hb,hi⟩
  change U.card ≤ R.card * q
  by_cases hh : R.card ≤ 1
  · rcases U.eq_empty_or_nonempty with he|⟨b,hb⟩
    · simp [he]
    obtain ⟨i,hi⟩ := hne b
    have hir := hs b hb i hi
    have hrc : R.card = 1 := by have := card_pos.mpr ⟨i,hir⟩; omega
    rw [hrc,one_mul]
    refine le_trans (card_le_card ?_) (ho i).1
    intro a ha
    exact mem_filter.mpr ⟨hu ha, fun y hy => card_le_one_iff.mp hh (hs a ha y hy) hir⟩
  by_cases h3 : 3 ≤ R.card
  · exact (card_le_card hu).trans (hq.le.trans (Nat.mul_le_mul_right _ h3))
  have hrc : R.card = 2 := by omega
  have hneR : ∃ i, i ∉ R := by
    by_contra! h
    have he : R = univ := eq_univ_of_forall h
    simp [he] at hrc
  obtain ⟨i,hi⟩ := hneR
  let W := A.filter (fun b => i ∈ s b)
  have hw : U ⊆ A \ W := by
    intro a ha
    exact mem_sdiff.mpr ⟨hu ha,fun h => hi (hs _ ha _ (mem_filter.mp h).2)⟩
  have h := card_le_card hw
  rw [card_sdiff_of_subset (show W ⊆ A from filter_subset _ _)] at h
  have hq' : q ≤ W.card := (ho i).2
  rw [hrc]; omega


open NeckRealize
def beads (color : Fin n → Fin k) (c : Fin k) : Finset (Fin n) :=
  univ.filter fun b => color b = c

lemma assignment (color : Fin n → Fin k) (q : Fin k → ℕ)
    (hq : ∀ c, (beads color c).card = 3*q c)
    (s : Supp n) (hne : ∀ b, (s b).Nonempty)
    (ho : ∀ c, ok s (beads color c) (q c)) :
    ∃ σ : Fin n → Fin 3, (∀ b, σ b ∈ s b) ∧ is_fair_necklace_splitting color σ := by
  let tag := color
  let d := fun (_ : Fin 3) => q
  let A (b : Fin n) := (univ : Finset (Slots d)).filter fun z =>
    tag b = z.1.1 ∧ z.1.2 ∈ s b
  have count (S : Finset (Fin n)) :
      S.card = ∑ l, (S.filter (fun b => tag b = l)).card := by
    symm
    rw [sum_card_fiberwise_eq_card_filter]
    simp
  have hall (S : Finset (Fin n)) : S.card ≤ (S.biUnion A).card := by
    rw [count S, slot_card]
    refine sum_le_sum fun l _ => ?_
    let U := S.filter (fun b => tag b = l)
    let R := univ.filter (fun i : Fin 3 => ∃ b ∈ U, i ∈ s b)

    have hnat : U.card ≤ ∑ i ∈ R, d i l := by
      have hh := quota_hall hne (hq l) (ho l) U (by
        intro b hb
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hb).2⟩)
      simpa [R,d] using hh
    apply hnat.trans
    rw [show R = univ.filter (fun i : Fin 3 => ∃ b ∈ U, i ∈ s b) from rfl,
      sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases h : ∃ b ∈ U, i ∈ s b
    · rw [if_pos h]
      obtain ⟨b, hb, hp⟩ := h
      have allS (r : Fin (d i l)) : (⟨(l,i),r⟩ : Slots d) ∈ S.biUnion A := by
        obtain ⟨hs,hl⟩ := mem_filter.mp hb
        exact mem_biUnion.mpr ⟨b, hs, mem_filter.mpr ⟨mem_univ _, hl, hp⟩⟩
      simp only [allS, if_true, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one, le_refl]
    · rw [if_neg h]
      exact Nat.zero_le _
  obtain ⟨g, hg, hs⟩ := (all_card_le_biUnion_card_iff_exists_injective A).mp hall
  have size : Fintype.card (Fin n) = Fintype.card (Slots d) := by
    rw [← card_univ, ← card_univ, count, slot_card]
    simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one]
    refine sum_congr rfl fun l _ => ?_

    simpa [d,beads,tag] using hq l
  let e : Fin n ≃ Slots d := Equiv.ofBijective g
    ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,size⟩)
  have he (b) : tag b = (e b).1.1 ∧ (e b).1.2 ∈ s b :=
    (mem_filter.mp (hs b)).2
  let σ : Fin n → Fin 3 := fun b => (e b).1.2

  refine ⟨σ, fun b => (he b).2, ?_⟩
  have eq : ∀ i l, ((bundle_of σ i).filter (fun b => tag b = l)).card = d i l := by
    intro i l
    calc
      _ = ∑ b : Fin n, if (e b).1 = (l,i) then (1 : ℕ) else 0 := by
        simp [bundle_of, filter_filter, σ, fun b => (he b).1, Prod.ext_iff, and_comm]
      _ = ∑ z : Slots d, if z.1 = (l,i) then (1 : ℕ) else 0 :=
        Equiv.sum_comp e (fun z => if z.1 = (l,i) then (1 : ℕ) else 0)
      _ = d i l := slot_count _ _ _

  exact fun i j l => (eq i l).trans (eq j l).symm

def palette (s : Supp n) (A : Finset (Fin n)) (q : ℕ) : Fin 3 → Prop :=
  if ∃ i, q < forced s A i then fun i => q < forced s A i else fun i => q ≤ reach s A i

lemma palette_rot (s : Supp n) (A : Finset (Fin n)) (q : ℕ) (i : Fin 3) :
    palette (rot s) A q (i+1) ↔ palette s A q i := by
  have he : (∃ j, q < forced (rot s) A j) ↔ ∃ j, q < forced s A j := by
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨j-1,by rwa [← (move_rot s A (j-1)).1,sub_add_cancel]⟩
    · rintro ⟨j,hj⟩
      exact ⟨j+1,by rwa [(move_rot _ _ _).1]⟩
  unfold palette
  by_cases h : ∃ i, q < forced s A i
  · rw [if_pos (he.mpr h),if_pos h,(move_rot _ _ _).1]
  · rw [if_neg (mt he.mp h),if_neg h,(move_rot _ _ _).2]

lemma forces_reach {s : Supp n} (hne : ∀ b, (s b).Nonempty) (A : Finset (Fin n))
    (i : Fin 3) : forced s A i ≤ reach s A i := by
  apply card_le_card
  intro b hb
  obtain ⟨h1,h2⟩ := mem_filter.mp hb
  obtain ⟨y,hy⟩ := hne b
  have he : y = i := h2 hy
  subst y
  exact mem_filter.mpr ⟨h1,hy⟩

lemma palette_some {s : Supp n} (hne : ∀ b, (s b).Nonempty)
    {A : Finset (Fin n)} {q : ℕ} (hq : A.card = 3*q) : ∃ i, palette s A q i := by
  unfold palette
  split
  · assumption
  · by_contra! hh
    let f := fun b => (hne b).choose
    have h (i : Fin 3) : (A.filter (fun b => f b = i)).card < q := by
      apply lt_of_le_of_lt _ (hh i)
      apply card_le_card
      intro b hb
      obtain ⟨hbin,he⟩ := mem_filter.mp hb
      subst i
      exact mem_filter.mpr ⟨hbin,(hne b).choose_spec⟩
    have hz : ∑ i : Fin 3, (A.filter (fun b => f b = i)).card = A.card := by
      rw [sum_card_fiberwise_eq_card_filter]; simp
    rw [Fin.sum_univ_three] at hz
    have := h 0; have := h 1; have := h 2
    omega

lemma palette_omit {s t : Supp n} (hne : ∀ b, (s b).Nonempty) (_hst : s ≤ t)
    {A : Finset (Fin n)} {q : ℕ} (hq : A.card = 3*q) (ht : ¬ok t A q) :
    ∃ i, ∀ w : Supp n, s ≤ w → w ≤ t → ¬ palette w A q i := by
  by_cases he : ∃ i, q < forced t A i
  · obtain ⟨i,hi⟩ := he
    have hmiss : ∃ j, forced s A j ≤ q := by
      by_contra! h
      let f := fun b => (hne b).choose
      have h' (j : Fin 3) : q < (A.filter (fun b => f b = j)).card := by
        apply lt_of_lt_of_le (h j)
        apply card_le_card
        intro b hb
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        exact mem_filter.mpr ⟨hb,he (hne b).choose_spec⟩
      have hz : ∑ i : Fin 3, (A.filter (fun b => f b = i)).card = A.card := by
        rw [sum_card_fiberwise_eq_card_filter]; simp
      rw [Fin.sum_univ_three] at hz
      have := h' 0; have := h' 1; have := h' 2
      omega
    obtain ⟨j,hj⟩ := hmiss
    refine ⟨j,fun w hsw hwt => ?_⟩
    have e : ∃ i, q < forced w A i := ⟨i,hi.trans_le (moves hwt _ _).1⟩
    rw [palette, if_pos e]
    exact not_lt.mpr ((moves hsw _ _).1.trans hj)
  · push Not at he
    have hd : ∃ i, reach t A i < q := by
      by_contra! hh
      exact ht (fun i => ⟨he i,hh i⟩)
    obtain ⟨i,hi⟩ := hd
    refine ⟨i,fun w hsw hwt => ?_⟩
    have hw : reach w A i < q := lt_of_le_of_lt (moves hwt _ _).2 hi
    have hne' : ∀ b, (w b).Nonempty := fun b => (hne b).mono (hsw b)
    rw [palette]; split
    · exact not_lt.mpr ((forces_reach hne' _ _).trans hw.le)
    · exact not_le.mpr hw

def pick (p : Fin 3 → Prop) : Fin 3 :=
  if p 0 ∧ ¬p 1 then 0 else if p 1 ∧ ¬p 2 then 1 else 2

lemma pick_spec (p : Fin 3 → Prop) (ha : ∃ i, p i) (hb : ∃ i, ¬p i) :
    p (pick p) ∧ ¬p (pick p+1) := by
  have h1 : p 0 ∨ p 1 ∨ p 2 := by
    obtain ⟨i,hi⟩ := ha
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have h2 : ¬ p 0 ∨ ¬ p 1 ∨ ¬ p 2 := by
    obtain ⟨i,hi⟩ := hb
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  unfold pick
  split_ifs <;> simp only [zero_add,show (1:Fin 3)+1=2 by decide,
    show (2:Fin 3)+1=0 by decide] <;> tauto

lemma pick_rot {p u : Fin 3 → Prop} (ha : ∃ i, p i) (hb : ∃ i, ¬p i)
    (he : ∀ i, u (i+1) ↔ p i) : pick u = pick p + 1 := by
  have h1 := pick_spec p ha hb
  have h2 := pick_spec u (by obtain ⟨i,hi⟩ := ha; exact ⟨_,(he i).2 hi⟩)
    (by obtain ⟨i,hi⟩ := hb; exact ⟨_,mt (he i).mp hi⟩)
  have h3 := (he _).mpr h1.1
  have h4 := mt (he _).mp h1.2
  generalize pick u = i at *
  generalize pick p + 1 = j at *
  clear h1
  fin_cases i <;> fin_cases j <;> norm_num at h2 h3 h4 ⊢ <;> tauto


variable (color : Fin n → Fin k) (q : Fin k → ℕ)
def fails (s : Supp n) (i : ℕ) : Prop :=
  ∀ h : i < k, ¬ ok s (beads color ⟨i,h⟩) (q ⟨i,h⟩)

lemma fails_last (s : Supp n) : ∃ i, fails color q s i :=
  ⟨k,fun h => (lt_irrefl k h).elim⟩

def idx (s : Supp n) := Nat.find (fails_last color q s)

lemma idx_le (s : Supp n) : idx color q s ≤ k :=
  Nat.find_min' (fails_last color q s) (fun h => (lt_irrefl k h).elim)

lemma idx_mono : Monotone (idx color q) := by
  intro s t h
  apply Nat.find_min' (fails_last color q s)
  intro hi ho
  exact Nat.find_spec (fails_last color q t) hi (ok_up h ho)

lemma idx_bad (s : Supp n) (hi : idx color q s < k) :
    ¬ ok s (beads color ⟨idx color q s,hi⟩) (q ⟨idx color q s,hi⟩) :=
  Nat.find_spec (fails_last color q s) hi

lemma idx_rot (s : Supp n) : idx color q (rot s) = idx color q s := by
  have h : fails color q (rot s) = fails color q s := by
    funext i; simp [fails,ok_rot]
  apply le_antisymm
  · apply Nat.find_min' (fails_last color q _)
    rw [h]; exact Nat.find_spec (fails_last color q s)
  · apply Nat.find_min' (fails_last color q _)
    rw [←h]; exact Nat.find_spec (fails_last color q (rot s))

def FairAt (s : Supp n) : Prop :=
  ∃ σ : Fin n → Fin 3, (∀ b, σ b ∈ s b) ∧ is_fair_necklace_splitting color σ

lemma idx_fair (hq : ∀ c, (beads color c).card = 3*q c) {s : Supp n}
    (hne : ∀ b, (s b).Nonempty) (hi : ¬ idx color q s < k) : FairAt color s := by
  apply assignment _ _ hq _ hne
  intro i
  by_contra hh
  have h : fails color q s i.val := fun _ => hh
  exact hi (lt_of_le_of_lt (Nat.find_min' (fails_last color q s) h) i.isLt)

def label (c : Supp n → Fin 3) (s : Supp n) : Fin 3 :=
  if h : idx color q s < k then
      pick (palette s (beads color ⟨idx color q s,h⟩) (q ⟨idx color q s,h⟩))
  else c s

lemma label_rot (hq : ∀ i, (beads color i).card = 3*q i) (c : Supp n → Fin 3)
    {s : Supp n} (hne : ∀ b, (s b).Nonempty)
    (hc : FairAt color s → c (rot s) = c s + 1) :
    label color q c (rot s) = label color q c s + 1 := by
  unfold label
  simp only [idx_rot]
  split
  · rename_i hi
    have hb := idx_bad color q s hi
    obtain ⟨i,hmiss⟩ := palette_omit hne le_rfl (hq _) hb
    exact pick_rot (palette_some hne (hq _)) ⟨i,hmiss _ le_rfl le_rfl⟩ (palette_rot _ _ _)
  · exact hc (idx_fair _ _ hq hne (by assumption))

def carry (i j : Fin 3) : R :=
  if i = 0 ∧ j = 2 then -1 else if i = 2 ∧ j = 0 then 1 else 0

lemma carry_trace (i j : Fin 3) :
    carry (i+1+1) (j+1+1) + carry (i+1) (j+1) + carry i j = (j.val : R) - i.val := by
  fin_cases i <;> fin_cases j <;> decide

lemma carry_invariant (i j k : Fin 3) :
    carry (j+1) (k+1) - carry (i+1) (k+1) + carry (i+1) (j+1) =
      carry j k - carry i k + carry i j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

lemma carry_zero (i j k u : Fin 3) (hi : i ≠ u) (hj : j ≠ u) (hk : k ≠ u) :
    carry j k - carry i k + carry i j = 0 := by
  revert hi hj hk
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases u <;> decide

lemma label_zero (hq : ∀ i, (beads color i).card = 3*q i) (c : Supp n → Fin 3)
    {x y z : Supp n} (hx : ∀ b, (x b).Nonempty)
    (hxy : x ≤ y) (hyz : y ≤ z)
    (hi : idx color q x < k) (he : idx color q x = idx color q z) :
    carry (label color q c y) (label color q c z) -
    carry (label color q c x) (label color q c z) +
    carry (label color q c x) (label color q c y) = 0 := by
  have hem : idx color q y = idx color q z :=
    le_antisymm (idx_mono _ _ hyz) (he.symm.le.trans (idx_mono _ _ hxy))
  have hz := idx_bad color q z (he ▸ hi)
  obtain ⟨u,hu⟩ := palette_omit hx (hxy.trans hyz) (hq _) hz
  have h : ∀ w, x ≤ w → w ≤ z → idx color q w = idx color q z → label color q c w ≠ u := by
    intro w h1 h2 hw
    have hn : ∀ b, (w b).Nonempty := fun b => (hx b).mono (h1 b)
    have hmiss := hu w h1 h2
    unfold label
    simp only [hw, dif_pos (show idx color q z < k by omega)]
    intro e
    exact hmiss (e ▸ (pick_spec _ (palette_some hn (hq _)) ⟨u,hmiss⟩).1)
  exact carry_zero _ _ _ u (h x le_rfl (hxy.trans hyz) he) (h y hxy hyz hem)
    (h z (hxy.trans hyz) le_rfl rfl)

def corr (e : Supp n → Supp n → R) (x y : Supp n) :=
  if idx color q x < k then 0 else e x y

lemma combine (hq : ∀ i, (beads color i).card = 3*q i)
    (c : Supp n → Fin 3) (e : Supp n → Supp n → R)
    (hc : ∀ x, Good (2*(k+1)) x → FairAt color x → c (rot x) = c x + 1)
    (he : ∀ x y, Good (2*(k+1)) x → Good (2*(k+1)) y → x ≤ y → FairAt color x →
      e (rot x) (rot y) = e x y)
    (hz : ∀ x y z, Good (2*(k+1)) x → Good (2*(k+1)) y → Good (2*(k+1)) z →
      x ≤ y → y ≤ z → FairAt color x →
      (carry (c y) (c z) + e y z) - (carry (c x) (c z) + e x z) +
        (carry (c x) (c y) + e x y) = 0) : False := by
  let u := label color q c
  let E := corr color q e
  have hi : ∀ x, Good (2*(k+1)) x → u (rot x) = u x + 1 :=
    fun x hx => label_rot _ _ hq _ hx.1 (hc _ hx)
  have hj : ∀ x y, Good (2*(k+1)) x → Good (2*(k+1)) y → x ≤ y →
      E (rot x) (rot y) = E x y := by
    intro x y hx hy hxy
    simp only [E,corr,idx_rot]
    split
    · rfl
    · exact he _ _ hx hy hxy (idx_fair _ _ hq hx.1 (by assumption))
  apply necklace_three_carry_obstruction (m := k+1) (fun x => ((u x).val : R))
    (fun x y => carry (u x) (u y) + E x y) (idx color q)
  · exact fun x _ => Nat.lt_succ_of_le (idx_le _ _ _)
  · exact fun _ _ _ _ hxy => idx_mono color q hxy
  · intro x hx
    rw [hi _ hx]
    generalize u x = i
    fin_cases i <;> decide
  · intro x y hx hy hxy
    rw [hi _ (rotGood _ hx),hi _ (rotGood _ hy),hi _ hx,hi _ hy,
      hj _ _ (rotGood _ hx) (rotGood _ hy) (mono_rot hxy),hj _ _ hx hy hxy]
    have h3 : (3 : R) = 0 := by decide
    linear_combination carry_trace (u x) (u y) + E x y * h3
  · intro x y z hx hy hz hxy hyz
    rw [hi _ hx,hi _ hy,hi _ hz,hj _ _ hx hy hxy,hj _ _ hx hz (hxy.trans hyz),
      hj _ _ hy hz hyz]
    linear_combination carry_invariant (u x) (u y) (u z)
  · intro x y z hx hy hw hxy hyz htag
    have hmy := idx_mono color q hxy
    have hmz := idx_mono color q hyz
    by_cases h : idx color q x < k
    · simp only [E,corr,if_pos h,if_pos (show idx color q y < k by omega),add_zero]
      exact label_zero _ _ hq _ hx.1 hxy hyz h htag
    · have h' : ¬idx color q y < k := by omega
      have h'' : ¬idx color q z < k := by omega
      simp only [u,label,E,corr,dif_neg h,dif_neg h',dif_neg h'',if_neg h,if_neg h']
      exact hz _ _ _ hx hy hw hxy hyz (idx_fair _ _ hq hx.1 h)

end
end NeckPrism
set_option maxHeartbeats 600000
namespace NeckWalk
open Finset
noncomputable section
abbrev Word (n : ℕ) := Fin n → Fin 3
variable {n k : ℕ}

def diff (x y : Word n) := univ.filter fun b => x b ≠ y b
@[simp] lemma memdiff {x y : Word n} {b : Fin n} : b ∈ diff x y ↔ x b ≠ y b := by
  simp [diff]
lemma sym (x y : Word n) : diff x y = diff y x := by
  ext; simp [ne_comm]
lemma deq {x y : Word n} : diff x y = ∅ ↔ x = y := by
  simp [Finset.eq_empty_iff_forall_notMem, funext_iff]

def load (c : Fin n → Fin k) (x : Word n) (i : Fin 3) (l : Fin k) (b : Fin n) :=
  if x b = i ∧ c b = l then 1 else 0

def Allowed (c : Fin n → Fin k) (s : Fin n → Set (Fin 3)) (x : Word n) : Prop :=
  (∀ b, x b ∈ s b) ∧ is_fair_necklace_splitting c x

variable {c : Fin n → Fin k} {s : Fin n → Set (Fin 3)} {x y z : Word n}
lemma fair (c : Fin n → Fin k) (x : Word n) :
    is_fair_necklace_splitting c x ↔ ∀ i j l, ∑ b, load c x i l b = ∑ b, load c x j l b := by
  simp [is_fair_necklace_splitting,bundle_of,filter_filter,load]

lemma loads (hx : Allowed c s x) (hy : Allowed c s y) (i : Fin 3) (l : Fin k) :
    ∑ b, load c x i l b = ∑ b, load c y i l b := by
  have h (a : Word n) (ha : Allowed c s a) :
      3 * ∑ b, load c a i l b = (univ.filter fun b => c b = l).card := by
    calc
      _ = ∑ j : Fin 3, ∑ b, load c a j l b := by
        simp [fun j => (fair c a).mp ha.2 j i l]
      _ = _ := by
        rw [sum_comm]
        simp [load, ite_and]
  have := h x hx; have := h y hy; omega

lemma forward (hx : Allowed c s x) (hy : Allowed c s y) (b : Fin n) (hb : x b ≠ y b) :
    ∃ a, x a = y b ∧ c a = c b ∧ x a ≠ y a := by
  let U := univ.filter fun a => x a = y b ∧ c a = c b
  let V := univ.filter fun a => y a = y b ∧ c a = c b
  have he : U.card = V.card := by simpa [U,V,load] using loads hx hy (y b) (c b)
  by_contra! h
  have sub : U ⊆ V := by
    intro a ha
    obtain ⟨ha,hc⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,(h a ha hc).symm.trans ha,hc⟩
  have : b ∈ U := by rw [eq_of_subset_of_card_le sub he.ge]; simp [V]
  exact hb (mem_filter.mp this).2.1

lemma short (hx : Allowed c s x) (hy : Allowed c s y) (h : x ≠ y) :
    ∃ U : Finset (Fin n), U ⊆ diff x y ∧ 2 ≤ U.card ∧ U.card ≤ 3 ∧
      ∀ i l, ∑ b ∈ U, load c x i l b = ∑ b ∈ U, load c y i l b := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp h
  obtain ⟨b,hb,cb,eb⟩ := forward hx hy a ha
  have hba : b ≠ a := by intro e; subst b; exact ha hb
  by_cases h' : y b = x a
  · refine ⟨{b,a}, ?_,by simp [hba],by simp [hba],?_⟩
    · simp [insert_subset,ha,eb]
    · intro i l
      simp only [sum_insert (show b ∉ ({a} : Finset _) by simp [hba]),sum_singleton,load,hb,cb,h']
      exact add_comm _ _
  obtain ⟨d,hd,cd,ed⟩ := forward hx hy b eb
  have hdb : d ≠ b := by intro e; subst d; exact eb hd
  have hda : d ≠ a := by intro e; subst d; exact h' hd.symm
  have he : y d = x a ∨ y d = x b := by
    have e : ∀ i j l m : Fin 3, i ≠ j → j ≠ l → l ≠ i → l ≠ m → m = i ∨ m = j := by decide
    exact e (x a) (x b) (x d) (y d) (by rwa [hb]) (by rwa [hd]) (by rwa [hd]) ed
  rcases he with he|he
  · refine ⟨{d,b,a},?_,by simp [hdb,hda,hba],by simp [hdb,hda,hba],?_⟩
    · simp [insert_subset,ha,eb,ed]
    · intro i l
      simp only [sum_insert (show d ∉ ({b,a} : Finset _) by simp [hdb,hda]),
        sum_insert (show b ∉ ({a} : Finset _) by simp [hba]),sum_singleton,load,hd,cd,cb,he,hb]
      ac_rfl
  · refine ⟨{d,b},?_,by simp [hdb],by simp [hdb],?_⟩
    · simp [insert_subset,eb,ed]
    · intro i l
      simp only [sum_insert (show d ∉ ({b} : Finset _) by simp [hdb]),sum_singleton,load,hd,cd,he]
      exact add_comm _ _

def blend (x y : Word n) (U : Finset (Fin n)) : Word n :=
  fun b => if b ∈ U then y b else x b

lemma mix {U : Finset (Fin n)} (hx : Allowed c s x) (hy : Allowed c s y)
    (hu : ∀ i l, ∑ b ∈ U, load c x i l b = ∑ b ∈ U, load c y i l b) :
    Allowed c s (blend x y U) := by
  constructor
  · intro b; unfold blend; split <;> exact (by first | exact hx.1 b | exact hy.1 b)
  · rw [fair]
    have h (i l) : ∑ b, load c (blend x y U) i l b = ∑ b, load c x i l b := by
      rw [← sum_add_sum_compl U,← sum_add_sum_compl U (load c x i l),hu]
      congr 1
      · exact sum_congr rfl (fun b hb => by simp [load,blend,hb])
      · exact sum_congr rfl (fun b hb => by simp [load,blend,mem_compl.mp hb])
    intro i j l; rw [h,h]; exact (fair _ _).mp hx.2 _ _ _

lemma changes {U : Finset (Fin n)} (h : U ⊆ diff x y) :
    diff x (blend x y U) = U ∧ diff (blend x y U) y = diff x y \ U := by
  constructor <;> ext b <;> by_cases hb : b ∈ U
  · simp [blend,hb,memdiff.mp (h hb)]
  · simp [blend,hb]
  · simp [blend,hb]
  · simp [blend,hb]

lemma connected {x : Word n} (hx : Allowed c s x) (hy : Allowed c s y)
    {T : Type} (v : Word n → T)
    (h : ∀ a b, Allowed c s a → Allowed c s b → (diff a b).card ≤ 3 → v a = v b) :
    v x = v y := by
  by_cases he : x = y
  · rw [he]
  obtain ⟨U,hu,h2,h3,hf⟩ := short hx hy he
  have ha := mix hx hy hf
  have ht := changes hu
  exact (h x _ hx ha (by rw [ht.1]; exact h3)).trans (connected ha hy v h)
termination_by (diff x y).card
decreasing_by
  rw [ht.2,card_sdiff_of_subset hu]
  have := card_le_card hu
  omega

def height : {n : ℕ} → Word n → ℕ
  | 0, _ => 0
  | _+1, a => 3 * height (fun i => a i.succ) + (a 0).val

lemma height_inj : Function.Injective (@height n) := by
  induction n with
  | zero => intro a b h; funext i; exact Fin.elim0 i
  | succ n ih =>
    intro a b h
    rw [height,height] at h
    have ht : (fun i : Fin n => a i.succ) = (fun i => b i.succ) := ih (by omega)
    funext i
    refine Fin.cases ?_ (fun j => congrFun ht j) i
    exact Fin.ext (by omega)

lemma height_sum (a b u v : Word n)
    (h : ∀ i, (a i).val + (b i).val = (u i).val + (v i).val) :
    height a + height b = height u + height v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [height,height,height,height]
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => u i.succ)
      (fun i => v i.succ) (fun i => h i.succ)
    have := h 0
    omega

def Apart (x y z w : Word n) : Prop :=
  ∀ i, (y i = x i ∧ w i = z i) ∨ (z i = x i ∧ w i = y i)

lemma apart_move (hx : Allowed c s x) (hy : Allowed c s y) (hz : Allowed c s z)
    (hd : Disjoint (diff x y) (diff x z)) :
    ∃ w, Allowed c s w ∧ Apart x y z w ∧ height x + height w = height y + height z ∧
      diff y w = diff x z ∧ diff z w = diff x y := by
  let w : Word n := fun i => if x i = y i then z i else y i
  have hw : Apart x y z w := by
    intro i
    by_cases hi : x i = y i
    · exact Or.inl ⟨hi.symm,by simp [w,hi]⟩
    · have hh : x i = z i := by
        by_contra hc
        exact disjoint_left.mp hd (memdiff.mpr hi) (memdiff.mpr hc)
      exact Or.inr ⟨hh.symm,by simp [w,hi]⟩
  refine ⟨w,⟨?_,?_⟩,hw,height_sum _ _ _ _ ?_,?_,?_⟩
  · intro i
    rcases hw i with h|h
    · rw [h.2]; exact hz.1 _
    · rw [h.2]; exact hy.1 _
  · rw [fair]
    have h (i l) : ∑ b, load c w i l b = ∑ b, load c x i l b := by
      have he : (∑ b, load c x i l b) + ∑ b, load c w i l b =
          (∑ b, load c y i l b) + ∑ b, load c z i l b := by
        rw [← sum_add_distrib,← sum_add_distrib]
        apply sum_congr rfl
        intro b _
        rcases hw b with h|h <;> simp [load,h.1,h.2,add_comm]
      rw [← loads hx hy,← loads hx hz] at he
      exact Nat.add_left_cancel he
    intro i j l; rw [h,h]; exact (fair _ _).mp hx.2 _ _ _
  · intro i
    rcases hw i with h|h <;> simp [h.1,h.2,add_comm]
  · ext i; rcases hw i with h|h <;> simp [h.1,h.2]
  · ext i; rcases hw i with h|h <;> simp [h.1,h.2]

lemma middle (hy : Allowed c s y) (hz : Allowed c s z)
    (h3 : 3 < (diff y z).card) (h5 : (diff y z).card ≤ 5) :
    ∃ w, Allowed c s w ∧ (diff y w).card ≤ 3 ∧ (diff z w).card ≤ 3 ∧
      2 * height w ≤ height y + height z := by
  have hne : y ≠ z := fun h => by rw [deq.mpr h,card_empty] at h3; omega
  obtain ⟨U,hu,h2,h3',hf⟩ := short hy hz hne
  have h1 := mix hy hz hf
  have h2' := mix (U := U) hz hy (fun i l => (hf i l).symm)
  obtain ⟨ha,hb⟩ := changes hu
  have hu' : U ⊆ diff z y := by rw [sym]; exact hu
  obtain ⟨hc,hd⟩ := changes hu'
  have he : height (blend y z U) + height (blend z y U) = height y + height z :=
    height_sum _ _ _ _ (fun b => by by_cases h : b ∈ U <;> simp [blend,h,add_comm])
  by_cases hh : 2 * height (blend y z U) ≤ height y + height z
  · exact ⟨_,h1,by rw [ha]; omega,by rw [sym,hb,card_sdiff_of_subset hu]; omega,hh⟩
  · exact ⟨_,h2',by rw [sym,hd,card_sdiff_of_subset hu',sym z y]; omega,by rw [hc]; omega,
      by omega⟩

lemma descent (hx : Allowed c s x) (hy : Allowed c s y) (hz : Allowed c s z)
    (hxy : (diff x y).card ≤ 3) (hxz : (diff x z).card ≤ 3)
    (h1 : height y < height x) (h2 : height z < height x) :
    (diff y z).card ≤ 3 ∨
    ∃ w, Allowed c s w ∧ (diff y w).card ≤ 3 ∧ (diff z w).card ≤ 3 ∧ height w < height x := by
  by_cases h : (diff y z).card ≤ 3
  · exact Or.inl h
  right
  by_cases hd : Disjoint (diff x y) (diff x z)
  · obtain ⟨w,hw,ha,he,h3,h4⟩ := apart_move hx hy hz hd
    exact ⟨w,hw,by rwa [h3],by rwa [h4],by omega⟩
  have h5 : (diff y z).card ≤ 5 := by
    have hu : diff y z ⊆ diff x y ∪ diff x z := by
      intro b
      simp; grind
    have := card_le_card hu
    have he := card_union_add_card_inter (diff x y) (diff x z)
    have hm := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp hd)
    omega
  obtain ⟨w,hw,h3,h4,hw'⟩ := middle hy hz (by omega) h5
  exact ⟨w,hw,h3,h4,by omega⟩

abbrev R := ZMod 3

def Flat (c : Fin n → Fin k) (s : Fin n → Set (Fin 3)) (f : Word n → Word n → R) :=
  ∀ x y z w, Allowed c s x → Allowed c s y → Allowed c s z → Allowed c s w →
    (diff x y).card ≤ 3 → (diff x z).card ≤ 3 → (diff y w).card ≤ 3 →
    (diff z w).card ≤ 3 → f x y + f y w = f x z + f z w

lemma potential (f : Word n → Word n → R) (zero : ∀ a, f a a = 0)
    (rev : ∀ a b, f a b = -f b a) (hf : Flat c s f) :
    ∃ p : Word n → R, ∀ a b, Allowed c s a → Allowed c s b →
      (diff a b).card ≤ 3 → p b - p a = f a b := by
  classical
  let D (r : ℕ) (p : Word n → R) :=
    ∀ a b, height a < r → height b < r → Allowed c s a → Allowed c s b →
      (diff a b).card ≤ 3 → p b - p a = f a b
  have hh : ∀ r, ∃ p, D r p := by
    intro r
    induction r with
    | zero => exact ⟨0,fun _ _ h => by omega⟩
    | succ r ih =>
      obtain ⟨p,hp⟩ := ih
      let L := fun x y => Allowed c s y ∧ height y < r ∧ (diff x y).card ≤ 3
      let v (x : Word n) : R := if h : ∃ y, L x y then p h.choose - f x h.choose else 0
      let q := fun x => if height x = r then v x else p x
      have edge (x z) (hx : height x = r) (ha : Allowed c s x) (hz : L x z) :
          q z - q x = f x z := by
        have h : ∃ y, L x y := ⟨z,hz⟩
        dsimp only [q,v]
        rw [if_neg (ne_of_lt hz.2.1),if_pos hx,dif_pos h]
        let y := h.choose
        obtain ⟨hy,hy',hxy⟩ : L x y := h.choose_spec
        obtain ⟨hz,hz',hxz⟩ := hz
        change p z - (p y - f x y) = _
        rcases descent ha hy hz hxy hxz (by omega) (by omega) with h3|⟨w,hw,hyw,hzw,hw'⟩
        · have e := hf _ _ _ _ ha hy hz hz hxy hxz h3 (by rw [deq.mpr (rfl : z=z), card_empty]; decide)
          rw [zero] at e
          linear_combination hp _ _ hy' hz' hy hz h3 + e
        · have e := hf _ _ _ _ ha hy hz hw hxy hxz hyw hzw
          linear_combination hp _ _ hy' (by omega : height w < r) hy hw hyw -
            hp _ _ hz' (by omega : height w < r) hz hw hzw + e
      refine ⟨q,?_⟩
      intro a b ha hb h1 h2 h3
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ha) with ha|ha <;>
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hb) with hb|hb
      · simpa only [q,if_neg ha.ne,if_neg hb.ne] using hp a b ha hb h1 h2 h3
      · rw [rev,← edge b a hb h2 ⟨h1,ha,by rw [sym]; exact h3⟩,neg_sub]
      · exact edge a b ha h1 ⟨h2,hb,h3⟩
      · rw [height_inj (ha.trans hb.symm),sub_self,zero]
  obtain ⟨p,hp⟩ := hh (univ.sup (@height n) + 1)
  have h (a : Word n) : height a < univ.sup (@height n) + 1 :=
    Nat.lt_succ_of_le (le_sup (f := @height n) (mem_univ a))
  exact ⟨p,fun a b => hp a b (h a) (h b)⟩

end
end NeckWalk

namespace NeckBridge
noncomputable section
open NeckPrism NeckWalk
variable {n k : ℕ} {color : Fin n → Fin k} {s t : Supp n} {a b : Word n}
def turn (x : Word n) : Word n := fun i => x i + 1
lemma turn3 (x : Word n) : turn (turn (turn x)) = x := by
  funext i
  exact (show ∀ j : Fin 3, j+1+1+1 = j by decide) (x i)

lemma advance (ha : Allowed color s a) : Allowed color (rot s) (turn a) := by
  constructor
  · intro i; change a i+1-1 ∈ s i; simpa using ha.1 i
  intro i j l
  have he (u : Fin 3) : bundle_of (turn a) u = bundle_of a (u-1) := by
    ext b
    rw [bundle_of, bundle_of, Finset.mem_filter, Finset.mem_filter]
    exact and_congr_right (fun _ => eq_sub_iff_add_eq.symm)
  rw [he,he]
  exact ha.2 _ _ _

lemma liftAllowed (hst : s ≤ t) (h : Allowed color s a) : Allowed color t a :=
  ⟨fun i => hst i (h.1 _),h.2⟩

lemma has (h : Allowed color s a) : FairAt color s := ⟨a,h⟩
lemma has_turn (h : FairAt color s) : FairAt color (rot s) := by
  obtain ⟨x,hx⟩ := h; exact has (advance (a := x) hx)

lemma anchor (G : Supp n → Prop) (hg : ∀ s, G s → G (rot s))
    (free : ∀ s, G s → FairAt color s → rot s ≠ s) :
    ∃ pick : Supp n → Word n, ∀ s, G s → FairAt color s →
      Allowed color s (pick s) ∧ pick (rot s) = turn (pick s) := by
  classical
  let f := fun s : Supp n => if h : FairAt color s then h.choose else fun _ => (0 : Fin 3)
  have hf : ∀ s, FairAt color s → Allowed color s (f s) := by
    intro s hs
    dsimp [f]; rw [dif_pos hs]; exact hs.choose_spec
  let orb := fun (s u : Supp n) => u = s ∨ u = rot s ∨ u = rot (rot s)
  have ho (s : Supp n) : ∃ u, orb s u := ⟨s,Or.inl rfl⟩
  let A := fun s => Classical.choose (ho s)
  have hr (s : Supp n) : A (rot s) = A s := by
    have e : orb (rot s) = orb s := by
      funext u; apply propext; unfold orb; rw [rot3]; tauto
    unfold A
    exact (show ∀ (p q : Supp n → Prop) (hp : ∃ s, p s) (hq : ∃ s, q s), p = q →
        Classical.choose hp = Classical.choose hq by
      intro p q hp hq h; subst q; rfl) _ _ _ _ e
  let pick := fun s =>
    if A s = s then f s else if A s = rot s then turn (turn (f (rot s))) else turn (f (rot (rot s)))
  refine ⟨pick,?_⟩
  intro s hs hx
  have n1 := free _ hs hx
  have n2 : rot (rot s) ≠ s := by
    intro h; exact n1 ((congrArg rot h).symm.trans (rot3 s))
  have n3 := free _ (hg _ hs) (has_turn hx)
  have h1 := hf s hx
  have h2 := advance (advance (hf _ (has_turn hx)))
  have h3 := advance (hf _ (has_turn (has_turn hx)))
  rw [rot3] at h2 h3
  have h : orb s (A s) := (ho s).choose_spec
  rcases h with h|h|h <;> simp [pick,hr,h,n1,n2,n3,Ne.symm n1,Ne.symm n2,
    rot3,turn3,h1,h2,h3]

def shift (i : Fin 3) : ZMod 3 := if i = 2 then 1 else 0

lemma carry_shift (i j : Fin 3) :
    carry (i+1) (j+1) = carry i j + shift j - shift i := by
  fin_cases i <;> fin_cases j <;> decide

lemma carry_anti (i j : Fin 3) : carry i j = -carry j i := by
  fin_cases i <;> fin_cases j <;> decide

lemma telescope (i : Fin 3) : shift (i+1) - shift i + (shift (i+1+1) - shift i) = 1 := by
  fin_cases i <;> decide


variable (q : Fin k → ℕ) (hq : ∀ i, (beads color i).card = 3*q i)
  (L : Word n → Fin 3) (hel : ∀ a, L (turn a) = L a + 1)

include hq hel in
lemma square :
    ∃ s, Good (2*(k+1)) s ∧ ¬ Flat color s (fun x y => carry (L x) (L y)) := by
  classical
  by_contra! hf
  let G : Supp n → Prop := Good (2*(k+1))
  have ex (s) : ∃ p : Word n → ZMod 3, G s → ∀ a b, Allowed color s a → Allowed color s b →
      (diff a b).card ≤ 3 → p b - p a = carry (L a) (L b) := by
    by_cases h : G s
    · obtain ⟨p,hp⟩ := potential (fun a b => carry (L a) (L b))
        (fun a => by generalize L a = i; fin_cases i <;> decide)
        (fun a b => carry_anti _ _) (hf s h)
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose p hp using ex
  have nested : ∀ s t, G s → G t → s ≤ t → ∀ a b, Allowed color s a → Allowed color s b →
      p t b - p t a = p s b - p s a := by
    intro s t hs ht hst a b ha hb
    have h := connected ha hb (fun u => p t u - p s u) (by
      intro x y hx hy hxy
      linear_combination hp s hs x y hx hy hxy -
        hp t ht x y (liftAllowed hst hx) (liftAllowed hst hy) hxy)
    linear_combination -h
  have rmove : ∀ s, G s → ∀ a b, Allowed color s a → Allowed color s b →
      p (rot s) (turn b) - p (rot s) (turn a) =
      p s b - p s a + shift (L b) - shift (L a) := by
    intro s hs a b ha hb
    have h := connected ha hb (fun u => p (rot s) (turn u) - p s u - shift (L u)) (by
      intro x y hx hy hxy
      have hd : diff (turn x) (turn y) = diff x y := by ext; simp [turn]
      have hh := hp _ (rotGood s hs) _ _ (advance hx) (advance hy) (by rwa [hd])
      rw [hel,hel,carry_shift] at hh
      linear_combination hp _ hs x y hx hy hxy - hh)
    linear_combination -h
  have free : ∀ s, G s → FairAt color s → rot s ≠ s := by
    intro s hs h he
    obtain ⟨x,hx⟩ := h
    have h1 : Allowed color s x := hx
    have h2 := advance h1
    rw [he] at h2
    have h3 := advance h2
    rw [he] at h3
    have r1 := rmove _ hs _ _ h1 h2
    have r2 := rmove _ hs _ _ h2 h3
    rw [he,hel] at r1
    rw [he,turn3,hel,hel] at r2
    have hzero : (3 : ZMod 3) = 0 := by decide
    have bad : (1 : ZMod 3) = 0 := by
      linear_combination -telescope (L x) - 2*r1 - r2 + (p s x - p s (turn x))*hzero
    exact one_ne_zero bad
  obtain ⟨A,hA⟩ := anchor G (fun _ => rotGood _) free
  let c := fun s => L (A s)
  let e := fun s t => p t (A t) - p t (A s) - carry (c s) (c t)
  apply combine color q hq c e
  · intro s hs hx; unfold c; rw [(hA _ hs hx).2,hel]
  · intro s t hs ht hst hx
    have h1 := hA _ hs hx
    have h2 := hA _ ht (has (liftAllowed hst h1.1))
    unfold e c
    rw [h1.2,h2.2,hel,hel,carry_shift,rmove _ ht _ _ (liftAllowed hst h1.1) h2.1]
    abel
  · intro s t w hs ht hw hst htw hx
    have h1 := hA _ hs hx
    have h2 := hA _ ht (has (liftAllowed hst h1.1))
    unfold e
    linear_combination -nested _ _ ht hw htw _ _ (liftAllowed hst h1.1) h2.1

end
end NeckBridge

namespace NeckBridge
open NeckPrism NeckWalk
def rainbow (x y z w : Fin 3) := x = y ∧ x ≠ z ∧ x ≠ w ∧ z ≠ w

lemma rotate (x y z w : Fin 3)
    (h : carry x y + carry y z ≠ carry x w + carry w z) :
    rainbow x y z w ∨ rainbow y z w x ∨ rainbow z w x y ∨ rainbow w x y z := by
  unfold rainbow
  revert x y z w
  decide +kernel

lemma order {n : ℕ} {A : Word n → Prop} {L : Word n → Fin 3} (x y z w : Word n)
    (hx : A x) (hy : A y) (hz : A z) (hw : A w)
    (hxy : (diff x y).card ≤ 3) (hyz : (diff y z).card ≤ 3)
    (hzw : (diff z w).card ≤ 3) (hwx : (diff w x).card ≤ 3)
    (hc : carry (L x) (L y) + carry (L y) (L z) ≠ carry (L x) (L w) + carry (L w) (L z)) :
    ∃ a b c d, A a ∧ A b ∧ A c ∧ A d ∧
      (diff a b).card ≤ 3 ∧ (diff b c).card ≤ 3 ∧
      (diff c d).card ≤ 3 ∧ (diff d a).card ≤ 3 ∧ rainbow (L a) (L b) (L c) (L d) := by
  rcases rotate _ _ _ _ hc with h|h|h|h
  · exact ⟨x,y,z,w,hx,hy,hz,hw,hxy,hyz,hzw,hwx,h⟩
  · exact ⟨y,z,w,x,hy,hz,hw,hx,hyz,hzw,hwx,hxy,h⟩
  · exact ⟨z,w,x,y,hz,hw,hx,hy,hzw,hwx,hxy,hyz,h⟩
  · exact ⟨w,x,y,z,hw,hx,hy,hz,hwx,hxy,hyz,hzw,h⟩
end NeckBridge

open Finset in
theorem necklace_three_rainbow_square {n k : ℕ} (color : Fin n → Fin k)
    (hdiv : ∀ l, 3 ∣ (univ.filter fun b => color b = l).card)
    (L : (Fin n → Fin 3) → Fin 3)
    (hL : ∀ x, L (fun i => x i + 1) = L x + 1) :
    ∃ s : Fin n → Set (Fin 3),
    (∀ i, (s i).Nonempty) ∧
    (∀ x : Fin n → Fin 3, (∀ i, x i ∈ s i) →
      open_necklace_cuts x ≤ 2*(k+1) ∧
      ∀ i, (s i).Nontrivial → ∀ j : Fin 3, open_necklace_cuts (Function.update x i j) ≤ 2*(k+1)+1) ∧
    ∃ a b c d : Fin n → Fin 3,
      ((∀ i, a i ∈ s i) ∧ is_fair_necklace_splitting color a) ∧
      ((∀ i, b i ∈ s i) ∧ is_fair_necklace_splitting color b) ∧
      ((∀ i, c i ∈ s i) ∧ is_fair_necklace_splitting color c) ∧
      ((∀ i, d i ∈ s i) ∧ is_fair_necklace_splitting color d) ∧
      (univ.filter fun i => a i ≠ b i).card ≤ 3 ∧
      (univ.filter fun i => b i ≠ c i).card ≤ 3 ∧
      (univ.filter fun i => c i ≠ d i).card ≤ 3 ∧
      (univ.filter fun i => d i ≠ a i).card ≤ 3 ∧
      L a = L b ∧ L a ≠ L c ∧ L a ≠ L d ∧ L c ≠ L d := by
  choose q hq using hdiv
  obtain ⟨s,hs,h⟩ := NeckBridge.square (color := color) q hq L hL
  unfold NeckWalk.Flat at h
  push Not at h
  obtain ⟨x,y,w,z,hx,hy,hw,hz,hxy,hxw,hyz,hwz,hc⟩ := h
  rw [NeckWalk.sym x w] at hxw
  rw [NeckWalk.sym w z] at hwz
  exact ⟨s,hs.1,hs.2,NeckBridge.order (A := NeckWalk.Allowed color s) (L := L)
    x y z w hx hy hz hw hxy hyz hwz hxw hc⟩
