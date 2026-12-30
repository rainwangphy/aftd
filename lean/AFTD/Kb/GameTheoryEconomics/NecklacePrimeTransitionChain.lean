import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.NecklacePrimeLabelChain
import AFTD.Kb.GameTheoryEconomics.OpenNecklaceCuts
import AFTD.Kb.Tcs.CslibCCSActCoSymm

/-!
# necklace_prime_transition_chain

Topic: fair_division   Node: eb1fecb14361

Provenance: helper lemma. OP-3243, arXiv:2612.09956 Section 6.2. Relative version of the prime labeling lemma, used to propagate a common score through successive prime splits.

For n ordered beads, prime p recipients and k tags let N=(p−1)k. A support assigns a set of recipients to each bead. A good support has all sets nonempty and every choice of a recipient per bead within the sets has at most N adjacent transitions. Mark each pair of a support and a natural time by an optional pair of a tag and a recipient, and a Boolean sign. On good supports and times from 0 to a positive M inclusive, require that adding the same residue modulo p to every allowed recipient preserves the sign and tag and adds that residue to the marked recipient when present, preserving absence otherwise. Require all good supports at time zero to have absent mark and false sign and at M to have absent mark and true sign. If two such pairs have absent marks, are ordered by coordinatewise inclusion and nondecreasing time, and have times at most one apart, require their signs to agree. Then for some one tag and j<M, all recipients occur with that tag on a chain of good supports with times j or j+1, ordered simultaneously by support inclusion and time.
-/

set_option maxHeartbeats 900000
set_option maxRecDepth 4500

namespace NeckTube
noncomputable section
open Finset NeckCyclic
variable {X Y : Type} {p : ℕ} [NeZero p]

lemma dnat (u : X → Y) (a : Co p Y) (t : List X) :
    d (fun s => a (s.map u)) t = d a (t.map u) := by
  induction t generalizing a with
  | nil => rfl
  | cons y t ih =>
    simp only [List.map_cons, d]
    rw [ih (fun l => a (u y::l))]

def stepK (u v : X → Y) (f : Co p Y) : Co p X
  | [] => 0
  | x::xs => f (u x :: v x :: xs.map v) - stepK u v (fun l => f (u x :: l)) xs

lemma stepKsub (u v : X → Y) (a b : Co p Y) (t : List X) :
    stepK u v (a-b) t = stepK u v a t - stepK u v b t := by
  induction t generalizing a b with
  | nil => simp [stepK]
  | cons x t ih =>
    simp only [stepK, Pi.sub_apply]
    rw [show (fun l => a (u x :: l) - b (u x :: l)) =
        (fun l => a (u x :: l)) - (fun l => b (u x :: l)) from rfl, ih]
    abel

lemma step_formula (u v : X → Y) (f : Co p Y) (l : List X) :
    stepK u v (d f) l + d (stepK u v f) l = f (l.map v) - f (l.map u) := by
  induction l generalizing f with
  | nil => simp [stepK,d]
  | cons x xs ih =>
    rw [d, stepK, d]
    have he : (fun t => d f (u x::t)) = f - d (fun t => f (u x::t)) := by
      funext t; rfl
    have hk : (fun t => stepK u v f (x::t)) =
        (fun t => f (u x :: v x :: t.map v)) - stepK u v (fun t => f (u x::t)) := by
      funext t; rfl
    rw [he, hk, stepKsub, dsub, dnat v (fun t => f (u x :: v x :: t)), d]
    have h := ih (fun t => f (u x::t))
    simp only [List.map_cons]
    linear_combination h

lemma step_sum (u v : X → Y) {ι : Type} (s : Finset ι) (f : ι → Co p Y) (l : List X) :
    stepK u v (fun w => ∑ i ∈ s, f i w) l = ∑ i ∈ s, stepK u v (f i) l := by
  induction l generalizing f with
  | nil => simp [stepK]
  | cons x l ih =>
    simp only [stepK]
    rw [ih (fun i w => f i (u x::w)),sum_sub_distrib]

lemma step_nat {u v : X → Y} {g : X → X} {h : Y → Y}
    (hu : ∀ x, h (u x) = u (g x)) (hv : ∀ x, h (v x) = v (g x))
    (f : Co p Y) (l : List X) :
    stepK u v (fun t => f (t.map h)) l = stepK u v f (l.map g) := by
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    have hel : h ∘ v = v ∘ g := funext hv
    simp only [stepK,List.map_cons,hu,hv,List.map_map,hel]
    rw [ih (fun w => f (u (g x)::w))]

variable [Preorder X] [Preorder Y]
lemma valmap {P : X → Prop} {Q : Y → Prop} {u : X → Y} (hu : Monotone u)
    (h : ∀ x, P x → Q (u x)) {l : List X} (hl : Valid P l) : Valid Q (l.map u) := by
  constructor
  · exact List.pairwise_map.mpr (hl.1.imp fun a => hu a)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact h x (hl.2 x hx)

lemma step_zero {P : X → Prop} {Q : Y → Prop} {u v : X → Y} (hu : Monotone u) (hv : Monotone v)
    (huq : ∀ x, P x → Q (u x)) (hvq : ∀ x, P x → Q (v x)) (huv : u ≤ v)
    {f : Co p Y} {l : List X} (hl : Valid P l) (hf : ∀ t, Valid Q t → f t = 0) :
    stepK u v f l = 0 := by
  suffices h : (∀ w, Valid Q w → (∀ x ∈ w, ∃ y ∈ l, u y ≤ x) → f w = 0) →
      stepK u v f l = 0 from h (fun w hw _ => hf w hw)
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
    have h1 := he _ (valmap hv hvq hl) (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      exact ⟨z,hz,huv z⟩)
    have h2 := ih (f := fun t => f (u x :: t)) hxl (by
      intro w hw hw'
      apply he _ hw
      intro z hz
      obtain ⟨y,hy,hz⟩ := hw' z hz
      exact ⟨y,List.mem_cons_of_mem _ hy,hz⟩)
    rw [stepK,h2,sub_zero]; exact h1


variable {n N M k : ℕ}
abbrev Wall (p n : ℕ) := Supp p n × ℕ
abbrev Pair (p k : ℕ) := Fin k × Fin p

def face (j : ℕ) (s : Supp p n) : Wall p n := (s,j)
def band (N j : ℕ) (w : Wall p n) : Prop := Good N w.1 ∧ j ≤ w.2 ∧ w.2 ≤ j+1
def here (N M : ℕ) (l : List (Wall p n)) := ∃ j < M, Valid (band N j) l

lemma sub_here {l t : List (Wall p n)} (hl : here N M l) (h : t.Sublist l) : here N M t := by
  obtain ⟨j,hj,he⟩ := hl
  exact ⟨j,hj,he.sublist h⟩

lemma here_face (m : ℕ) (hm : m ≤ M) (hp : 0 < M) {l : List (Supp p n)}
    (hl : Valid (Good N) l) : here N M (l.map (face m)) := by
  refine ⟨m-1,by omega,valmap ?_ ?_ hl⟩
  · intro s t h
    exact ⟨h,le_rfl⟩
  · exact fun s hs => ⟨hs,by dsimp [face];omega,by dsimp [face];omega⟩

def turn (i : ℕ) (z : Wall p n) := (spin i z.1,z.2)
def wheel : Action p (fun j (z : Wall p n) => Good j z.1) where
  g := turn
  zero := by funext x; simp [turn,spin_zero]
  cycle := by funext x; simp [turn,spin_period]
  plus := by intro i j x; simp [turn,spin_add]
  mono := fun i _ _ h => ⟨spin_mono i h.1,h.2⟩
  stable := fun _ i _ h => spin_good i _ h

lemma turn_here {l : List (Wall p n)} (hl : here N M l) (i : ℕ) :
    here N M (wheel.slideList i l) := by
  obtain ⟨j,hj,h⟩ := hl
  exact ⟨j,hj,valmap (wheel.mono i) (fun z hz => ⟨spin_good _ _ hz.1,hz.2⟩) h⟩

def down (M : ℕ) (f : Co p (Wall p n)) : Co p (Supp p n) :=
  fun l => ∑ j ∈ range M, stepK (face j) (face (j+1)) f l

lemma down_formula (f : Co p (Wall p n)) (M : ℕ) (l : List (Supp p n)) :
    down M (d f) l + d (down M f) l = f (l.map (face M)) - f (l.map (face 0)) := by
  unfold down
  rw [dsum (range M) (fun j => stepK (face j) (face (j+1)) f), ← sum_add_distrib]
  simp_rw [step_formula]
  exact sum_range_sub (fun i => f (l.map (face i))) M

lemma down_op (e : Bool) (f : Co p (Wall p n)) (M : ℕ) :
    orbit.op e (down M f) = down M (wheel.op e f) := by
  have shift (i j : ℕ) (l : List (Supp p n)) :
      stepK (face j) (face (j+1)) (fun t => f (wheel.slideList i t)) l =
      stepK (face j) (face (j+1)) f (orbit.slideList i l) :=
    step_nat (g := spin i) (h := turn i) (fun _ => rfl) (fun _ => rfl) f l
  funext l
  cases e
  · simp only [Action.op,Bool.false_eq_true,if_false,Action.tr,down]
    rw [sum_comm]
    exact sum_congr rfl (fun j _ => by
      unfold Action.tr
      rw [step_sum _ _ (range p) (fun i t => f (wheel.slideList i t))]
      exact sum_congr rfl fun i _ => (shift i j l).symm)
  · simp only [Action.op,if_true,Pi.sub_apply,down]
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun j _ => by rw [stepKsub,shift])

lemma down_eq (f g : Co p (Wall p n)) (h : ∀ l, here N M l → f l = g l)
    {l : List (Supp p n)} (hl : Valid (Good N) l) : down M f l = down M g l := by
  apply sum_congr rfl
  intro j hj
  rw [← sub_eq_zero, ← stepKsub]
  have mono (a : ℕ) : Monotone (face (n := n) (p := p) a) := by
    intro x y hxy
    exact ⟨hxy,le_rfl⟩
  have ff : face (n := n) (p := p) j ≤ face (j+1) := by
    intro x
    exact ⟨le_rfl,Nat.le_succ j⟩
  apply step_zero (Q := band N j) (mono j) (mono (j+1))
    (fun s hs => ⟨hs,le_rfl,Nat.le_succ _⟩) (fun s hs => ⟨hs,Nat.le_succ _,le_rfl⟩)
    ff hl
  exact fun t ht => sub_eq_zero.mpr (h _ ⟨j,mem_range.mp hj,ht⟩)

lemma down_zero {f : Co p (Wall p n)} (h : ∀ l, here N M l → f l = 0)
    {l : List (Supp p n)} (hl : Valid (Good N) l) : down M f l = 0 := by
  have e := down_eq f 0 h hl
  rw [e]
  exact sum_eq_zero fun j _ => by
    simpa using stepKsub (face j) (face (j+1)) (0 : Co p (Wall p n)) 0 l


def palette (c : Wall p n → Option (Pair p k)) (l : List (Wall p n)) :=
  univ.filter fun z => some z ∈ keys c l

lemma pal_mem {c : Wall p n → Option (Pair p k)} {l : List (Wall p n)} {z} :
    z ∈ palette c l ↔ ∃ x ∈ l, c x = some z := by rw [palette,Finset.mem_filter]; simp [keys]

lemma pal_sub {c : Wall p n → Option (Pair p k)} {l t : List (Wall p n)}
    (h : t.Sublist l) : palette c t ⊆ palette c l := by
  intro z hz
  obtain ⟨x,hx,he⟩ := pal_mem.mp hz
  exact pal_mem.mpr ⟨x,h.subset hx,he⟩

variable (c : Wall p n → Option (Pair p k)) (b : Wall p n → ZMod p)

structure Data (N M : ℕ) : Prop where
  pos : 0 < M
  rotate : ∀ x : Wall p n, Good N x.1 → x.2 ≤ M → ∀ i, c (turn i x) = (c x).map (NeckCyclic.rotate i)
  sign : ∀ x : Wall p n, Good N x.1 → x.2 ≤ M → ∀ i, b (turn i x) = b x
  first : ∀ s, Good N s → c (face 0 s) = none ∧ b (face 0 s) = 0
  last : ∀ s, Good N s → c (face M s) = none ∧ b (face M s) = 1
  agree : ∀ l, here N M l → palette c l = ∅ → ∀ x ∈ l, ∀ y ∈ l, b x = b y
  absent : ∀ l, here N M l → ∀ a, ∃ i, (a,i) ∉ palette c l

variable {c b}
lemma entry {l : List (Wall p n)} (hl : here N M l) {x} (hx : x ∈ l) :
    Good N x.1 ∧ x.2 ≤ M := by
  obtain ⟨j,hj,h⟩ := hl
  obtain ⟨g,_,hh⟩ := h.2 _ hx
  exact ⟨g,hh.trans hj⟩

lemma pal_rot (H : Data c b N M) {l : List (Wall p n)} (hl : here N M l) (i : ℕ) :
    palette c (wheel.slideList i l) = (palette c l).image (rotate i) := by
  ext z
  rw [pal_mem,mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    change c (turn i y) = some z at he
    rw [H.rotate y (entry hl hy).1 (entry hl hy).2] at he
    cases ec : c y with
    | none => simp [ec] at he
    | some u => exact ⟨u,pal_mem.mpr ⟨y,hy,ec⟩,by simpa [ec] using he⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨y,hy,he⟩ := pal_mem.mp hu
    exact ⟨turn i y,List.mem_map.mpr ⟨y,hy,rfl⟩,by
      rw [H.rotate y (entry hl hy).1 (entry hl hy).2,he]; rfl⟩

def μ (c : Wall p n → Option (Pair p k)) : Co p (Wall p n) := fun l => NeckCyclic.weight (palette c l)

def corner (b : Wall p n → ZMod p) : Co p (Wall p n)
  | [x] => b x
  | _ => 0

lemma corner_closed (H : Data c b N M) {l} (hl : here N M l) (hem : palette c l = ∅) :
    d (corner b) l = 0 := by
  cases l with
  | nil => rfl
  | cons x l =>
    let u : Co p (Wall p n) := fun t => if t = [] then b x else 0
    rw [dcongr _ (d u) _ ?_,dd]
    · rfl
    intro t ht
    cases t with
    | nil => rfl
    | cons y t =>
      have eq : b x = b y := H.agree _ hl hem _ (by simp) _ (ht.subset (by simp))
      have e : (fun v => u (y::v)) = 0 := by funext v; simp [u]
      have dz : d (0 : Co p (Wall p n)) t = 0 := by simpa using dsub (0 : Co p (Wall p n)) 0 t
      rw [d,e,dz,sub_zero]
      cases t <;> simp [corner,u,eq]

lemma corner_norm (H : Data c b N M) {l} (hl : here N M l) : wheel.op false (d (corner b)) l = 0 := by
  rw [Action.op_d]
  have e (t : List (Wall p n)) (ht : t.Sublist l) :
      wheel.op false (corner b) t = 0 := by
    change ∑ i ∈ range p, corner b (wheel.slideList i t) = 0
    match t with
    | [] => simp [corner,Action.slideList]
    | [x] =>
      have hx := entry hl (x := x) (ht.subset (by simp))
      simp [Action.slideList,wheel,corner,H.sign x hx.1 hx.2]
    | _::_::_ => simp [corner,Action.slideList]
  rw [dcongr _ (0 : Co p (Wall p n)) _ e]
  simpa using dsub (0 : Co p (Wall p n)) 0 l


lemma vanish (H : Data c b N M) (e : Bool) (f : Co p (Wall p n)) (df : d f = 0)
    (m : ℕ) (hf : ∀ l, here N M l → (palette c l).card ≤ m → f l = 0)
    (l : List (Wall p n)) (hl : here N M l) (h : (palette c l).card ≤ m+1) :
    d (wheel.lift (μ c) e f) l = 0 := by
  -- On deletions with unchanged labels freeze the selector. All other
  -- terms vanish by induction, including all their cyclic translates.
  have freezes (t : List (Wall p n)) (ht : t.Sublist l) :
      (∀ i, μ c (wheel.slideList i t) = μ c (wheel.slideList i l)) ∨
      (∀ i, f (wheel.slideList i t) = 0) := by
    by_cases he : palette c t = palette c l
    · exact Or.inl (fun i => by unfold μ; rw [pal_rot H (sub_here hl ht),pal_rot H hl,he])
    have lt := card_lt_card (show palette c t ⊂ palette c l from
      ⟨pal_sub ht,fun h => he (Subset.antisymm (pal_sub ht) h)⟩)
    have hv := sub_here hl ht
    exact Or.inr fun i => hf _ (turn_here hv _) ((show (palette c (wheel.slideList i t)).card ≤ (palette c t).card from by rw [pal_rot H hv]; exact card_image_le).trans (by omega))
  cases e
  · refine (dcongr _ (fun t => μ c l * f t) l ?_).trans ?_
    · intro t ht
      change μ c t * f t = _
      rcases freezes t ht with e|e
      · have ee := e 0
        rw [Action.g0,Action.g0] at ee
        rw [ee]
      · have ee := e 0
        rw [Action.g0] at ee
        rw [ee,mul_zero,mul_zero]
    · rw [dmul,df,Pi.zero_apply,mul_zero]
  · refine (dcongr _ (fun t => ∑ i ∈ range p, -μ c (wheel.slideList i l) * wheel.tr f i t) l ?_).trans ?_
    · intro t ht
      simp only [Action.lift,if_true]
      apply sum_congr rfl
      intro i _
      rcases freezes t ht with e|e
      · rw [e i]; ring
      · have ee : wheel.tr f i t = 0 := sum_eq_zero fun j _ => e j
        rw [ee,neg_zero,mul_zero,mul_zero]
    · rw [dsum (range p) (fun i t => -μ c (wheel.slideList i l) * wheel.tr f i t)]
      apply sum_eq_zero
      intro i _
      rw [dmul, Action.dtr, df]
      simp [Action.tr]


lemma lift_empty (H : Data c b N M) (e : Bool) (f : Co p (Wall p n))
    {l} (hl : here N M l) (hem : palette c l = ∅) : wheel.lift (μ c) e f l = 0 := by
  cases e <;> simp [Action.lift,μ,pal_rot H hl,hem,NeckCyclic.weight,NeckCyclic.tags]

lemma invert [Fact p.Prime] (H : Data c b N M) (e : Bool) (f : Co p (Wall p n))
    (op : ∀ l, here N M l → wheel.op (!e) f l = 0)
    (zero : ∀ l, here N M l → palette c l = ∅ → f l = 0) :
    ∀ l, here N M l → wheel.op e (wheel.lift (μ c) e f) l = f l := by
  intro l hl
  by_cases he : palette c l = ∅
  · have hz (i) := lift_empty H e f (turn_here hl i) (by rw [pal_rot H hl,he,image_empty])
    have h0 := lift_empty H e f hl he
    rw [zero l hl he]
    cases e <;> simp only [Action.op,Bool.false_eq_true,if_false,if_true,Pi.sub_apply,hz,h0,
      sub_self,Action.tr,sum_const_zero]
  have hμ : wheel.tr (μ c) p l = 1 := by
    simp only [Action.tr,μ,pal_rot H hl]
    exact weight_orbit _ (nonempty_iff_ne_empty.mpr he) (H.absent l hl)
  cases e
  · exact wheel.lift_tr _ _ l hμ (fun i => op _ (turn_here hl i))
  · exact wheel.lift_diff _ _ l hμ (op _ hl)

lemma ends_zero (H : Data c b N M) (e : Bool) (f : Co p (Wall p n))
    {l : List (Supp p n)} (hl : Valid (Good N) l) :
    down M (d (wheel.lift (μ c) e f)) l = -d (down M (wheel.lift (μ c) e f)) l := by
  have aux (j : ℕ) (hj : j ≤ M) (hend : ∀ s, Good N s → c (face j s) = none) :
      wheel.lift (μ c) e f (l.map (face j)) = 0 := by
    apply lift_empty H e f (here_face j hj H.pos hl)
    apply eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨x,hx,he⟩ := pal_mem.mp hz
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hx
    rw [hend s (hl.2 s hs)] at he
    contradiction
  have he := down_formula (wheel.lift (μ c) e f) M l
  rw [aux M le_rfl (fun s hs => (H.last s hs).1),
    aux 0 (Nat.zero_le _) (fun s hs => (H.first s hs).1),sub_zero] at he
  exact eq_neg_of_add_eq_zero_left he

lemma corner_one (H : Data c b N M) (s : Supp p n) (hs : Good N s) :
    down M (d (corner b)) [s] = 1 := by
  have h := down_formula (corner b) M [s]
  have he : down M (corner b) [] = 0 := by simp [down,stepK]
  simpa [d,corner,he,(H.last s hs).2,(H.first s hs).2] using h

lemma impossible [Fact p.Prime] (H : Data c b ((p-1)*k) M) : False := by
  let N := (p-1)*k
  have step : ∀ j ≤ N, ∃ (a : Ch p (Supp p n)) (e : Bool) (f : Co p (Wall p n)),
      Lives (Good j) a ∧ Cycle (orbit.act e a) ∧ d f = 0 ∧
      (∀ l, here N M l → wheel.op (!e) f l = 0) ∧
      (∀ l, here N M l → (palette c l).card ≤ j → f l = 0) ∧ a (down M f) ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      let s : Supp p n := fun _ => {0}
      let a : Ch p (Supp p n) := {
        toFun := fun v => v [s]
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
      have hs : Good 0 s := constGood _
      refine ⟨a,true,d (corner b),fun v hv => hv _ ⟨by simp,by simpa using hs⟩,?_,dd _,
        fun _ hl => corner_norm H hl,fun l hl h => corner_closed H hl (by simpa using h),?_⟩
      · intro v
        change d v ([s].map (spin 1)) - d v [s] = 0
        simp [d]
      · exact (corner_one H s (constGood _)).trans_ne one_ne_zero
    | succ j ih =>
      intro hj
      obtain ⟨a,e,f,ha,ca,df,hop,small,he⟩ := ih (by omega)
      obtain ⟨w,hw,bd⟩ := patch_fill _ _ (orbit.stable_act e ha) ca
      let L := wheel.lift (μ c) e f
      have cv := invert H e f hop (fun l hl hem => small _ hl (by simp [hem]))
      refine ⟨w,!e,d L,hw,?_,dd _,?_,vanish H e f df j small,?_⟩
      · intro v
        rw [Action.dual,Action.op_d,bd,Action.dual,Action.op_op,map_zero]
      · intro l hl
        rw [Bool.not_not,Action.op_d,dcongr _ f l (fun t ht => cv _ (sub_here hl ht)),df]
        rfl
      · have promote {i} (hi : i ≤ N) {l : List (Supp p n)} (hl : Valid (Good i) l) :
            Valid (Good N) l := by
          refine ⟨hl.1,fun s hs => ⟨(hl.2 _ hs).1,?_⟩⟩
          exact fun σ hσ => ((hl.2 _ hs).2 σ hσ).trans hi
        have eq : w (down M (d L)) = w (-d (down M L)) :=
          hw.congr (fun _ hl => ends_zero H e f (promote hj hl))
        rw [eq,map_neg,bd,Action.dual,down_op]
        have hz : a (down M (wheel.op e L)) = a (down M f) :=
          ha.congr (fun l hl => down_eq _ _ cv (promote (by omega) hl))
        rw [hz]
        exact neg_ne_zero.mpr he
  obtain ⟨a,e,f,ha,_,_,_,small,he⟩ := step N le_rfl
  exact he (ha _ fun _ hl => down_zero (fun l h => small _ h (keys_bound _ (H.absent l h))) hl)


lemma order {A : Type} [Preorder A] {l : List A}
    (h : l.Pairwise (· ≤ ·)) : ∀ x ∈ l, ∀ y ∈ l, x ≤ y ∨ y ≤ x := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    intro u hu v hv
    rcases List.mem_cons.mp hu with rfl|hu' <;> rcases List.mem_cons.mp hv with rfl|hv'
    · exact Or.inl le_rfl
    · exact Or.inl (hx v hv')
    · exact Or.inr (hx u hu')
    · exact ih ht _ hu' _ hv'

end
end NeckTube

open NeckCyclic NeckTube in
theorem necklace_prime_transition_chain {n p k M : ℕ} [NeZero p] [Fact p.Prime] (hm : 0 < M)
    (c : ((Fin n → Set (Fin p)) × ℕ) → Option (Fin k × Fin p))
    (b : ((Fin n → Set (Fin p)) × ℕ) → Bool)
    (hc : ∀ x, Good ((p-1)*k) x.1 → x.2 ≤ M → ∀ i : Fin p,
      c (fun j a => a-i ∈ x.1 j,x.2) = (c x).map (fun z => (z.1,z.2+i)) ∧
      b (fun j a => a-i ∈ x.1 j,x.2) = b x)
    (he : ∀ s, Good ((p-1)*k) s →
      c (s,0) = none ∧ b (s,0) = false ∧ c (s,M) = none ∧ b (s,M) = true)
    (ha : ∀ x y, Good ((p-1)*k) x.1 → Good ((p-1)*k) y.1 →
      x ≤ y → y.2 ≤ M → y.2 ≤ x.2+1 → c x = none → c y = none → b x = b y) :
    ∃ (a : Fin k) (j : ℕ) (s : Fin p → (Fin n → Set (Fin p)) × ℕ),
      j < M ∧ (∀ i, Good ((p-1)*k) (s i).1 ∧ j ≤ (s i).2 ∧ (s i).2 ≤ j+1) ∧
      (∀ i u, s i ≤ s u ∨ s u ≤ s i) ∧ ∀ i, c (s i) = some (a,i) := by
  classical
  let N := (p-1)*k
  let w := fun x => if b x then (1 : ZMod p) else 0
  by_contra hn
  refine impossible (c := c) (b := w) (M := M) ⟨hm,?_,?_,?_,?_,?_,?_⟩
  · exact fun x h t i => (hc x h t (Fin.ofNat p i)).1
  · intro x h t i
    have hh : b (turn i x) = b x := (hc x h t (Fin.ofNat p i)).2
    simp [w,hh]
  · intro s hs
    exact ⟨(he s hs).1,by simp [w,face,(he s hs).2.1]⟩
  · intro s hs
    exact ⟨(he s hs).2.2.1,by simp [w,face,(he s hs).2.2.2]⟩
  · intro l hl hem x hx y hy
    obtain ⟨j,hj,hl⟩ := hl
    have h (u) (hu : u ∈ l) : c u = none := by
      cases e : c u with
      | none => rfl
      | some z =>
        have ez : z ∈ palette c l := pal_mem.mpr ⟨u,hu,e⟩
        simp [hem] at ez
    have eq (u v) (hu : u ∈ l) (hv : v ∈ l) (le : u ≤ v) : w u = w v := by
      obtain ⟨gu,lo,_⟩ := hl.2 _ hu
      obtain ⟨gv,_,hi⟩ := hl.2 _ hv
      have e := ha _ _ gu gv le (hi.trans hj) (hi.trans (Nat.succ_le_succ lo)) (h _ hu) (h _ hv)
      simp [w,e]
    exact (NeckTube.order hl.1 x hx y hy).elim (eq _ _ hx hy) (fun h => (eq _ _ hy hx h).symm)
  · rintro l ⟨j,hj,hl⟩ a
    by_contra! h
    choose s hs ec using (fun i => pal_mem.mp (h i))
    exact hn ⟨a,j,s,hj,fun i => hl.2 _ (hs i),
      fun i u => NeckTube.order hl.1 _ (hs i) _ (hs u),ec⟩
