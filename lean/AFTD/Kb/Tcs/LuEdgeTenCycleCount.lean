import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeCycleHalfWordCount

/-!
# lu_edge_ten_cycle_count

Topic: graphs   Node: 9e377ce9fe71

Provenance: original. Related work: Proposed here for OP-3535. Problem 1 of https://doi.org/10.3390/axioms15080626 asks for edge multiplicities and treats dimension four. Twisted half-turn closure is in https://mathdiscoveries.org/results/lazebnik-ustimenko (v5, Theorem 12 and Proposition 13).

Let F be a finite field in Type 0 of order q. For k equal to five or six and any adjacent vertices x,y in the graph lazebnik_ustimenko_lambda_graph F k, the number of simple 10-cycles with fixed first step x to y is (q−1)² times ((q−2)(q−3)+qR), where R is the number of distinct field elements b satisfying b²+3b+1=0. There is no characteristic restriction.
-/

set_option maxHeartbeats 1600000

namespace LUEdge
open Polynomial LUWalk SimpleGraph SimpleGraph.Walk
variable {F : Type} [Field F] {k n : ℕ}

abbrev Triple (F : Type) := F × F × F
def eqn (r : Triple F) : Prop :=
  r.1 ≠ 0 ∧ r.2.1 ≠ 0 ∧ (1-r.2.1)*r.2.2 = (r.1+r.2.1)^2+r.1
def lastVal (r : Triple F) : F := -1-r.1-r.2.1-r.2.2
def good (r : Triple F) : Prop := eqn r ∧ r.2.2 ≠ 0 ∧ lastVal r ≠ 0
def quad (b : F) : Prop := b^2+3*b+1=0

theorem split_card {α : Type} [Finite α] (P R : α → Prop) :
    Nat.card {a // P a} = Nat.card {a // P a ∧ R a} + Nat.card {a // P a ∧ ¬ R a} := by
  classical
  let e : {a // P a} ≃ {a // P a ∧ R a} ⊕ {a // P a ∧ ¬ R a} := {
    toFun := fun a => if h : R a.val then .inl ⟨a.val,a.property,h⟩ else .inr ⟨a.val,a.property,h⟩
    invFun := Sum.elim (fun a => ⟨a.val,a.property.1⟩) (fun a => ⟨a.val,a.property.1⟩)
    left_inv := by intro a; by_cases h : R a.val <;> simp [h]
    right_inv := by rintro (⟨a,h,g⟩|⟨a,h,g⟩) <;> simp [g] }
  rw [Nat.card_congr e,Nat.card_sum]

theorem card_by {α β : Type} {P : α → Prop} (f : β → α) (g : α → β)
    (h : ∀ b, P (f b)) (a : ∀ b, g (f b) = b) (b : ∀ x, P x → f (g x) = x) :
    Nat.card {x // P x} = Nat.card β :=
  Nat.card_congr {
    toFun := fun x => g x.val, invFun := fun y => ⟨f y,h y⟩,
    left_inv := fun x => Subtype.ext (b x.val x.property), right_inv := a}

theorem pred_card {α β : Type} {P : α → Prop} {Q : β → Prop}
    (f : β → α) (g : α → β) (h : ∀ b, Q b → P (f b)) (i : ∀ x, P x → Q (g x))
    (a : ∀ b, Q b → g (f b) = b) (b : ∀ x, P x → f (g x) = x) :
    Nat.card {x // P x} = Nat.card {y // Q y} :=
  Nat.card_congr {
    toFun := fun x => ⟨g x.val,i x.val x.property⟩,
    invFun := fun y => ⟨f y.val,h y.val y.property⟩,
    left_inv := fun x => Subtype.ext (b x.val x.property),
    right_inv := fun y => Subtype.ext (a y.val y.property)}

theorem card_sep {α β : Type} [Finite α] [Finite β] (P : α → Prop) (Q : β → Prop) :
    Nat.card {z : α × β // P z.1 ∧ Q z.2} =
      Nat.card {a : α // P a} * Nat.card {b : β // Q b} := by
  rw [← Nat.card_prod]
  exact Nat.card_congr {
    toFun := fun z => (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩),
    invFun := fun z => ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩,
    left_inv := fun _ => rfl,right_inv := fun _ => rfl}

theorem avoid_one [Finite F] : Nat.card {u : F // u ≠ 0} = Nat.card F - 1 := by
  classical
  letI := Fintype.ofFinite F
  simp [Nat.card_eq_fintype_card,Fintype.card_subtype_compl]

theorem avoid_two [Finite F] (a : F) (h : a ≠ 0) :
    Nat.card {u : F // u ≠ 0 ∧ u ≠ a} = Nat.card F - 2 := by
  have H := split_card (fun u : F => u ≠ 0) (fun u => u = a)
  have C : Nat.card {u : F // u ≠ 0 ∧ u = a} = 1 := by
    rw [Nat.card_eq_one_iff_exists]
    exact ⟨⟨a,h,rfl⟩,fun u => Subtype.ext u.property.2⟩
  rw [avoid_one,C] at H
  change Nat.card F - 1 = 1 + Nat.card {u : F // u ≠ 0 ∧ u ≠ a} at H
  omega


theorem raw_count [Finite F] :
    Nat.card {r : Triple F // eqn r} =
      Nat.card {b : F // quad b} * Nat.card F + (Nat.card F-1)*(Nat.card F-2) := by
  have c1 : Nat.card {r : Triple F // eqn r ∧ r.2.1 = 1} =
      Nat.card {s : F × F // quad s.1 ∧ True} := by
    refine pred_card (fun s => (s.1,1,s.2)) (fun r => (r.1,r.2.2)) ?_ ?_ (by intros;rfl) ?_
    · rintro ⟨b,d⟩ ⟨h,_⟩
      change b^2 + 3*b + 1=0 at h
      refine ⟨⟨?_,one_ne_zero,?_⟩,rfl⟩
      · change b ≠ 0
        rintro rfl
        simp at h
      · change (1-1)*d = (b+1)^2+b
        linear_combination -h
    · rintro ⟨b,c,d⟩ ⟨⟨_,_,e⟩,hc⟩
      change c=1 at hc
      change (1-c)*d = (b+c)^2+b at e
      subst c
      exact ⟨show b^2+3*b+1=0 by linear_combination -e,trivial⟩
    · rintro ⟨b,c,d⟩ ⟨_,hc⟩
      change c=1 at hc
      subst c
      rfl
  have c2 : Nat.card {r : Triple F // eqn r ∧ ¬ r.2.1 = 1} =
      Nat.card {s : F × F // s.1 ≠ 0 ∧ (s.2 ≠ 0 ∧ s.2 ≠ 1)} := by
    refine pred_card (fun s => (s.1,s.2,((s.1+s.2)^2+s.1)/(1-s.2))) (fun r => (r.1,r.2.1))
      ?_ (fun _ h => ⟨h.1.1,h.1.2.1,h.2⟩) (by intros;rfl) ?_
    · rintro ⟨b,c⟩ ⟨hb,hc,he⟩
      exact ⟨⟨hb,hc,mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm he))⟩,he⟩
    · rintro ⟨b,c,d⟩ ⟨⟨_,_,e⟩,hc⟩
      change c ≠ 1 at hc
      change (1-c)*d = (b+c)^2+b at e
      change (b,c,((b+c)^2+b)/(1-c)) = (b,c,d)
      rw [←e,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (Ne.symm hc))]
  have ct : Nat.card {z : F // True} = Nat.card F :=
    card_by (fun x => x) (fun x => x) (fun _ => trivial) (by intros;rfl) (by intros;rfl)
  rw [split_card eqn (fun r => r.2.1=1),c1,c2,card_sep quad (fun _ => True),ct,
    card_sep (fun b => b ≠ 0) (fun c => c ≠ 0 ∧ c ≠ 1),avoid_one,avoid_two 1 one_ne_zero]

theorem lost_left [Finite F] :
    Nat.card {r : Triple F // eqn r ∧ r.2.2 = 0} = Nat.card F - 2 := by
  rw [←avoid_two (F:=F) (-1) (by simp)]
  refine pred_card (fun s => (-s^2,s+s^2,0)) (fun r => r.1+r.2.1) ?_ ?_ ?_ ?_
  · intro s hs
    refine ⟨⟨neg_ne_zero.mpr (pow_ne_zero 2 hs.1),?_,?_⟩,rfl⟩
    · change s+s^2 ≠ 0
      rw [show s+s^2 = s*(s+1) by ring]
      exact mul_ne_zero hs.1 (by intro e;apply hs.2;linear_combination e)
    · dsimp;ring
  · rintro ⟨b,c,d⟩ ⟨⟨hb,hc,e⟩,hd⟩
    change d = 0 at hd
    change b ≠ 0 at hb
    change c ≠ 0 at hc
    change (1-c)*d = (b+c)^2+b at e
    subst d
    change b+c ≠ 0 ∧ b+c ≠ -1
    constructor
    · intro H
      apply hb
      rw [H] at e
      linear_combination -e
    · intro H
      apply hc
      rw [H] at e
      linear_combination H + e
  · intros;dsimp;ring
  · rintro ⟨b,c,d⟩ ⟨⟨_,_,e⟩,hd⟩
    change d=0 at hd
    change (1-c)*d = (b+c)^2+b at e
    subst d
    dsimp
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp <;> first | linear_combination e | linear_combination -e

theorem lost_right [Finite F] :
    Nat.card {r : Triple F // (eqn r ∧ ¬ r.2.2 = 0) ∧ lastVal r = 0} = Nat.card F - 2 := by
  rw [←avoid_two (F:=F) (-1) (by simp)]
  refine pred_card (fun b => (b,-(b+1)^2/b,(b+1)/b)) (fun r => r.1) ?_ ?_ (by intros;rfl) ?_
  · intro b hb
    have h := hb.1
    have p : b+1 ≠ 0 := by intro e;apply hb.2;linear_combination e
    refine ⟨⟨⟨h,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 p)) h,?_⟩,
      div_ne_zero p h⟩,?_⟩
    · dsimp;field_simp;ring
    · dsimp [lastVal];field_simp;ring
  · rintro ⟨b,c,d⟩ ⟨⟨⟨hb,hc,e⟩,hd⟩,hx⟩
    change (1-c)*d = (b+c)^2+b at e
    change -1-b-c-d=0 at hx
    have id : d*b=b+1 := by linear_combination e + (1-b-c)*hx
    change d ≠ 0 at hd
    change b ≠ 0 at hb
    refine ⟨hb,?_⟩
    change b ≠ -1
    intro E
    apply mul_ne_zero hd hb
    rw [id,E];ring
  · rintro ⟨b,c,d⟩ ⟨⟨⟨hb,hc,e⟩,hd⟩,hx⟩
    change b ≠ 0 at hb
    change (1-c)*d = (b+c)^2+b at e
    change -1-b-c-d=0 at hx
    have id : d*b=b+1 := by linear_combination e + (1-b-c)*hx
    dsimp
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change -(b+1)^2/b=c
      rw [div_eq_iff hb]
      linear_combination b*hx + id
    · change (b+1)/b=d
      rw [div_eq_iff hb,id]

theorem good_count [Finite F] :
    Nat.card {r : Triple F // good r} =
    (Nat.card F - 2)*(Nat.card F - 3) + Nat.card F * Nat.card {b : F // quad b} := by
  have h1 := split_card (@eqn F _) (fun r => r.2.2 = 0)
  have h2 := split_card (fun r : Triple F => eqn r ∧ ¬ r.2.2 = 0) (fun r => lastVal r = 0)
  rw [raw_count,lost_left] at h1
  rw [lost_right] at h2
  rw [show good (F:=F) = (fun r => (eqn r ∧ ¬ r.2.2=0) ∧ ¬ lastVal r=0) by
      funext r;exact propext and_assoc.symm]
  dsimp only
  have c : (Nat.card F-1)*(Nat.card F-2) =
      (Nat.card F-2)*(Nat.card F-3) + 2*(Nat.card F-2) := by
    cases hn : Nat.card F with
    | zero => decide
    | succ a =>
      cases a with
      | zero => decide
      | succ a =>
        cases a with
        | zero => decide
        | succ a => simp;ring
  rw [c,mul_comm (Nat.card {b : F // quad b})] at h1
  omega


theorem transfer5 (a b c d e f : F) :
    lu_transfer [a,b,c,d,e] 0 0 + C f*lu_transfer [a,b,c,d,e] 1 1 =
    C [a,b,c,d,e].prod * X^5 ↔
      a*b*c+a*b*e+a*d*e+b*c*d*f+c*d*e = 0 ∧ a+b*f+c+d*f+e = 0 := by
  let A := a*b*c+a*b*e+a*d*e+b*c*d*f+c*d*e
  let B := a+b*f+c+d*f+e
  have id : lu_transfer [a,b,c,d,e] 0 0 + C f*lu_transfer [a,b,c,d,e] 1 1 -
      C [a,b,c,d,e].prod * X^5 = C A * X^3 + C B * X := by
    simp [lu_transfer,Matrix.mul_apply,Fin.sum_univ_two,A,B]
    ring
  rw [←sub_eq_zero,id]
  change _ ↔ A = 0 ∧ B = 0
  constructor
  · intro h
    have p := congrArg (fun l : F[X] => l.coeff 3) h
    have q := congrArg (fun l : F[X] => l.coeff 1) h
    norm_num [coeff_C_mul,coeff_X_pow,coeff_X] at p q
    exact ⟨p,q⟩
  · rintro ⟨h,g⟩
    simp [h,g]

theorem normalized (a b c d e f : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    let u := a/c
    let v := a*b/(c*d)
    let w := a*b/(d*e)
    let z := f*b/e
    (a*b*c+a*b*e+a*d*e+b*c*d*f+c*d*e = 0 ∧ a+b*f+c+d*f+e = 0) ↔
      (1-v)*w = (u+v)^2 + u ∧ z = -1-u-v-w := by
  intro u v w z
  have H : a*b*c+a*b*e+a*d*e+b*c*d*f+c*d*e =
      c*d*e*(1+u+v+w+z) := by dsimp [u,v,w,z];field_simp;ring
  have G : a+b*f+c+d*f+e = c*d*e/(a*b) * (v+u*w+v*z+w+z*u) := by
    dsimp [u,v,w,z];field_simp;ring
  rw [H,G,mul_eq_zero_iff_left (by exact mul_ne_zero (mul_ne_zero hc hd) he),
    mul_eq_zero_iff_left (div_ne_zero (mul_ne_zero (mul_ne_zero hc hd) he) (mul_ne_zero ha hb))]
  constructor
  · rintro ⟨p,q⟩
    exact ⟨by linear_combination q - (u+v)*p,by linear_combination p⟩
  · rintro ⟨p,q⟩
    exact ⟨by linear_combination q,by linear_combination p + (u+v)*q⟩


def five (r : (F × F) × Triple F) : List F :=
  let a := r.1.1
  let b := r.1.2
  let u := r.2.1
  let v := r.2.2.1
  let w := r.2.2.2
  [a,b,a/u,u*b/v,v*a/(u*w)]

def decode : List F → (F × F) × Triple F
  | [a,b,c,d,e] => ((a,b),a/c,a*b/(c*d),a*b/(d*e))
  | _ => ((0,0),0,0,0)

theorem five_decode (a b c d e : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    five (decode [a,b,c,d,e]) = [a,b,c,d,e] := by
  simp only [five,decode,List.cons.injEq]
  refine ⟨trivial,trivial,?_,?_,?_,trivial⟩ <;> field_simp

theorem decode_five (a b u v w : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    decode (five ((a,b),u,v,w)) = ((a,b),u,v,w) := by
  simp only [five,decode,Prod.mk.injEq]
  refine ⟨trivial,?_,?_,?_⟩ <;> field_simp

theorem decode_iff (a b c d e : F)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) :
    Pure 5 [a,b,c,d,e] ↔ good (decode [a,b,c,d,e]).2 := by
  let r : Triple F := (a/c,a*b/(c*d),a*b/(d*e))
  have h1 : r.1 ≠ 0 := div_ne_zero ha hc
  have h2 : r.2.1 ≠ 0 := div_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hc hd)
  have h3 : r.2.2 ≠ 0 := div_ne_zero (mul_ne_zero ha hb) (mul_ne_zero hd he)
  change _ ↔ good r
  constructor
  · rintro ⟨_,_,f,hf,ht⟩
    obtain ⟨eq,eq'⟩ := (normalized a b c d e f ha hb hc hd he).mp ((transfer5 ..).mp ht)
    have h4 : lastVal r = f*b/e := eq'.symm
    exact ⟨⟨h1,h2,eq⟩,h3,h4.symm ▸ div_ne_zero (mul_ne_zero hf hb) he⟩
  · rintro ⟨⟨_,_,eq⟩,_,h4⟩
    let f := lastVal r*e/b
    refine ⟨rfl,by simp [ha,hb,hc,hd,he],f,div_ne_zero (mul_ne_zero h4 he) hb,
      (transfer5 ..).mpr ((normalized a b c d e f ha hb hc hd he).mpr ⟨eq,?_⟩)⟩
    change f*b/e=lastVal r
    dsimp [f]
    field_simp

theorem five_count [Finite F] :
    Nat.card {u : List F // Pure 5 u} =
      (Nat.card F - 1)^2 * ((Nat.card F - 2)*(Nat.card F - 3) +
        Nat.card F * Nat.card {b : F // quad b}) := by
  let Q (s : F × F) := s.1 ≠ 0 ∧ s.2 ≠ 0
  have H : Nat.card {u : List F // Pure 5 u} =
      Nat.card {r : (F × F) × Triple F // Q r.1 ∧ good r.2} := by
    have cases5 (l : List F) (h : Pure 5 l) : ∃ a b c d e : F, l = [a,b,c,d,e] ∧
        a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 := by
      have hl := h.1
      have hz := h.2.1
      match l with
      | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl,by simpa using hz⟩
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at hl
    refine pred_card five decode ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,u,v,w⟩ ⟨⟨ha,hb⟩,h⟩
      have hu : u ≠ 0 := h.1.1
      have hv : v ≠ 0 := h.1.2.1
      have hw : w ≠ 0 := h.2.1
      change a ≠ 0 at ha
      change b ≠ 0 at hb
      apply (decode_iff a b (a/u) (u*b/v) (v*a/(u*w)) ha hb
        (div_ne_zero ha hu) (div_ne_zero (mul_ne_zero hu hb) hv)
        (div_ne_zero (mul_ne_zero hv ha) (mul_ne_zero hu hw))).mpr
      change good (decode (five ((a,b),u,v,w))).2
      rw [decode_five a b u v w ha hb hu hv hw]
      exact h
    · intro l h
      obtain ⟨a,b,c,d,e,rfl,ha,hb,hc,hd,he⟩ := cases5 l h
      exact ⟨⟨ha,hb⟩,(decode_iff a b c d e ha hb hc hd he).mp h⟩
    · rintro ⟨⟨a,b⟩,u,v,w⟩ ⟨⟨ha,hb⟩,h⟩
      exact decode_five a b u v w ha hb h.1.1 h.1.2.1 h.2.1
    · intro l h
      obtain ⟨a,b,c,d,e,rfl,ha,hb,hc,hd,he⟩ := cases5 l h
      exact five_decode a b c d e ha hb hc hd he
  rw [H,card_sep Q good,good_count]
  unfold Q
  rw [card_sep (fun a => a ≠ 0) (fun b => b ≠ 0),avoid_one,sq]

end LUEdge

theorem lu_edge_ten_cycle_count {F : Type} [Field F] [Finite F] {k : ℕ} (hk : k=5 ∨ k=6)
    {x y : LUWalk.V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k) x y 10 =
    (Nat.card F - 1)^2 * ((Nat.card F - 2)*(Nat.card F - 3) +
       Nat.card F * Nat.card {b : F // b^2 + 3*b + 1 = 0}) := by
  have h := lu_edge_cycle_half_word_count (k:=k) (n:=5) (by omega) (by omega)
    (.inr (by decide)) a
  exact h.trans LUEdge.five_count
