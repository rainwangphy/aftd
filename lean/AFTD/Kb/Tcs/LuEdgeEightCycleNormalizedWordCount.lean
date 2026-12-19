import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.LuEdgeCycleTransferCount
import AFTD.Kb.Tcs.LuEdgeTenCycleCount
import AFTD.Kb.Tcs.LuTransfer
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.C

/-!
# lu_edge_eight_cycle_normalized_word_count

Topic: graphs   Node: 780345265300

Provenance: helper lemma. OP-3535, Problem 1 of https://doi.org/10.3390/axioms15080626. Internal lemma for lu_edge_eight_cycle_count_dimension_three_prime_field.

At an oriented edge from the left in dimension three over a finite field of order q, the eight-cycle count equals (q−1)² times the number of normalized slope and displacement words satisfying the three moment equations. The slopes are 0,1,s,t with adjacent entries cyclically distinct and the displacements are 1,u,v,w, all nonzero.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace LUOct
open LUWalk LUEdge
variable {F : Type} [Field F]

theorem left_eq {x z : V F 3} (hx : x.isLeft = true) (hz : z.isLeft = true) :
    x = z ↔ get x 0 = get z 0 ∧ get x 2 = get z 2 ∧ get x 3 = get z 3 := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨h0,h2,h3⟩
    cases x with
    | inr => contradiction
    | inl x =>
      cases z with
      | inr => contradiction
      | inl z =>
        apply congrArg Sum.inl
        apply Subtype.ext
        change x.val 0 = z.val 0 at h0
        change x.val 2 = z.val 2 at h2
        change x.val 3 = z.val 3 at h3
        funext i
        fin_cases i
        · exact h0
        · exact x.property.trans (h2.trans z.property.symm)
        · exact h2
        · exact h3

theorem step {x y z : V F 3}
    (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y)
    (g : (lazebnik_ustimenko_lambda_graph F 3).Adj y z)
    (hx : x.isLeft = true) {d : F} (hd : get z 0 - get x 0 = d) :
    z.isLeft = true ∧ get z 2 - get x 2 = get y 0 * d ∧
      get z 3 - get x 3 = (get y 0)^2 * d := by
  have hz : z.isLeft = true := (flip g.symm).trans ((flip h).symm.trans hx)
  have h12 (v : V F 3) (hv : v.isLeft = true) : get v 1 = get v 2 := by
    cases v with
    | inl l => exact l.property
    | inr => contradiction
  have e := get_adj h (i:=2) le_rfl (by decide)
  have e' := get_adj g.symm (i:=2) le_rfl (by decide)
  have f := get_adj h (i:=3) (by decide) le_rfl
  have f' := get_adj g.symm (i:=3) (by decide) le_rfl
  norm_num [hx,hz,h12 x hx,h12 z hz] at e e' f f'
  have k : get z 2 - get x 2 = get y 0 * d := by
    linear_combination e' - e + get y 0 * hd
  refine ⟨hz,k,?_⟩
  linear_combination f' - f + get y 0 * k

theorem endpoints {p : ℕ → V F 3}
    (ha : ∀ i ≤ 8, (lazebnik_ustimenko_lambda_graph F 3).Adj (p i) (p (i+1))) :
    p 8 = p 0 ∧ p 9 = p 1 ↔
    p 8 = p 0 ∧ get (p 9) 0 = get (p 1) 0 := by
  constructor
  · rintro ⟨h,g⟩; exact ⟨h,by rw [g]⟩
  · rintro ⟨h,g⟩
    exact ⟨h,uniq (by decide : 2 ≤ 3) (ha 8 le_rfl).symm (by rw [h]; exact (ha 0 (by decide)).symm) g⟩
end LUOct

namespace LUOct
open LUWalk LUEdge
variable {F : Type} [Field F]

abbrev Shape (F : Type) := F × F × F × F × F

def valid (z : Shape F) : Prop :=
  let (s,t,u,v,w) := z
  s ≠ 1 ∧ t ≠ s ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
  1+u+v+w = 0 ∧ u+s*v+t*w = 0 ∧ u+s^2*v+t^2*w = 0

theorem moments {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (T s t u v w : F) :
    (a + u*a + v*a + w*a = 0 ∧
     T*a + (T+b)*(u*a) + (T+s*b)*(v*a) + (T+t*b)*(w*a) = 0 ∧
     T^2*a + (T+b)^2*(u*a) + (T+s*b)^2*(v*a) + (T+t*b)^2*(w*a) = 0) ↔
    (1+u+v+w = 0 ∧ u+s*v+t*w = 0 ∧ u+s^2*v+t^2*w = 0) := by
  constructor
  · rintro ⟨h,k,l⟩
    refine ⟨?_,?_,?_⟩
    · apply mul_left_cancel₀ ha
      linear_combination h
    · apply mul_left_cancel₀ (mul_ne_zero ha hb)
      linear_combination k - T * h
    · apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hb))
      linear_combination l - 2*T*k + T^2*h
  · rintro ⟨h,k,l⟩
    refine ⟨?_,?_,?_⟩
    · linear_combination a*h
    · linear_combination a*T*h + a*b*k
    · linear_combination a*T^2*h + 2*a*b*T*k + a*b^2*l
end LUOct

namespace LUOct
open LUWalk LUEdge
variable {F : Type} [Field F]
theorem close_iff {p : ℕ → V F 3}
    (adj : ∀ i ≤ 8, (lazebnik_ustimenko_lambda_graph F 3).Adj (p i) (p (i+1)))
    (hx : (p 0).isLeft = true) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    {s t u v w r : F}
    (hd : deltaList 8 p = [a,b,u*a,(s-1)*b,v*a,(t-s)*b,w*a,r]) :
    (p 8 = p 0 ∧ p 9 = p 1) ↔
    (1+u+v+w = 0 ∧ u+s*v+t*w = 0 ∧ u+s^2*v+t^2*w = 0) ∧ r = -t*b := by
  simp only [deltaList,List.cons.injEq,and_true] at hd
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := hd
  obtain ⟨l2,a0,b0⟩ := step (adj 0 (by decide)) (adj 1 (by decide)) hx h0
  obtain ⟨l4,a2,b2⟩ := step (adj 2 (by decide)) (adj 3 (by decide)) l2 h2
  obtain ⟨l6,a4,b4⟩ := step (adj 4 (by decide)) (adj 5 (by decide)) l4 h4
  obtain ⟨l8,a6,b6⟩ := step (adj 6 (by decide)) (adj 7 (by decide)) l6 h6
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 a0 a2 a4 a6 b0 b2 b4 b6
  have t1 : get (p 3) 0 = get (p 1) 0 + b := by linear_combination h1
  have t2 : get (p 5) 0 = get (p 1) 0 + s*b := by linear_combination h1+h3
  have t3 : get (p 7) 0 = get (p 1) 0 + t*b := by linear_combination h1+h3+h5
  rw [t1] at a2 b2
  rw [t2] at a4 b4
  rw [t3] at a6 b6
  rw [endpoints adj, left_eq l8 hx]
  rw [← moments ha hb (get (p 1) 0)]
  refine and_congr (and_congr ?_ (and_congr ?_ ?_)) ?_
  · constructor <;> intro h
    · linear_combination h - h0 - h2 - h4 - h6
    · linear_combination h + h0 + h2 + h4 + h6
  · constructor <;> intro h
    · linear_combination h - a0 - a2 - a4 - a6
    · linear_combination h + a0 + a2 + a4 + a6
  · constructor <;> intro h
    · linear_combination h - b0 - b2 - b4 - b6
    · linear_combination h + b0 + b2 + b4 + b6
  · constructor <;> intro h
    · linear_combination h - h7 - t3
    · linear_combination h + h7 + t3
end LUOct

namespace LUOct
open LUWalk LUEdge
variable {F : Type} [Field F]

theorem return_iff {x y : V F 3} (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y)
    (hx : x.isLeft = true) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (s t u v w r : F) :
    Return x y 4 [a,b,u*a,(s-1)*b,v*a,(t-s)*b,w*a,r] ↔
    valid (s,t,u,v,w) ∧ r = -t*b := by
  let l := [a,b,u*a,(s-1)*b,v*a,(t-s)*b,w*a,r]
  have key (hz : ∀ c ∈ l, c ≠ 0) :
      Return x y 4 l ↔
        (1+u+v+w = 0 ∧ u+s*v+t*w = 0 ∧ u+s^2*v+t^2*w = 0) ∧ r = -t*b := by
    obtain ⟨p,h0,h1,adj,hn,hd⟩ := realize_delta (by decide : 2 ≤ 3) l hz h
    have E := close_delta (n:=4) (by decide : 2 ≤ 3) p adj hn
    change Return (p 0) (p 1) 4 (deltaList 8 p) ↔ _ at E
    change deltaList 8 p = l at hd
    rw [hd,h0,h1] at E
    have hh := close_iff adj (by rw [h0,hx]) ha hb hd
    rw [h0,h1] at hh
    exact E.trans hh
  have iffZ : (∀ c ∈ l, c ≠ 0) ↔
      u ≠ 0 ∧ s ≠ 1 ∧ v ≠ 0 ∧ t ≠ s ∧ w ≠ 0 ∧ r ≠ 0 := by
    simp [l,ha,hb,mul_eq_zero,sub_eq_zero]
  constructor
  · intro hl
    obtain ⟨hu,hs,hv,ht,hw,hr⟩ := iffZ.mp hl.2.1
    obtain ⟨e,hr'⟩ := (key hl.2.1).mp hl
    exact ⟨⟨hs,ht,fun h0 => hr (by rw [hr',h0,neg_zero,zero_mul]),hu,hv,hw,e⟩,hr'⟩
  · rintro ⟨⟨hs,ht,ht0,hu,hv,hw,e⟩,rfl⟩
    exact (key (iffZ.mpr ⟨hu,hs,hv,ht,hw,mul_ne_zero (neg_ne_zero.mpr ht0) hb⟩)).mpr ⟨e,rfl⟩

def encode (z : (F × F) × Shape F) : List F :=
  let ((a,b),s,t,u,v,w) := z
  [a,b,u*a,(s-1)*b,v*a,(t-s)*b,w*a,-t*b]

def parse : List F → (F × F) × Shape F
  | [a,b,c,d,e,f,g,_] => ((a,b),1+d/b,1+d/b+f/b,c/a,e/a,g/a)
  | _ => 0

theorem parse_encode (a b s t u v w : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    parse (encode ((a,b),s,t,u,v,w)) = ((a,b),s,t,u,v,w) := by
  simp [encode,parse,ha,hb]

theorem recover {x y : V F 3} (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y)
    (hx : x.isLeft = true) (l : List F) (hl : Return x y 4 l) :
    ((parse l).1.1 ≠ 0 ∧ (parse l).1.2 ≠ 0) ∧ valid (parse l).2 ∧ encode (parse l) = l := by
  have len : l.length = 8 := hl.1
  match l with
  | [a,b,c,d,e,f,g,r] =>
    have ha : a ≠ 0 := hl.2.1 a (by simp)
    have hb : b ≠ 0 := hl.2.1 b (by simp)
    let s := 1+d/b
    let t := s+f/b
    have ed : (s-1)*b=d := by simp [s,hb]
    have ef : (t-s)*b=f := by simp [t,hb]
    have hh := return_iff h hx ha hb s t (c/a) (e/a) (g/a) r
    rw [div_mul_cancel₀ _ ha,ed,div_mul_cancel₀ _ ha,ef,div_mul_cancel₀ _ ha] at hh
    obtain ⟨hz,hr⟩ := hh.mp hl
    refine ⟨⟨ha,hb⟩,hz,?_⟩
    change [a,b,c/a*a,(s-1)*b,e/a*a,(t-s)*b,g/a*a,-t*b] = _
    rw [div_mul_cancel₀ _ ha,ed,div_mul_cancel₀ _ ha,ef,div_mul_cancel₀ _ ha,hr]
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] | [_,_,_,_,_,_] |
    [_,_,_,_,_,_,_] | _::_::_::_::_::_::_::_::_::_ => simp at len

theorem reduce_card [Finite F] {x y : V F 3}
    (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y) (hx : x.isLeft = true) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 3) x y 8 =
      (Nat.card F - 1)^2 * Nat.card {z : Shape F // valid z} := by
  have e := count_return (k:=3) (n:=4) (by decide) (by decide) h
  let Q (z : F × F) := z.1 ≠ 0 ∧ z.2 ≠ 0
  have hh : Nat.card {l // Return x y 4 l} =
      Nat.card {z : (F × F) × Shape F // Q z.1 ∧ valid z.2} := by
    refine pred_card encode parse ?_ ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,s,t,u,v,w⟩ ⟨⟨ha,hb⟩,hz⟩
      exact (return_iff h hx ha hb s t u v w (-t*b)).mpr ⟨hz,rfl⟩
    · intro l hl
      obtain ⟨hab,hz,_⟩ := recover h hx l hl
      exact ⟨hab,hz⟩
    · rintro ⟨⟨a,b⟩,s,t,u,v,w⟩ ⟨⟨ha,hb⟩,_⟩
      exact parse_encode a b s t u v w ha hb
    · intro l hl
      exact (recover h hx l hl).2.2
  rw [hh,card_sep Q valid] at e
  unfold Q at e
  rw [card_sep (fun a => a ≠ 0) (fun b => b ≠ 0),avoid_one,← sq] at e
  exact e
end LUOct

theorem lu_edge_eight_cycle_normalized_word_count {F : Type} [Field F] [Finite F]
    {x y : LUWalk.V F 3} (h : (lazebnik_ustimenko_lambda_graph F 3).Adj x y)
    (hx : x.isLeft = true) :
    simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F 3) x y 8 =
      (Nat.card F - 1)^2 * Nat.card {z : F × F × F × F × F //
        let (s,t,u,v,w) := z
        s ≠ 1 ∧ t ≠ s ∧ t ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
        1+u+v+w = 0 ∧ u+s*v+t*w = 0 ∧ u+s^2*v+t^2*w = 0} := by
  exact LUOct.reduce_card h hx
