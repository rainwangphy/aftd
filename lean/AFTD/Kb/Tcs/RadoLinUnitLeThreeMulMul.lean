import AFTD.Prelude
import AFTD.Kb.Tcs.RadoLinUnit
import AFTD.Kb.Tcs.UnitFractionEquation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LinearEquation
import AFTD.Kb.Tcs.HasOffDiagonalRado

/-!
# rado_lin_unit_le_three_mul_mul

Topic: combinatorics   Node: 1e82e23e2982

Provenance: formalization of a published result. Source: arXiv:2612.02949, Theorem 4.4

For all natural numbers k and l, if 4 ≤ k and k ^ 2 ≤ l, then rado_lin_unit k l ≤ 3 * k * l.
-/

open Finset
namespace MixedForcing
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500
abbrev Paint (n : ℕ) := Icc 1 n → Bool
variable {n k l : ℕ} {χ : Paint n}
def Mark (χ : Paint n) (c : Bool) (x : ℕ) :=
  ∃ a : Icc 1 n, a.val = x ∧ χ a = c
abbrev R (χ : Paint n) := Mark χ false
abbrev B (χ : Paint n) := Mark χ true

lemma colors (χ : Paint n) (x : ℕ) (hx : 0 < x) (le : x ≤ n) : R χ x ∨ B χ x := by
  let a : Icc 1 n := ⟨x,mem_Icc.mpr ⟨hx,le⟩⟩
  cases h : χ a
  · exact Or.inl ⟨a,rfl,h⟩
  · exact Or.inr ⟨a,rfl,h⟩

lemma Mark.pos {x : ℕ} {c : Bool} (h : Mark χ c x) : 0 < x := by
  obtain ⟨a,rfl,_⟩ := h
  exact (mem_Icc.mp a.property).1

lemma clash {x : ℕ} (r : R χ x) (b : B χ x) : False := by
  obtain ⟨a,rfl,ha⟩ := r
  obtain ⟨d,e,hd⟩ := b
  rw [Subtype.ext e,ha] at hd
  contradiction

def invQ (x : ℕ) := (1:ℚ)/x
def Block {M : Type} [AddCommMonoid M] (χ : Paint n) (c : Bool) (f : ℕ → M)
    (d : ℕ) (s : M) : Prop :=
  ∃ x : Fin d → Icc 1 n, (∀ i, χ (x i)=c) ∧ ∑ i, f (x i).val=s

lemma Mark.times {x : ℕ} (h : R χ x) (a : ℕ) : Block χ false id a (a*x) := by
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨fun _ => v,fun _ => hv,by simp⟩

lemma Mark.one {x : ℕ} (h : R χ x) : Block χ false id 1 x := by simpa using h.times 1

lemma Mark.fracs {x : ℕ} (h : B χ x) (a : ℕ) : Block χ true invQ a ((a:ℚ)/x) := by
  obtain ⟨v,rfl,hv⟩ := h
  exact ⟨fun _ => v,fun _ => hv,by simp [invQ,div_eq_mul_inv]⟩

lemma Block.join {M : Type} [AddCommMonoid M] {f : ℕ → M} {a b : ℕ} {s t : M} {c : Bool}
    (u : Block χ c f a s) (v : Block χ c f b t) :
    Block χ c f (a+b) (s+t) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  refine ⟨Fin.append x y, ?_, ?_⟩
  · intro i
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left,hx]
    | right j => rw [Fin.append_right,hy]
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,ex,ey]

def Avoid (χ : Paint n) (k l : ℕ) :=
  (¬∃ x : Fin (k+1) → Icc 1 n, linear_equation k (fun i => x i) ∧ ∀ i, χ (x i)=false) ∧
  (¬∃ x : Fin (l+1) → Icc 1 n, unit_fraction_equation l (fun i => x i) ∧ ∀ i, χ (x i)=true)

lemma Avoid.lin (h : Avoid χ k l) {d s z : ℕ} (hz : R χ z)
    (b : Block χ false id d s) (count : d=k) (total : s=z) : False := by
  subst d
  obtain ⟨x,hx,e⟩ := b
  obtain ⟨a,ea,ha⟩ := hz
  refine h.1 ⟨Fin.snoc (α:=fun _ => ↥(Icc 1 n)) x a,?_,?_⟩
  · simp only [linear_equation,Fin.snoc_castSucc,Fin.snoc_last,ea]
    exact e.trans total
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last,ha]
    | cast j => rw [Fin.snoc_castSucc,hx]

lemma Avoid.unit (h : Avoid χ k l) {d z : ℕ} {s : ℚ} (hz : B χ z)
    (b : Block χ true invQ d s) (count : d=l) (total : s=1/(z:ℚ)) : False := by
  subst d
  obtain ⟨x,hx,e⟩ := b
  obtain ⟨a,ea,ha⟩ := hz
  refine h.2 ⟨Fin.snoc (α:=fun _ => ↥(Icc 1 n)) x a,?_,?_⟩
  · simp only [unit_fraction_equation,Fin.snoc_castSucc,Fin.snoc_last,ea]
    exact e.trans total
  · intro i
    cases i using Fin.lastCases with
    | last => rw [Fin.snoc_last,ha]
    | cast j => rw [Fin.snoc_castSucc,hx]

lemma Avoid.times (h : Avoid χ k l) {a b : ℕ} (ha : R χ a) (hb : R χ b)
    (e : k*a=b) : False := h.lin hb (ha.times k) rfl e
lemma Avoid.mult (h : Avoid χ k l) {a b : ℕ} (ha : B χ a) (hb : B χ b)
    (e : a*l=b) : False := by
  have x := ha.pos
  have y := hb.pos
  apply h.unit ha (hb.fracs l) rfl
  rw [div_eq_div_iff (by exact_mod_cast y.ne') (by exact_mod_cast x.ne')]
  exact_mod_cast (show l*a=1*b by rw [one_mul,mul_comm,e])

lemma Avoid.split (h : Avoid χ k l) {x y z : ℕ} (hz : B χ z)
    (hx : B χ x) (hy : B χ y) (a b : ℕ) (count : a+b=l)
    (total : a*y*z+b*x*z=x*y) : False := by
  apply h.unit hz ((hx.fracs a).join (hy.fracs b)) count
  have xx : (x:ℚ) ≠ 0 := by exact_mod_cast hx.pos.ne'
  have yy : (y:ℚ) ≠ 0 := by exact_mod_cast hy.pos.ne'
  have zz : (z:ℚ) ≠ 0 := by exact_mod_cast hz.pos.ne'
  have e : (a:ℚ)*y*z+(b:ℚ)*x*z=(x:ℚ)*y := by exact_mod_cast total
  field_simp
  linarith only [e]


variable {φ : Paint (3*k*l)}

lemma large (h : Avoid φ k l) (hl : 0 < l) {x : ℕ} (b : B φ x) (le : x ≤ 3*k) :
    R φ (x*l) :=
  (colors φ _ (Nat.mul_pos b.pos hl) (Nat.mul_le_mul_right l le)).resolve_right
    (fun u => h.mult b u rfl)

lemma smallB (h : Avoid φ k l) (hk : 4 ≤ k) (hl : 0 < l) {x : ℕ}
    (r : R φ x) (le : x ≤ 3) : B φ (x*k) := by
  have e := Nat.mul_le_mul_right k le
  have d : 3*k ≤ 3*k*l := Nat.le_mul_of_pos_right _ hl
  exact (colors φ _ (Nat.mul_pos r.pos (by omega)) (e.trans d)).resolve_left
    (fun u => h.times r u (Nat.mul_comm ..))

lemma smallR (h : Avoid φ k l) (hk : 4 ≤ k) (hl : 0 < l) {x : ℕ}
    (b : B φ x) (le : x ≤ 3) : R φ (x*k) := by
  have e := Nat.mul_le_mul_right k le
  have d : 3*k ≤ 3*k*l := Nat.le_mul_of_pos_right _ hl
  refine (colors φ _ (Nat.mul_pos b.pos (by omega)) (e.trans d)).resolve_right fun u => ?_
  exact h.times (large h hl b (by omega)) (large h hl u e) (by ring)

lemma blue_one (hk : 4 ≤ k) (hl : k^2 ≤ l) (h : Avoid φ k l) (b : B φ 1) : False := by
  have kp : 0 < k := by omega
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have kn : k ≤ k^2 := by nlinarith
  have cap : 2*l ≤ 3*k*l := Nat.mul_le_mul_right l (by omega)
  have rl : R φ l := by simpa using large h lp b (by omega)
  have rk : R φ k := by simpa using smallR h hk lp b (by omega)
  have r1 : R φ (k+1) := by
    refine (colors φ _ (by omega) (by omega)).resolve_right fun q => ?_
    have rq := large h lp q (by omega)
    have bl : B φ (2*l) := by
      refine (colors φ _ (by omega) cap).resolve_left fun r => ?_
      exact h.lin rq ((rl.times (k-1)).join r.one) (by omega)
        (by rw [Nat.sub_mul,Nat.add_mul,one_mul];have : l ≤ k*l := Nat.le_mul_of_pos_left _ kp;omega)
    have r2 : R φ 2 := (colors φ _ (by omega) (by omega)).resolve_right
      (fun u => h.mult u bl rfl)
    have r2k := large h lp (smallB h hk lp r2 (by omega)) (by omega)
    apply h.lin r2k ((rl.times (k-1)).join rq.one) (by omega)
    rw [Nat.sub_mul,Nat.add_mul,one_mul,mul_assoc]
    have : l ≤ k*l := Nat.le_mul_of_pos_left _ kp
    omega
  obtain ⟨j,hj,he⟩ : ∃ j : ℕ, (j=0 ∨ j=1) ∧ (l+(k-1)*k+j)%2=0 := by
    by_cases a : (l+(k-1)*k)%2=0
    · exact ⟨0,Or.inl rfl,a⟩
    exact ⟨1,Or.inr rfl,by omega⟩
  have rj : R φ (k+j) := by rcases hj with rfl|rfl <;> assumption
  let d := (k-1)*k+j
  have dk : 0 < d ∧ d < l := by
    unfold d
    rw [Nat.sub_mul,one_mul]
    rw [sq] at kn hl
    have kk : 4*k ≤ k*k := Nat.mul_le_mul_right k hk
    omega
  have step : (k-2)*k+(k+j)=d := by
    unfold d
    simp only [Nat.sub_mul,one_mul]
    have kk : 4*k ≤ k*k := Nat.mul_le_mul_right k hk
    omega
  have block := (rk.times (k-2)).join rj.one
  rw [step] at block
  have bx : B φ (l+d) := (colors φ _ (by omega) (by omega)).resolve_left
    (fun a => h.lin a (block.join rl.one) (by omega) (by omega))
  have byy : B φ (l-d) := (colors φ _ (by omega) (by omega)).resolve_left
    (fun a => h.lin rl (block.join a.one) (by omega) (by omega))
  have ex : l+d=2*((l+d)/2) := by unfold d; omega
  have ey : l-d=2*((l-d)/2) := by unfold d; omega
  apply h.split b bx byy ((l+d)/2) ((l-d)/2) (by omega)
  generalize (l+d)/2 = a at ex ⊢
  generalize (l-d)/2 = z at ey ⊢
  rw [ex,ey]
  ring

lemma red_two (hk : 4 ≤ k) (hl : k^2 ≤ l) (h : Avoid φ k l)
    (r : R φ 1) (t : R φ 2) : False := by
  have kp : 0 < k := by omega
  have ll : 16 ≤ l := by nlinarith
  have lp : 0 < l := by omega
  have cap : 16*k ≤ k*l := by rw [mul_comm];exact Nat.mul_le_mul_left _ ll
  have top : 3*k*l=3*(k*l) := mul_assoc ..
  have bk : B φ k := by simpa using smallB h hk lp r (by omega)
  have b2 := smallB h hk lp t (by omega)
  have rt := large h lp b2 (by omega)
  obtain ⟨p,ep⟩ : ∃ p, p+1=l := ⟨l-1,by omega⟩
  have pp : 0 < p := by omega
  have rp : R φ (2*k*p) := by
    refine (colors φ _ (by positivity)
      ((Nat.mul_le_mul_left (2*k) (show p ≤ l by omega)).trans
        (Nat.mul_le_mul_right l (by omega)))).resolve_right fun b => ?_
    exact h.split bk b2 b 1 p (by omega) (by ring)
  have b3 : B φ 3 := by
    refine (colors φ _ (by omega) (by omega)).resolve_left fun u => ?_
    apply h.lin rt (((t.times (k-3)).join (u.times 2)).join rp.one) (by omega)
    rw [←ep,mul_add,mul_one]
    omega
  have r3 := smallR h hk lp b3 (by omega)
  obtain ⟨q,eq⟩ : ∃ q, q+2=l := ⟨l-2,by omega⟩
  have qp : 0 < q := by omega
  have bq : B φ (2*k*q) := by
    refine (colors φ _ (by positivity)
      ((Nat.mul_le_mul_left (2*k) (show q ≤ l by omega)).trans
        (Nat.mul_le_mul_right l (by omega)))).resolve_left fun b => ?_
    apply h.lin rt ((((r.times (k-4)).join (t.times 2)).join r3.one).join b.one) (by omega)
    rw [←eq,mul_add,mul_one]
    omega
  have b4 : B φ (4*k) := by
    refine (colors φ _ (by omega) (by omega)).resolve_left fun u => ?_
    exact h.lin u (((r.times (k-2)).join t.one).join r3.one) (by omega) (by rw [mul_one];omega)
  exact h.split bk b4 bq 2 q (by omega) (by ring)

lemma red_three (hk : 4 ≤ k) (hl : k^2 ≤ l) (h : Avoid φ k l)
    (r : R φ 1) (t : B φ 2) (u : R φ 3) : False := by
  have kp : 0 < k := by omega
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have bk : B φ k := by simpa using smallB h hk lp r (by omega)
  have r2 := smallR h hk lp t (by omega)
  have rt := large h lp t (by omega)
  have rk := large h lp bk (by omega)
  have r3 := large h lp (smallB h hk lp u (by omega)) (by omega)
  have w : B φ 4 := by
    have cap : 3*k ≤ 3*k*l := Nat.le_mul_of_pos_right _ lp
    refine (colors φ _ (by omega) (by omega)).resolve_left fun rw4 => ?_
    by_cases evenK : k%2=0
    · exact h.lin r2 ((r.times (k/2)).join (u.times (k/2))) (by omega) (by omega)
    exact h.lin r2 (((r.times ((k+1)/2)).join (u.times ((k-3)/2))).join rw4.one)
      (by omega) (by omega)
  have r4 := large h lp w (by omega)
  apply h.lin r3 (((rt.times (k-2)).join r4.one).join rk.one) (by omega)
  obtain ⟨p,ep⟩ : ∃ p, p+2=k := ⟨k-2,by omega⟩
  rw [←ep,Nat.add_sub_cancel]
  ring

lemma blue_pair (hk : 4 ≤ k) (hl : k^2 ≤ l) (h : Avoid φ k l)
    (r : R φ 1) (t : B φ 2) (u : B φ 3) : False := by
  have kp : 0 < k := by omega
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have ll : 16 ≤ l := by nlinarith
  have kl : 4*k ≤ l := by nlinarith
  have cap : 3*l ≤ 3*k*l := Nat.mul_le_mul_right l (by omega)
  have cap2 : 6*k^2 ≤ 3*k*l := by nlinarith
  have bk : B φ k := by simpa using smallB h hk lp r (by omega)
  have r3 := smallR h hk lp u (by omega)
  have rt := large h lp u (by omega)
  have b3 : B φ (3*k^2) := (colors φ _ (by positivity) (by omega)).resolve_left
    (fun v => h.times r3 v (by ring))
  -- At equality the same number already has both colors.
  have lt : k^2 < l := by
    rcases hl.eq_or_lt with e|e
    · rw [e] at b3
      exact (clash rt b3).elim
    exact e
  have prod (d : ℕ) (hd : d ≤ l) : 3*k*d ≤ 3*k*l := Nat.mul_le_mul_left _ hd
  obtain ⟨p,ep⟩ : ∃ p, p+2*k=l := ⟨l-2*k,by omega⟩
  have pp : 0 < p := by omega
  have rp : R φ (3*k*p) :=
    (colors φ _ (by positivity) (prod p (by omega))).resolve_right
      (fun b => h.split bk b3 b (2*k) p (by omega) (by ring))
  obtain ⟨q,eq⟩ : ∃ q, q+k^2=l := ⟨l-k^2,by omega⟩
  have qp : 0 < q := by omega
  have bq : B φ (3*q) := by
    refine (colors φ _ (by omega) (by omega)).resolve_left fun v => ?_
    apply h.lin rp ((rt.times (k-2)).join (v.times 2)) (by omega)
    obtain ⟨j,ej⟩ : ∃ j, j+2=k := ⟨k-2,by omega⟩
    rw [←ej,Nat.add_sub_cancel]
    nlinarith only [eq,ep,ej,congrArg (fun i => k*i) ep,congrArg (fun i => l*i) ej,
      congrArg (fun i => p*i) ej]
  have r6 : R φ (6*k^2) :=
    (colors φ _ (by positivity) cap2).resolve_right
      (fun b => h.split t b bq (k^2) q (by omega) (by ring))
  have b6 : B φ (6*k) := (colors φ _ (by omega) (by omega)).resolve_left
    (fun v => h.times v r6 (by ring))
  obtain ⟨a,ea⟩ : ∃ a, a+4=l := ⟨l-4,by omega⟩
  have ap : 0 < a := by omega
  have ra : R φ (3*k*a) :=
    (colors φ _ (by positivity) (prod a (by omega))).resolve_right
      (fun b => h.split bk b6 b 4 a (by omega) (by ring))
  obtain ⟨b,eb⟩ : ∃ b, b+k=l := ⟨l-k,by omega⟩
  have bb : B φ (3*b) := by
    refine (colors φ _ (by omega) (by omega)).resolve_left fun v => ?_
    apply h.lin ra ((v.times 4).join (rt.times (k-4))) (by omega)
    obtain ⟨j,ej⟩ : ∃ j, j+4=k := ⟨k-4,by omega⟩
    rw [←ej,Nat.add_sub_cancel]
    nlinarith only [eb,ea,ej,congrArg (fun i => k*i) ea,congrArg (fun i => l*i) ej,
      congrArg (fun i => a*i) ej]
  exact h.split t b6 bb k b (by omega) (by ring)
end MixedForcing

open MixedForcing

/-- Upper bound rado_lin_unit k l <= 3 * k * l for k >= 4 and l >= k^2 (arXiv:2612.02949 Theorem 4.4). -/
theorem rado_lin_unit_le_three_mul_mul :
    ∀ k l : ℕ, 4 ≤ k → k ^ 2 ≤ l → rado_lin_unit k l ≤ 3 * k * l := by
  intro k l hk hl
  have kp : 0 < k := by omega
  have lp : 0 < l := lt_of_lt_of_le (by positivity) hl
  have cap : 3*k ≤ 3*k*l := Nat.le_mul_of_pos_right _ lp
  apply Nat.sInf_le
  refine ⟨by positivity, ?_⟩
  intro φ
  by_contra bad
  have h : Avoid φ k l := not_or.mp bad
  rcases colors φ 1 (by omega) (by omega) with r|b
  · rcases colors φ 2 (by omega) (by omega) with a|t
    · exact red_two hk hl h r a
    rcases colors φ 3 (by omega) (by omega) with u|u
    · exact red_three hk hl h r t u
    exact blue_pair hk hl h r t u
  exact blue_one hk hl h b
