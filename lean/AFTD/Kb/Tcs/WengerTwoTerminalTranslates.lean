import AFTD.Prelude
import AFTD.Kb.Tcs.CslibOmegaSequenceStepMk

/-!
# wenger_two_terminal_translates

Topic: graphs   Node: 9ed6123df6a5

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Construction using translated moment curves and the matching in (7).

For odd p at least three and any deficit d less than p(p−1), there are two injective paths across strips of p−1 fresh alternating rows, both entering and leaving at slot 2, with total length 4p(p−1)−2d. A row has 2p cyclic slots. The links from slots 1 and 3 lead to slots 2 and 2p−2 of the next row.
-/

namespace WGStrip
def Step (p : ℕ) (x y : ℕ × ℕ) : Prop :=
  (x.1 = y.1 ∧ (x.2 + 1 = y.2 ∨ y.2 + 1 = x.2 ∨
    (x.2 + 1 = 2*p ∧ y.2 = 0) ∨ (y.2 + 1 = 2*p ∧ x.2 = 0))) ∨
  (x.1+1 = y.1 ∧ ((x.2 = 1 ∧ y.2 = 2) ∨ (x.2 = 3 ∧ y.2 = 2*p-2)))

def Run (p r a b l : ℕ) : Prop :=
  ∃ f : ℕ → ℕ × ℕ, f 0 = (0,a) ∧ f l = (r,b) ∧
    (∀ i < l, (f i).1 < r ∧ (f i).2 < 2*p ∧ Step p (f i) (f (i+1))) ∧
    Set.InjOn f (Set.Iio l)

theorem empty (p a : ℕ) : Run p 0 a a 0 :=
  ⟨fun _ => (0,a),rfl,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,
   fun _ hi => (Nat.not_lt_zero _ hi).elim⟩

def up (r : ℕ) (x : ℕ × ℕ) := (r+x.1,x.2)

theorem join {p r s a b c l k : ℕ} (u : Run p r a b l) (v : Run p s b c k) :
    Run p (r+s) a c (l+k) := by
  obtain ⟨f,fo,fe,hf,hi⟩ := u
  obtain ⟨g,go,ge,hg,hj⟩ := v
  let w (i : ℕ) := if i < l then f i else up r (g (i-l))
  have left (i : ℕ) (h : i ≤ l) : w i = f i := by
    rcases h.eq_or_lt with rfl | h
    · simp [w,go,fe,up]
    · simp [w,h]
  have right (i : ℕ) (h : l ≤ i) : w i = up r (g (i-l)) := by
    simp [w,not_lt.mpr h]
  refine ⟨w,(left 0 (by omega)).trans fo, ?_, ?_, ?_⟩
  · simp [right _ (show l ≤ l+k by omega),ge,up]
  · intro i h
    by_cases hl : i < l
    · rw [left i hl.le,left (i+1) hl]
      exact ⟨lt_of_lt_of_le (hf _ hl).1 (by omega),(hf _ hl).2⟩
    · rw [right _ (by omega),right _ (by omega),show i+1-l = i-l+1 by omega]
      obtain ⟨h1,h2,h3⟩ := hg (i-l) (by omega)
      refine ⟨by simp only [up]; omega,h2,?_⟩
      simpa [Step,up,add_assoc] using h3
  · intro i h j h' he
    change i < l+k at h
    change j < l+k at h'
    by_cases il : i < l <;> by_cases jl : j < l
    · rw [left _ il.le,left _ jl.le] at he
      exact hi il jl he
    · rw [left _ il.le,right _ (by omega)] at he
      have := (hf i il).1
      have := congrArg Prod.fst he
      simp only [up] at this
      omega
    · rw [right _ (by omega),left _ jl.le] at he
      have := (hf j jl).1
      have := congrArg Prod.fst he
      simp only [up] at this
      omega
    · rw [right _ (by omega),right _ (by omega)] at he
      have e : g (i-l) = g (j-l) := by
        simpa [up,Prod.ext_iff] using he
      have := hj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) e
      omega

theorem single {p a b l : ℕ} (hl : 0 < l)
    (f : ℕ → ℕ) (h0 : f 0 = a)
    (hb : ∀ i < l, f i < 2*p)
    (hi : ∀ i < l, ∀ j < l, f i = f j → i = j)
    (ha : ∀ i, i+1 < l → Step p (0,f i) (0,f (i+1)))
    (he : Step p (0,f (l-1)) (1,b)) : Run p 1 a b l := by
  refine ⟨fun i => if i < l then (0,f i) else (1,b),by simp [hl,h0],by simp,?_,?_⟩
  · intro i h
    simp only [if_pos h]
    refine ⟨by decide,hb _ h,?_⟩
    split
    · exact ha _ (by omega)
    · rw [show i = l-1 by omega]
      exact he
  · intro i h j h' e
    change i < l at h
    change j < l at h'
    simp only [if_pos h,if_pos h',Prod.mk.injEq,true_and] at e
    exact hi i h j h' e

theorem first {p : ℕ} (hp : 3 ≤ p) (u v : Bool) :
    Run p 1 2 (if v then 2*p-2 else 2) (if u then 2 else 2*p) := by
  cases u <;> cases v
  · apply single (by simp; omega) (fun i => if i+2 < 2*p then i+2 else i+2-2*p)
    all_goals try simp only [Step,Bool.false_eq_true,if_false]
    all_goals intros; (try split_ifs at *) <;> (try simp_all only [true_or, false_or, or_false, true_and, and_true, false_and, and_false]) <;> omega
  · apply single (by simp; omega) (fun i => if i ≤ 2 then 2-i else 2*p+2-i)
    all_goals try simp only [Step,if_true,Bool.false_eq_true,if_false]
    all_goals intros; (try split_ifs at *) <;> (try simp_all only [false_or, or_false, true_and, and_true, false_and]) <;> omega
  · apply single (by simp) (fun i => 2-i)
    all_goals simp [Step] <;> intros <;> omega
  · apply single (by simp) (fun i => 2+i)
    all_goals simp [Step] <;> intros <;> omega

theorem second {p : ℕ} (hp : 3 ≤ p) (v : Bool) :
    Run p 1 (if v then 2*p-2 else 2) 2 (if v then 2*p-2 else 2*p) := by
  cases v
  · exact first hp false false
  · apply single (by simp; omega) (fun i => 2*p-2-i)
    all_goals simp [Step] <;> intros <;> omega

theorem pairs {p : ℕ} (hp : 3 ≤ p) (m q r : ℕ) (hq : q ≤ m) (hr : r ≤ m) :
    Run p (2*m) 2 2 (2*(2*m*p - (q*(p-1)+r))) := by
  induction m generalizing q r with
  | zero =>
    rw [show q = 0 by omega,show r = 0 by omega]
    simpa using empty p 2
  | succ m ih =>
    have h := ih (q-1) (r-1) (by omega) (by omega)
    have e := join h (join (first hp (decide (0 < q)) (decide (0 < r))) (second hp (decide (0 < r))))
    rw [show 2*m+(1+1)=2*(m+1) by omega] at e
    convert e using 1
    have hm : m ≤ m*p := Nat.le_mul_of_pos_right _ (by omega)
    have hrm : r-1 ≤ m := by omega
    have t : (q-1)*(p-1) ≤ m*p := Nat.mul_le_mul (by omega) (by omega)
    cases q <;> cases r <;>
      simp only [Nat.zero_sub, Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ,
        Nat.add_mul, Nat.zero_mul,
        Nat.succ_pos, decide_true, decide_false, Nat.lt_irrefl, if_true, if_false,
        Bool.false_eq_true] at * <;> omega

end WGStrip

theorem wenger_two_terminal_translates {p : ℕ} (hp : 3 ≤ p) (hp' : Odd p) (d : ℕ) (hd : d < p*(p-1)) :
    ∃ l k, WGStrip.Run p (p-1) 2 2 l ∧ WGStrip.Run p (p-1) 2 2 k ∧
      l+k+2*d = 2*(2*p*(p-1)) := by
  let m := (p-1)/2
  have e : 2*m=p-1 := by obtain ⟨j,hj⟩ := hp'; unfold m; omega
  let q := d/(p-1)
  let r := d%(p-1)
  have hq : q ≤ 2*m := by
    have : q < p := (Nat.div_lt_iff_lt_mul (by omega)).2 hd
    omega
  have hr : r ≤ 2*m := by
    have : r < p-1 := Nat.mod_lt _ (by omega)
    omega
  have eq : q*(p-1)+r = d := Nat.div_add_mod' d (p-1)
  have pair (a b : ℕ) (ha : a ≤ m) (hb : b ≤ m) :
      ∃ l, WGStrip.Run p (p-1) 2 2 l ∧ l+2*(a*(p-1)+b)=2*((p-1)*p) := by
    have u := WGStrip.pairs hp m a b ha hb
    rw [e] at u
    refine ⟨_,u,?_⟩
    have h : a*(p-1)+b ≤ (p-1)*p := by
      calc
        _ ≤ (p-1)*(p-1)+(p-1) := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (by omega)
        _ = _ := by rw [← Nat.mul_succ, show (p-1).succ=p by omega]
    omega
  obtain ⟨l,hl,el⟩ := pair (min q m) (min r m) (by omega) (by omega)
  obtain ⟨k,hk,ek⟩ := pair (q-m) (r-m) (by omega) (by omega)
  refine ⟨l,k,hl,hk,?_⟩
  have t : (min q m)*(p-1)+(q-m)*(p-1) = q*(p-1) := by
    rw [← Nat.add_mul,show min q m+(q-m)=q by omega]
  rw [Nat.mul_assoc, Nat.mul_comm p (p-1)]
  omega
