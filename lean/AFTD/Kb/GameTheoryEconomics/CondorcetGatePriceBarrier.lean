import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.LogicFoundations.CslibLogicPLInstInhabitedOfBot
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# condorcet_gate_price_barrier

Topic: social_choice   Node: c99489a8103d

Provenance: helper lemma. OP-4157, IN-2587. Limitation of the single-input charge argument in condorcet_four_singleton_graph for the four-seat question at https://hexagonmath.org/pdf/2611.00898v1. This concerns certificates, with no upper bound implied for actual elections.

On any nonempty finite linearly ordered score set with bottom, let g be a stochastic matrix, p(a) the chance its output on input a is strictly higher than a, and D any real price on scores. Some four inputs, possibly repeated, have average p plus average D at most 87/176 plus the expected D of the maximum of the four independent outputs.
-/

open Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000
namespace CondorcetGatePrices

variable {S : Type} [Fintype S] [LinearOrder S] [Nonempty S]
variable (g : S → S → ℝ) (p D : S → ℝ)

noncomputable def run (L : List S) (t : S) : ℝ :=
  L.foldr (fun a R u => ∑ v, g a v * R (max u v)) D t

noncomputable def fee (L : List S) : ℝ := (L.map (fun a => (p a + D a)/4)).sum

def Slot (x z : ℝ) : Prop :=
  ∀ c : ℝ, ∃ a : S, ∃ y : ℝ, (x-y)*c ≤ 0 ∧ p a ≤ y ∧ y ≤ 1 ∧ D a ≤ z ∧
    (∀ t, a < t → z ≤ D t) ∧ (p a = y ∨ ∀ t, z ≤ D t)

lemma slot (hp : ∀ a, p a ≤ 1) (top : ∀ a, (∀ t, t ≤ a) → p a = 0)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) : ∃ z, Slot p D x z := by
  classical
  let R : Finset S := univ.filter fun a => p a ≤ x ∧ ∀ t, a < t → D a ≤ D t
  obtain ⟨u,_,hu⟩ := univ.exists_max_image (fun a : S => a) univ_nonempty
  have hu' (t : S) : t ≤ u := hu t (mem_univ _)
  have ur : u ∈ R := mem_filter.mpr ⟨mem_univ _, (top u hu').le.trans hx,
    fun t h => False.elim ((not_lt_of_ge (hu' t)) h)⟩
  obtain ⟨v,hv,lo⟩ := R.exists_min_image D ⟨u,ur⟩
  obtain ⟨pv,tv⟩ := (mem_filter.mp hv).2
  refine ⟨D v, fun c => ?_⟩
  rcases le_total c 0 with hc|hc
  · exact ⟨v,p v,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr pv) hc,le_rfl,
      hp _,le_rfl,tv,Or.inl rfl⟩
  by_cases h : ∀ t, D v ≤ D t
  · exact ⟨v,x,by simp,pv,hx',le_rfl,tv,Or.inr h⟩
  push Not at h
  obtain ⟨a,ha⟩ := h
  let A := univ.filter fun t => D t < D v
  obtain ⟨w,hw,last⟩ := A.exists_max_image (fun t => t) ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩
  have dw : D w < D v := (mem_filter.mp hw).2
  have tw (t) (ht : w < t) : D v ≤ D t := by
    by_contra! htv
    exact (not_le.mpr ht) (last t (mem_filter.mpr ⟨mem_univ _,htv⟩))
  have xw : x ≤ p w := by
    by_contra! hw'
    exact (not_le.mpr dw) (lo w (mem_filter.mpr ⟨mem_univ _,hw'.le,
      fun t ht => dw.le.trans (tw t ht)⟩))
  exact ⟨w,p w,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xw) hc,le_rfl,
    hp _,dw.le,tw,Or.inl rfl⟩

variable (gn : ∀ a v, 0 ≤ g a v) (gs : ∀ a, ∑ v, g a v = 1)
variable (hp : ∀ a, p a = ∑ v, if a < v then g a v else 0)

include gn gs in
lemma floor_run (L : List S) (t : S) (z : ℝ) (h : ∀ u, t ≤ u → z ≤ D u) :
    z ≤ run g D L t := by
  induction L generalizing t with
  | nil => exact h _ le_rfl
  | cons a L ih =>
    change z ≤ ∑ v, g a v * run g D L (max t v)
    calc
      z = ∑ v, g a v * z := by rw [←sum_mul,gs,one_mul]
      _ ≤ _ := sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (ih _ fun u hu => h u ((le_max_left _ _).trans hu)) (gn _ _)

def Paid (k : ℕ) (r b : ℝ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∃ L : List S, L.length = k ∧
    ∀ t, s*r - b ≤ s*run g D L t - fee p D L

include gn gs hp in
lemma step {k : ℕ} {r b x z : ℝ} (H : Paid g p D k r b) (h : Slot p D x z) :
    Paid g p D (k+1) (x*z + (1-x)*r) ((x+z)/4 + b) := by
  intro s hs
  obtain ⟨a,y,hc,py,y1,da,ha,hy⟩ := h (s*(z-r)-1/4)
  have y0 : 0 ≤ y := by
    apply le_trans _ py
    rw [hp]
    exact sum_nonneg fun i _ => by split <;> simp [gn]
  obtain ⟨L,len,H'⟩ := H (s*(1-y)) (mul_nonneg hs (sub_nonneg.mpr y1))
  obtain ⟨u,_,hu⟩ := univ.exists_min_image (run g D L) univ_nonempty
  let m := run g D L u
  refine ⟨a::L, by simp [len],fun t => ?_⟩
  have low (i : S) : m ≤ run g D L (max t i) := hu _ (mem_univ _)
  have higher : y*z+(1-y)*m ≤ run g D (a::L) t := by
    change _ ≤ ∑ i, g a i * run g D L (max t i)
    rcases hy with hpy|hz
    · rw [←hpy,hp]
      calc
        _ = ∑ i, ((if a < i then g a i else 0)*z + (g a i-(if a < i then g a i else 0))*m) := by
          rw [sum_add_distrib,←sum_mul,←sum_mul,sum_sub_distrib,gs]
        _ ≤ _ := sum_le_sum fun i _ => by
          split
          · rename_i hai
            simp only [sub_self,zero_mul,add_zero]
            exact mul_le_mul_of_nonneg_left (floor_run g D gn gs L _ z
              (fun j hj => ha j (lt_of_lt_of_le hai ((le_max_right t i).trans hj)))) (gn _ _)
          · simpa using mul_le_mul_of_nonneg_left (low i) (gn a i)
    · have h0 : z ≤ m := floor_run g D gn gs L u z (fun j _ => hz j)
      calc
        _ ≤ m := by nlinarith [mul_nonneg y0 (sub_nonneg.mpr h0)]
        _ = ∑ i, g a i * m := by rw [←sum_mul,gs,one_mul]
        _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (low i) (gn _ _)
  change _ ≤ s * run g D (a::L) t - ((p a+D a)/4+fee p D L)
  have hL : s*(1-y)*r-b ≤ s*(1-y)*m-fee p D L := H' u
  linarith only [mul_le_mul_of_nonneg_left higher hs,hc,py,da,hL]

include gn gs hp in
lemma four (u : S) (x1 x2 x3 x4 z1 z2 z3 z4 : ℝ)
    (h1 : Slot p D x1 z1) (h2 : Slot p D x2 z2)
    (h3 : Slot p D x3 z3) (h4 : Slot p D x4 z4)
    (low : ∀ t, D u ≤ D t) (start : S) :
    ∃ a b c d : S,
    (p a + D a + (p b + D b) + (p c + D c) + (p d + D d))/4 -
      run g D [a,b,c,d] start ≤
    (x1+z1+(x2+z2)+(x3+z3)+(x4+z4))/4 -
      (x1*z1+(1-x1)*(x2*z2+(1-x2)*(x3*z3+(1-x3)*(x4*z4+(1-x4)*D u)))) := by
  have base : Paid g p D 0 (D u) 0 := by
    intro s hs
    exact ⟨[],rfl,fun t => by simpa [run,fee] using mul_le_mul_of_nonneg_left (low t) hs⟩
  have st := step g p D gn gs hp (k:=0) base h4
  have H := step g p D gn gs hp (step g p D gn gs hp (step g p D gn gs hp st h3) h2) h1
  obtain ⟨L,len,ok⟩ := H 1 (by norm_num)
  rcases L with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,t⟩⟩⟩⟩⟩ <;> try simp at len
  refine ⟨a,b,c,d,?_⟩
  have hh := ok start
  simp only [fee,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at hh
  linarith only [hh]

end CondorcetGatePrices

open CondorcetGatePrices

theorem condorcet_gate_price_barrier {S : Type} [Fintype S] [LinearOrder S] [OrderBot S]
    (g : S → S → ℝ) (p D : S → ℝ)
    (gn : ∀ a v, 0 ≤ g a v) (gs : ∀ a, ∑ v, g a v = 1)
    (hp : ∀ a, p a = ∑ v, if a < v then g a v else 0) :
    ∃ a b c d : S, (p a + D a + (p b + D b) + (p c + D c) + (p d + D d))/4 ≤
      87/176 + ∑ i, g a i * ∑ j, g b j * ∑ k, g c k * ∑ l, g d l * D (max (max (max i j) k) l) := by
  have pu (a : S) : p a ≤ 1 := by
    rw [hp,←gs a]
    apply sum_le_sum
    intro v _
    split <;> simp [gn]
  have pt (a : S) (ha : ∀ t, t ≤ a) : p a = 0 := by
    rw [hp]
    exact sum_eq_zero (fun v _ => if_neg (not_lt.mpr (ha v)))
  obtain ⟨u,_,hu⟩ := univ.exists_min_image D univ_nonempty
  have low (t) : D u ≤ D t := hu t (mem_univ _)
  obtain ⟨A,hA⟩ := slot p D pu pt (1/4) (by norm_num) (by norm_num)
  obtain ⟨B,hB⟩ := slot p D pu pt (1/3) (by norm_num) (by norm_num)
  obtain ⟨C,hC⟩ := slot p D pu pt (5/12) (by norm_num) (by norm_num)
  obtain ⟨E,hE⟩ := slot p D pu pt (8/11) (by norm_num) (by norm_num)
  have hU : Slot p D 1 (D u) := fun c => ⟨u,1,by simp,pu u,le_rfl,le_rfl,
    fun t _ => low t,Or.inr low⟩
  by_contra! h
  have bad (a b c d) : 87/176 <
      (p a + D a + (p b + D b) + (p c + D c) + (p d + D d))/4 -
      run g D [a,b,c,d] ⊥ := by
    rw [lt_sub_iff_add_lt]
    simpa only [run,List.foldr_cons,List.foldr_nil,max_bot_left] using h a b c d
  obtain ⟨a,b,c,d,H⟩ := four g p D gn gs hp u _ _ _ _ _ _ _ _ hA hB hB hE low ⊥
  obtain ⟨e,f,i,j,J⟩ := four g p D gn gs hp u _ _ _ _ _ _ _ _ hA hB hC hE low ⊥
  obtain ⟨k,l,m,n,K⟩ := four g p D gn gs hp u _ _ _ _ _ _ _ _ hB hC hE hU low ⊥
  linarith only [lt_of_lt_of_le (bad a b c d) H,lt_of_lt_of_le (bad e f i j) J,
    lt_of_lt_of_le (bad k l m n) K]
