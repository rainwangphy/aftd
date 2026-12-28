import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1FourTwoErasureFlags
import AFTD.Kb.GameTheoryEconomics.Ef1FourCycleWeights
import AFTD.Kb.GameTheoryEconomics.Ef1FourBoxParity
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ef1_four_four_erasure_flags

Topic: fair_division   Node: 68b3bb02d997

Provenance: helper lemma. Open Question 1, Section 8 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf for OP-4560. See also the discussion of four to seven agents in Section 6 of https://hexagonmath.org/2612.03439v2. Campaign on spare bundles for three known observers.

Color partial words of length n+7 in four letters twice, equivariantly for translations by the Klein group on every nonempty partial word. There are six distinct positions a,b,c,d,e,f and a full word with nonzero trace coefficient from ef1_four_cycle_weights on these positions with the following property. Fix all letters outside a,b,c,d. For each way of filling those four positions count modulo two the orders of erasing them, followed by e,f, for which the first coloring shows four distinct colors through erasures zero to three and the second coloring shows four distinct colors through erasures three to six. As a function on the four positions this parity is neither identically zero nor the indicator that the four physical labels are distinct. The physical label of an item is its letter translated by the position modulo four.
-/

namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2400000
set_option maxRecDepth 9000

variable {n : ℕ}

private def turnFour (f : Item n → Item n → Item n → Item n → Bit)
    (a b c d : Item n) : Bit := f d a b c

private lemma turnFour_sum (f : Item n → Item n → Item n → Item n → Bit) :
    (∑ a, ∑ b, ∑ c, ∑ d, turnFour f a b c d) =
      ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  symm
  unfold turnFour
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm]

private lemma distinctFour (a b c d : Item n)
    (hc : ({d,c,b,a} : Finset (Item n)).card = 4) :
    d ≠ c ∧ d ≠ b ∧ d ≠ a ∧ c ≠ b ∧ c ≠ a ∧ b ≠ a := by
  have hd : d ∉ ({c,b,a} : Finset (Item n)) := by
    intro he
    rw [insert_eq_of_mem he] at hc
    have l : ({c,b,a} : Finset (Item n)).card ≤ 3 := card_le_three
    omega
  rw [card_insert_of_notMem hd] at hc
  have he : c ∉ ({b,a} : Finset (Item n)) := by
    intro h
    rw [insert_eq_of_mem h] at hc
    have l : ({b,a} : Finset (Item n)).card ≤ 2 := card_le_two
    omega
  rw [card_insert_of_notMem he] at hc
  have hb : b ≠ a := by
    intro eq
    simp [eq] at hc
  simp only [mem_insert,mem_singleton,not_or] at hd he
  exact ⟨hd.1,hd.2.1,hd.2.2,he.1,he.2,hb⟩

/-- Rotate the least item to the front, then group the other three erasures. -/
lemma groupLastFour {n : ℕ} (h : Item n → Item n → Item n → Item n → Bit)
    (hz : ∀ a b c d, ({d,c,b,a} : Finset (Item n)).card ≠ 4 → h a b c d = 0)
    (hn : ∑ a, ∑ b, ∑ c, ∑ d, h a b c d ≠ 0) :
    ∃ a b c d, orders (fun i j k => h i j k d) a b c +
      orders (fun i j k => h i j k c) a b d +
      orders (fun i j k => h i j k b) a c d +
      orders (fun i j k => h i j k a) b c d ≠ 0 := by
  let f0 := fun a b c d : Item n => if a < b ∧ a < c ∧ a < d then h a b c d else 0
  let f1 := fun a b c d : Item n => if b < c ∧ b < d ∧ b < a then h a b c d else 0
  let f2 := fun a b c d : Item n => if c < d ∧ c < a ∧ c < b then h a b c d else 0
  let f3 := fun a b c d : Item n => if d < a ∧ d < b ∧ d < c then h a b c d else 0
  let g := fun a b c d => f0 a b c d + turnFour f1 a b c d +
    turnFour (turnFour f2) a b c d + turnFour (turnFour (turnFour f3)) a b c d
  have distinct (a b c d) (hg : h a b c d ≠ 0) :=
    distinctFour a b c d (by by_contra e; exact hg (hz a b c d e))
  have decomp (a b c d) :
      f0 a b c d + f1 a b c d + f2 a b c d + f3 a b c d = h a b c d := by
    by_cases z : h a b c d = 0
    · simp [f0,f1,f2,f3,z]
    have dd := distinct a b c d z
    unfold Item at *
    have least : (a < b ∧ a < c ∧ a < d) ∨ (b < c ∧ b < d ∧ b < a) ∨
        (c < d ∧ c < a ∧ c < b) ∨ (d < a ∧ d < b ∧ d < c) := by omega
    rcases least with ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ | ⟨x,y,w⟩ <;>
      simp [f0,f1,f2,f3,x,y,w,not_lt.mpr x.le,not_lt.mpr y.le,not_lt.mpr w.le]
  have total : (∑ a, ∑ b, ∑ c, ∑ d, g a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, h a b c d := by
    simp only [g,sum_add_distrib,turnFour_sum]
    simp only [← sum_add_distrib,decomp]
  rw [← total] at hn
  obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hn
  have rep (b c d : Item n) (bad : b = c ∨ b = d ∨ c = d) : g a b c d = 0 := by
    have h0 : h a b c d = 0 := by
      by_contra q
      have := distinct a b c d q
      unfold Item at *
      omega
    have h1 : h d a b c = 0 := by
      by_contra q
      have := distinct d a b c q
      unfold Item at *
      omega
    have h2 : h c d a b = 0 := by
      by_contra q
      have := distinct c d a b q
      unfold Item at *
      omega
    have h3 : h b c d a = 0 := by
      by_contra q
      have := distinct b c d a q
      unfold Item at *
      omega
    simp [g,turnFour,f0,f1,f2,f3,h0,h1,h2,h3]
  obtain ⟨b,c,d,nonzero⟩ := groupOrders (g a)
    (fun x y => rep x x y (.inl rfl))
    (fun x y => rep x y x (.inr (.inl rfl)))
    (fun x y => rep y x x (.inr (.inr rfl))) ha
  refine ⟨a,b,c,d,?_⟩
  intro van
  apply nonzero
  by_cases ab : a < b
  · by_cases ac : a < c
    · by_cases ad : a < d
      · rw [← van]
        simp only [orders,g,turnFour,f0,f1,f2,f3,ab,ac,ad,and_self,if_true]
        abel
      simp [orders,g,turnFour,f0,f1,f2,f3,ad]
    simp [orders,g,turnFour,f0,f1,f2,f3,ac]
  simp [orders,g,turnFour,f0,f1,f2,f3,ab]

end EfTests
namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000

variable {n : ℕ}

/-- Sum the products of the lower and upper rainbow tests over all
orders of the first four erasures, keeping the last two erasures fixed. -/
def fourScore (L U : B n → Col) (a b c d e f : Item n) (F : Pos n) : Bit :=
  lower L F a b c * upper U F a b c d e f +
  lower L F a b d * upper U F a b d c e f +
  lower L F a c d * upper U F a c d b e f +
  lower L F b c d * upper U F b c d a e f

lemma score_pin (L U : B n → Col) (a b c d e f : Item n) :
    pin 0 (group L U a b c d e f) + pin 0 (group L U a b d c e f) +
    pin 0 (group L U a c d b e f) + pin 0 (group L U b c d a e f) =
    pin 0 (fun F => fourScore L U a b c d e f F * weight F {f,e,d,c,b,a}) := by
  have h1 : ({c,d,b,a} : Finset (Item n)) = {d,c,b,a} := by ext; simp; tauto
  have h2 : ({b,d,c,a} : Finset (Item n)) = {d,c,b,a} := by ext; simp; tauto
  have h3 : ({a,d,c,b} : Finset (Item n)) = {d,c,b,a} := by ext; simp; tauto
  simp only [pin,group,fourScore,h1,h2,h3,add_mul,splitIte,sum_add_distrib]

lemma lineHit (a b c i j : Item n) (T : Finset (Item n)) (h : i ∈ T)
    (ji : j ≠ i) (ai : a ≠ i) (bi : b ≠ i) (ci : c ≠ i)
    (q : Pos n → Bit) (hq : ∀ F x, q (Function.update F i x) = q F) :
    pin j (fun F => (q F * hit (physical F a) (physical F b) (physical F c)) *
      weight F T) = 0 := by
  unfold pin
  apply lineCancel i
  intro F
  simp only [hq,physical,Function.update_of_ne ji,Function.update_of_ne ai,
    Function.update_of_ne bi,Function.update_of_ne ci,sum_ite_irrel,
    ← mul_sum,weight_line F T i h,mul_zero,ite_self,sum_const_zero]

lemma fourZero (a b c d e f j : Item n) (hj : j ∉ ({f,e,d,c,b,a} : Finset (Item n)))
    (card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6)
    (q : B n → Bit) :
    pin j (fun F => q (mark F {d,c,b,a}) *
      full (physical F a) (physical F b) (physical F c) (physical F d) *
      weight F {f,e,d,c,b,a}) = 0 := by
  obtain ⟨cb,ca,ba⟩ := lowerDistinct card
  have h : d ∉ ({c,b,a} : Finset (Item n)) := by
    intro bad
    apply Nat.ne_of_lt (Nat.lt_succ_of_le (card_le_five (a := f) (b := e) (c := c) (d := b) (e := a)))
    rwa [insert_eq_of_mem bad] at card
  simp only [mem_insert,mem_singleton,not_or] at hj h
  obtain ⟨_,_,jd,jc,jb,ja⟩ := hj
  obtain ⟨dc,db,da⟩ := h
  have u := lineHit b c d a j {f,e,d,c,b,a} (by simp) ja ba ca da
    (fun F => q (mark F {d,c,b,a})) (fun F x => by rw [mark_update F a _ (by simp)])
  have v := lineHit a c d b j {f,e,d,c,b,a} (by simp) jb ba.symm cb db
    (fun F => q (mark F {d,c,b,a})) (fun F x => by rw [mark_update F b _ (by simp)])
  have w := lineHit a b d c j {f,e,d,c,b,a} (by simp) jc ca.symm cb.symm dc
    (fun F => q (mark F {d,c,b,a})) (fun F x => by rw [mark_update F c _ (by simp)])
  have z := lineHit a b c d j {f,e,d,c,b,a} (by simp) jd (Ne.symm da) (Ne.symm db) (Ne.symm dc)
    (fun F => q (mark F {d,c,b,a})) (fun F x => by rw [mark_update F d _ (by simp)])
  simp only [pin,full_faces,mul_add,add_mul,splitIte,sum_add_distrib] at u v w z ⊢
  rw [u,v,w,z,add_zero,add_zero,add_zero]
end EfTests
namespace EfTests
open EfCycle EfBox Finset
set_option maxHeartbeats 2500000
set_option maxRecDepth 9000
variable {n : ℕ}

lemma fourGrouped {L U : B n → Col} (l : Paints L) (u : Paints U) :
    ∃ a b c d e f, pin 0 (fun F => fourScore L U a b c d e f F *
      weight F {f,e,d,c,b,a}) ≠ 0 := by
  let h := fun a b c d => ∑ e, ∑ f, mass (both L U) a b c d e f
  have z (a b c d : Item n) (hv : ({d,c,b,a} : Finset (Item n)).card ≠ 4) :
      h a b c d = 0 := by
    have small : ({d,c,b,a} : Finset (Item n)).card ≤ 4 := card_le_four
    have sz (e f : Item n) : ({f,e,d,c,b,a} : Finset (Item n)).card ≠ 6 := by
      have h1 := card_insert_le e ({d,c,b,a} : Finset (Item n))
      have h2 := card_insert_le f ({e,d,c,b,a} : Finset (Item n))
      omega
    simp only [h,mass,pin,slot,weight,if_neg (sz _ _),mul_zero,ite_self,sum_const_zero]
  have hn : ∑ a, ∑ b, ∑ c, ∑ d, h a b c d ≠ 0 := by
    change total (both L U) ≠ 0
    rw [evaluate l u]
    exact one_ne_zero
  obtain ⟨a,b,c,d,k⟩ := groupLastFour h z hn
  have good : ∑ e, ∑ f, pin 0 (fun F => fourScore L U a b c d e f F *
      weight F {f,e,d,c,b,a}) ≠ 0 := by
    simpa only [← score_pin,← grouped,orders,sum_add_distrib,h] using k
  obtain ⟨e,_,ke⟩ := exists_ne_zero_of_sum_ne_zero good
  obtain ⟨f,_,kf⟩ := exists_ne_zero_of_sum_ne_zero ke
  exact ⟨a,b,c,d,e,f,kf⟩

end EfTests

open EfTests EfBox EfCycle Finset

theorem ef1_four_four_erasure_flags (n : ℕ) (L U : B n → Col)
    (l : Paints L) (u : Paints U) :
    ∃ (a b c d e f : Item n) (F : Pos n),
      ({f,e,d,c,b,a} : Finset (Item n)).card = 6 ∧
      coeff F {f,e,d,c,b,a} ≠ 0 ∧
      ¬ ∃ q : Bit, ∀ G : Pos n, mark G {d,c,b,a} = mark F {d,c,b,a} →
        fourScore L U a b c d e f G =
          q * full (physical G a) (physical G b) (physical G c) (physical G d) := by
  classical
  obtain ⟨a,b,c,d,e,f,h⟩ := fourGrouped l u
  have card : ({f,e,d,c,b,a} : Finset (Item n)).card = 6 := by
    by_contra no
    apply h
    simp only [pin,EfTests.weight,if_neg no,mul_zero,ite_self,sum_const_zero]
  obtain ⟨j,hj⟩ := fresh ({f,e,d,c,b,a} : Finset (Item n)) card.le
  have st (g : Col) (F : Pos n) :
      fourScore L U a b c d e f (move g ∘ F) * EfTests.weight (move g ∘ F) {f,e,d,c,b,a} =
      fourScore L U a b c d e f F * EfTests.weight F {f,e,d,c,b,a} := by
    simp only [fourScore,lower,orders,step_shift l,upper_shift u,EfTests.weight_shift]
  rw [repin 0 j _ st] at h
  by_contra no
  let ok := fun (p : B n) (q : Bit) =>
    ∀ G : Pos n, mark G {d,c,b,a} = p → fourScore L U a b c d e f G =
      q * full (physical G a) (physical G b) (physical G c) (physical G d)
  let q : B n → Bit := fun p => if t : ∃ z, ok p z then Classical.choose t else 0
  apply h
  refine Eq.trans ?_ (fourZero a b c d e f j hj card q)
  unfold pin
  apply sum_congr rfl
  intro F _
  by_cases hf : coeff F {f,e,d,c,b,a} = 0
  · simp [EfTests.weight,hf]
  have ex : ∃ z, ok (mark F {d,c,b,a}) z := by
    by_contra bad
    exact no ⟨a,b,c,d,e,f,F,card,hf,bad⟩
  have val : ok (mark F {d,c,b,a}) (q (mark F {d,c,b,a})) := by
    simp only [q,dif_pos ex]
    exact Classical.choose_spec ex
  simp only [val F rfl]
