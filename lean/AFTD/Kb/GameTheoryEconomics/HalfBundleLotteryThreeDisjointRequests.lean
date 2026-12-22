import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryTwoExact
import AFTD.Kb.Tcs.C

/-!
# half_bundle_lottery_three_disjoint_requests

Topic: fair_division   Node: 31004fa0bee9

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A, and arXiv:2502.05141, Lemma 2. Here conditional on each prescribed request. The cell covers for three agents are from experiments 73034–73036 and the price inequalities from 73037.

For three agents with nonnegative entitlements summing to one, monotone nonnegative subadditive valuations and prescribed request lotteries, assume each nonempty request has probability at most its agent’s entitlement. Distinct positive-probability requests of the same agent must be disjoint. Then a lottery preserves all request probabilities and gives every request half its value with conditional probability at least 6/7. Different agents’ requests may intersect arbitrarily.
-/

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}
def menu (f : Price m) (x : ℝ) (k : ℕ) :=
  ∃ S : Fin k → Bundle m, (∀ i j, i ≠ j → Disjoint (S i) (S j)) ∧
    ∀ i, under f x (S i)

def cap (f g h : Price m) (W : ℝ) :=
  ∀ A B C, Disjoint A B → Disjoint A C → Disjoint B C → f A + g B + h C ≤ W

def cells {a b c : ℕ} (i : Fin a) (j : Fin b) (l : Fin c) :=
  (i.val * b + j.val) * c + l.val

def picks (f : Price m) (x : ℝ) {a : ℕ} (s : Fin m → Fin a) :=
  ∀ i A B, (∀ e, s e = i → e ∈ A ∪ B) → x ≤ f A ∨ x ≤ f B

lemma colors {f : Price m} {x : ℝ} {a : ℕ} [NeZero a] (h : menu f x a) :
    ∃ s : Fin m → Fin a, picks f x s := by
  classical
  obtain ⟨S,hS,hx⟩ := h
  have hsel (e : Fin m) : ∃ i : Fin a, ∀ j, e ∈ S j → i = j := by
    by_cases h : ∃ j, e ∈ S j
    · obtain ⟨j,hj⟩ := h
      exact ⟨j,fun l hl => Classical.byContradiction fun hn => disjoint_left.mp (hS j l hn) hj hl⟩
    exact ⟨0,fun j hj => (h ⟨j,hj⟩).elim⟩
  choose s hs using hsel
  exact ⟨s,fun i A B h => hx i A B (fun e he => h e (hs e i he))⟩

def slice (z : Fin m → ℕ) (u : ℕ) : Bundle m :=
  univ.filter fun e => Nat.testBit u (z e)

def cov {a b c : ℕ} (T : Fin a → Fin b → Fin c → Prop) (u v : ℕ) :=
  ∀ i j l, T i j l → (Nat.testBit u (cells i j l) || Nat.testBit v (cells i j l)) = true

instance {a b c : ℕ} {T : Fin a → Fin b → Fin c → Prop} [∀ i j l, Decidable (T i j l)]
    {u v : ℕ} : Decidable (cov T u v) := by unfold cov; infer_instance

def apart (u v w : ℕ) := u &&& v = 0 ∧ u &&& w = 0 ∧ v &&& w = 0

instance {u v w : ℕ} : Decidable (apart u v w) := by unfold apart; infer_instance

def rules (a b c : ℕ) :=
  ∀ P Q R : ℕ → Prop,
  (∀ (i : Fin a) (u v : ℕ), cov (fun x (_ : Fin b) (_ : Fin c) => x = i) u v → P u ∨ P v) →
  (∀ (j : Fin b) (u v : ℕ), cov (fun (_ : Fin a) y (_ : Fin c) => y = j) u v → Q u ∨ Q v) →
  (∀ (l : Fin c) (u v : ℕ), cov (fun (_ : Fin a) (_ : Fin b) z => z = l) u v → R u ∨ R v) →
  (∀ u v w, apart u v w → P u → Q v → R w → False) → False

lemma sliced {z : Fin m → ℕ} {u v : ℕ} (h : u &&& v = 0) :
    Disjoint (slice z u) (slice z v) := by
  apply disjoint_left.mpr
  intro e he hf
  have ht := congrArg (fun x => Nat.testBit x (z e)) h
  simp [Nat.testBit_and, (mem_filter.mp he).2, (mem_filter.mp hf).2] at ht

lemma certify {a b c : ℕ} [NeZero a] [NeZero b] [NeZero c]
    {f g h : Price m} {x y z W : ℝ} (hr : rules a b c)
    (hw : cap f g h W) (ha : menu f x a) (hb : menu g y b) (hc : menu h z c) :
    x + y + z ≤ W := by
  obtain ⟨s,hs⟩ := colors ha
  obtain ⟨t,ht⟩ := colors hb
  obtain ⟨r,hr'⟩ := colors hc
  let L := slice (m:=m) fun e => cells (s e) (t e) (r e)
  by_contra! hgt
  refine hr (fun u => x ≤ f (L u)) (fun v => y ≤ g (L v)) (fun w => z ≤ h (L w)) ?_ ?_ ?_ ?_
  · intro i u v hu
    apply hs i
    intro e he
    simpa [L,slice] using hu (s e) (t e) (r e) he
  · intro j u v hu
    apply ht j
    intro e he
    simpa [L,slice] using hu (s e) (t e) (r e) he
  · intro l u v hu
    apply hr' l
    intro e he
    simpa [L,slice] using hu (s e) (t e) (r e) he
  · rintro u v w ⟨hu,hv,hw'⟩ hx hy hz
    exact hgt.not_ge ((add_le_add (add_le_add hx hy) hz).trans
      (hw (L u) (L v) (L w) (sliced hu) (sliced hv) (sliced hw')))
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
lemma rule223 : rules 2 2 3 := by
  intro P Q R a b c f
  have e0 := a 0 7 56 (by decide +kernel)
  have e1 := a 0 7 61 (by decide +kernel)
  have e2 := a 0 7 62 (by decide +kernel)
  have e3 := a 0 29 38 (by decide +kernel)
  have e4 := a 0 40 55 (by decide +kernel)
  have e5 := a 1 448 3584 (by decide +kernel)
  have e6 := a 1 1600 2496 (by decide +kernel)
  have e7 := a 1 1984 3584 (by decide +kernel)
  have e8 := a 1 2944 3136 (by decide +kernel)
  have e9 := a 1 3008 3584 (by decide +kernel)
  have e10 := b 0 69 451 (by decide +kernel)
  have e11 := b 0 131 325 (by decide +kernel)
  have e12 := b 0 194 455 (by decide +kernel)
  have e13 := b 0 195 325 (by decide +kernel)
  have e14 := b 0 195 390 (by decide +kernel)
  have e15 := b 0 199 320 (by decide +kernel)
  have e16 := b 0 199 384 (by decide +kernel)
  have e17 := b 0 199 448 (by decide +kernel)
  have e18 := b 0 320 391 (by decide +kernel)
  have e19 := b 1 1048 2616 (by decide +kernel)
  have e20 := b 1 1560 2096 (by decide +kernel)
  have e21 := b 1 1592 2592 (by decide +kernel)
  have e22 := b 1 1592 2600 (by decide +kernel)
  have e23 := b 1 1592 3088 (by decide +kernel)
  have e24 := b 1 1592 3632 (by decide +kernel)
  have e25 := b 1 2088 3608 (by decide +kernel)
  have e26 := c 0 9 576 (by decide +kernel)
  have e27 := c 0 72 585 (by decide +kernel)
  have e28 := c 0 73 521 (by decide +kernel)
  have e29 := c 0 520 577 (by decide +kernel)
  have e30 := c 1 18 1152 (by decide +kernel)
  have e31 := c 1 18 1154 (by decide +kernel)
  have e32 := c 1 146 1042 (by decide +kernel)
  have e33 := c 1 1040 1154 (by decide +kernel)
  have e34 := c 1 1154 1168 (by decide +kernel)
  have e35 := c 2 36 2304 (by decide +kernel)
  have e36 := c 2 292 2304 (by decide +kernel)
  have e37 := c 2 2304 2340 (by decide +kernel)
  have e38 := f 7 1592 2304 (by decide +kernel)
  have e39 := f 7 2600 1168 (by decide +kernel)
  have e40 := f 7 2616 1152 (by decide +kernel)
  have e41 := f 7 3632 72 (by decide +kernel)
  have e42 := f 29 2592 1154 (by decide +kernel)
  have e43 := f 38 3088 585 (by decide +kernel)
  have e44 := f 40 455 1040 (by decide +kernel)
  have e45 := f 55 448 520 (by decide +kernel)
  have e46 := f 56 199 2304 (by decide +kernel)
  have e47 := f 56 325 1154 (by decide +kernel)
  have e48 := f 56 391 576 (by decide +kernel)
  have e49 := f 61 194 2304 (by decide +kernel)
  have e50 := f 61 320 1154 (by decide +kernel)
  have e51 := f 62 384 577 (by decide +kernel)
  have e52 := f 448 3608 36 (by decide +kernel)
  have e53 := f 1600 131 2340 (by decide +kernel)
  have e54 := f 1984 2088 18 (by decide +kernel)
  have e55 := f 1984 2096 9 (by decide +kernel)
  have e56 := f 2496 1560 36 (by decide +kernel)
  have e57 := f 2944 69 1042 (by decide +kernel)
  have e58 := f 3008 1048 36 (by decide +kernel)
  have e59 := f 3136 390 521 (by decide +kernel)
  have e60 := f 3584 195 292 (by decide +kernel)
  have e61 := f 3584 325 146 (by decide +kernel)
  have e62 := f 3584 390 73 (by decide +kernel)
  have e63 := f 3584 451 36 (by decide +kernel)
  clear a b c f
  grind only

end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
lemma rule125 : rules 1 2 5 := by
  intro P Q R a b c f
  have e0 := a 0 31 994 (by decide +kernel)
  have e1 := a 0 31 1017 (by decide +kernel)
  have e2 := a 0 47 978 (by decide +kernel)
  have e3 := a 0 61 962 (by decide +kernel)
  have e4 := a 0 87 952 (by decide +kernel)
  have e5 := a 0 111 959 (by decide +kernel)
  have e6 := a 0 111 984 (by decide +kernel)
  have e7 := a 0 207 944 (by decide +kernel)
  have e8 := a 0 283 740 (by decide +kernel)
  have e9 := a 0 283 741 (by decide +kernel)
  have e10 := a 0 283 756 (by decide +kernel)
  have e11 := a 0 303 756 (by decide +kernel)
  have e12 := a 0 482 573 (by decide +kernel)
  have e13 := a 0 483 670 (by decide +kernel)
  have e14 := a 0 487 539 (by decide +kernel)
  have e15 := a 0 573 962 (by decide +kernel)
  have e16 := a 0 639 911 (by decide +kernel)
  have e17 := a 0 719 888 (by decide +kernel)
  have e18 := b 0 3 28 (by decide +kernel)
  have e19 := b 0 6 29 (by decide +kernel)
  have e20 := b 0 7 24 (by decide +kernel)
  have e21 := b 0 12 19 (by decide +kernel)
  have e22 := b 0 13 18 (by decide +kernel)
  have e23 := b 1 64 992 (by decide +kernel)
  have e24 := b 1 96 992 (by decide +kernel)
  have e25 := b 1 288 704 (by decide +kernel)
  have e26 := b 1 288 960 (by decide +kernel)
  have e27 := b 1 320 672 (by decide +kernel)
  have e28 := b 1 352 896 (by decide +kernel)
  have e29 := b 1 384 608 (by decide +kernel)
  have e30 := b 1 384 992 (by decide +kernel)
  have e31 := c 0 0 33 (by decide +kernel)
  have e32 := c 1 0 66 (by decide +kernel)
  have e33 := c 1 2 64 (by decide +kernel)
  have e34 := c 2 0 132 (by decide +kernel)
  have e35 := c 3 0 264 (by decide +kernel)
  have e36 := c 4 0 528 (by decide +kernel)
  have e37 := c 4 16 512 (by decide +kernel)
  have e38 := c 4 16 528 (by decide +kernel)
  have e39 := f 31 992 0 (by decide +kernel)
  have e40 := f 47 960 16 (by decide +kernel)
  have e41 := f 61 896 66 (by decide +kernel)
  have e42 := f 61 960 2 (by decide +kernel)
  have e43 := f 87 672 264 (by decide +kernel)
  have e44 := f 111 384 528 (by decide +kernel)
  have e45 := f 207 288 528 (by decide +kernel)
  have e46 := f 283 608 132 (by decide +kernel)
  have e47 := f 303 704 16 (by decide +kernel)
  have e48 := f 482 29 512 (by decide +kernel)
  have e49 := f 483 12 528 (by decide +kernel)
  have e50 := f 487 24 512 (by decide +kernel)
  have e51 := f 539 352 132 (by decide +kernel)
  have e52 := f 573 384 66 (by decide +kernel)
  have e53 := f 639 384 0 (by decide +kernel)
  have e54 := f 670 320 33 (by decide +kernel)
  have e55 := f 719 288 16 (by decide +kernel)
  have e56 := f 740 19 264 (by decide +kernel)
  have e57 := f 741 18 264 (by decide +kernel)
  have e58 := f 756 3 264 (by decide +kernel)
  have e59 := f 888 3 132 (by decide +kernel)
  have e60 := f 911 96 16 (by decide +kernel)
  have e61 := f 944 13 66 (by decide +kernel)
  have e62 := f 952 7 64 (by decide +kernel)
  have e63 := f 959 64 0 (by decide +kernel)
  have e64 := f 962 28 33 (by decide +kernel)
  have e65 := f 978 12 33 (by decide +kernel)
  have e66 := f 984 6 33 (by decide +kernel)
  have e67 := f 994 29 0 (by decide +kernel)
  have e68 := f 1017 6 0 (by decide +kernel)
  clear a b c f
  grind only

end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
lemma rule134 : rules 1 3 4 := by
  intro P Q R a b c f
  have e0 := a 0 255 4082 (by decide +kernel)
  have e1 := a 0 255 4092 (by decide +kernel)
  have e2 := a 0 631 3469 (by decide +kernel)
  have e3 := a 0 631 3544 (by decide +kernel)
  have e4 := a 0 1262 2843 (by decide +kernel)
  have e5 := a 0 1262 2993 (by decide +kernel)
  have e6 := a 0 1535 3839 (by decide +kernel)
  have e7 := a 0 1831 3544 (by decide +kernel)
  have e8 := a 0 2993 3662 (by decide +kernel)
  have e9 := b 0 3 13 (by decide +kernel)
  have e10 := b 0 5 10 (by decide +kernel)
  have e11 := b 1 80 160 (by decide +kernel)
  have e12 := b 2 256 3840 (by decide +kernel)
  have e13 := b 2 1280 2560 (by decide +kernel)
  have e14 := b 2 2560 3840 (by decide +kernel)
  have e15 := c 0 0 273 (by decide +kernel)
  have e16 := c 1 0 546 (by decide +kernel)
  have e17 := c 2 0 1092 (by decide +kernel)
  have e18 := c 3 0 2184 (by decide +kernel)
  have e19 := f 255 3840 0 (by decide +kernel)
  have e20 := f 631 1280 2184 (by decide +kernel)
  have e21 := f 1262 2560 273 (by decide +kernel)
  have e22 := f 1535 2560 0 (by decide +kernel)
  have e23 := f 1831 80 2184 (by decide +kernel)
  have e24 := f 2843 160 1092 (by decide +kernel)
  have e25 := f 2993 10 1092 (by decide +kernel)
  have e26 := f 3469 80 546 (by decide +kernel)
  have e27 := f 3544 5 546 (by decide +kernel)
  have e28 := f 3662 160 273 (by decide +kernel)
  have e29 := f 3839 256 0 (by decide +kernel)
  have e30 := f 4082 13 0 (by decide +kernel)
  have e31 := f 4092 3 0 (by decide +kernel)
  clear a b c f
  grind only

end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}

variable {f g h : Price m} {x y z W : ℝ}

def pairCap (f g : Price m) (x y : ℝ) :=
  ∀ A B, Disjoint A B → x ≤ f A → y ≤ g B → False

lemma shared {S T : Bundle m} (hf : under f x S) (hg : under g y T)
    (hp : pairCap f g x y) : under f x T := by
  intro A B h
  have H (R) (hr : y ≤ g R) : x ≤ f R := by
    rcases hf R (S \ R) (by intro i hi; simp; tauto) with h|h
    · exact h
    exact (hp _ _ sdiff_disjoint h hr).elim
  exact (hg A B h).imp (H A) (H B)

lemma joint_three {S T : Bundle m}
    (hf : under f x S) (hg : under g y T) (hd : Disjoint S T)
    (hh : menu h z 3) (hw : cap f g h W) : x + y + z ≤ W := by
  obtain ⟨U,hU,hz⟩ := hh
  have H {V : Bundle m} {p : Price m} {a : ℝ} (hp : under p a V)
      (i j : Fin 3) (hij : i ≠ j) : a ≤ p (V \ U i) ∨ a ≤ p (V \ U j) := by
    apply hp
    intro e he
    have hn : e ∈ U i → e ∉ U j := fun he => disjoint_left.mp (hU i j hij) he
    simp only [mem_union,mem_sdiff,he,true_and]
    tauto
  obtain ⟨i,hi,hj⟩ : ∃ i, x ≤ f (S \ U i) ∧ y ≤ g (T \ U i) := by
    rcases H hf 0 1 (by decide) with he|he
    · rcases H hf 1 2 (by decide) with h1|h2
      · exact (H hg 0 1 (by decide)).elim (fun h => ⟨0,he,h⟩) (fun h => ⟨1,h1,h⟩)
      · exact (H hg 0 2 (by decide)).elim (fun h => ⟨0,he,h⟩) (fun h => ⟨2,h2,h⟩)
    · rcases H hf 0 2 (by decide) with h0|h2
      · exact (H hg 0 1 (by decide)).elim (fun h => ⟨0,h0,h⟩) (fun h => ⟨1,he,h⟩)
      · exact (H hg 1 2 (by decide)).elim (fun h => ⟨1,he,h⟩) (fun h => ⟨2,h2,h⟩)
  have hk := (hz i (U i) (U i) (by simp)).elim id id
  exact (add_le_add (add_le_add hi hj) hk).trans
    (hw _ _ _ (hd.mono sdiff_subset sdiff_subset) sdiff_disjoint sdiff_disjoint)

structure Top (f : Price m) (x y : ℝ) : Prop where
  exists_pair : ∃ S T, Disjoint S T ∧ under f x S ∧ under f y T

lemma conflict (hw : cap f g h W) (hn : 0 ≤ h ∅) (hf : menu f x 1)
    {u : ℝ} (hg : Top g y u) (hh : menu h z 3) :
    x + y ≤ W ∨ x + u + z ≤ W := by
  by_cases hy : x + y ≤ W
  · exact Or.inl hy
  obtain ⟨R,_,hr⟩ := hf
  obtain ⟨S,T,hst,hs,ht⟩ := hg.exists_pair
  have h : pairCap f g x y := by
    intro A B hab ha hb
    have H := hw A B ∅ hab (by simp) (by simp)
    linarith
  exact Or.inr (joint_three (shared (hr 0) hs h) ht hst hh hw)
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

structure Row (m : ℕ) where
  f : Price m
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  h1 : b ≤ a
  h2 : c ≤ b
  h3 : d ≤ c
  h4 : e ≤ d
  h5 : 0 ≤ e
  nn : ∀ S, 0 ≤ f S
  m1 : menu f a 1
  m2 : menu f b 2
  m3 : menu f c 3
  m4 : menu f d 4
  m5 : menu f e 5
  top : Top f a b

variable {m : ℕ} {A B C : Row m} {W : ℝ}
def fits (A B C : Row m) (W : ℝ) := cap A.f B.f C.f W

lemma fits.bac (h : fits A B C W) : fits B A C W := by
  intro a b c ha hb hc
  rw [add_comm (B.f a) (A.f b)]
  exact h b a c ha.symm hc hb
lemma fits.acb (h : fits A B C W) : fits A C B W := by
  intro a c b ha hb hc
  rw [add_right_comm]
  exact h a b c hb ha hc.symm
lemma fits.cba (h : fits A B C W) : fits C B A W := h.bac.acb.bac
lemma fits.bca (h : fits A B C W) : fits B C A W := h.bac.acb
lemma fits.cab (h : fits A B C W) : fits C A B W := h.acb.bac

lemma fits.nonneg (h : fits A B C W) : 0 ≤ W :=
  (add_nonneg (add_nonneg (A.nn ∅) (B.nn ∅)) (C.nn ∅)).trans (h ∅ ∅ ∅ (by simp) (by simp) (by simp))

lemma fits.p125 (h : fits A B C W) : A.a + B.b + C.e ≤ W :=
  certify rule125 h A.m1 B.m2 C.m5

lemma fits.p120 (h : fits A B C W) : A.a + B.b ≤ W := by
  have hz : menu C.f 0 5 :=
    ⟨fun _ => ∅,fun _ _ _ => by simp,fun _ T _ _ => Or.inl (C.nn T)⟩
  simpa only [add_zero] using certify rule125 h A.m1 B.m2 hz

lemma fits.p134 (h : fits A B C W) : A.a + B.c + C.d ≤ W :=
  certify rule134 h A.m1 B.m3 C.m4

lemma fits.p223 (h : fits A B C W) : A.b + B.b + C.c ≤ W :=
  certify rule223 h A.m2 B.m2 C.m3

lemma fits.pair (h : fits A B C W) :
    A.a + B.a ≤ W ∨ (A.a + B.b + C.c ≤ W ∧ B.a + A.b + C.c ≤ W) := by
  by_cases e : A.a + B.a ≤ W
  · exact Or.inl e
  exact Or.inr ⟨(conflict h (C.nn _) A.m1 B.top C.m3).resolve_left e,
    (conflict h.bac (C.nn _) B.m1 A.top C.m3).resolve_left (by rwa [add_comm])⟩

def value (A : Row m) (x : ℝ) :=
  if x ≤ 1/4 then x * (A.a + A.b + A.c + A.d) + (1-4*x)*A.e
  else if x ≤ 1/3 then x * (A.a + A.b + A.c) + (1-3*x)*A.d
  else if x ≤ 1/2 then x * (A.a + A.b) + (1-2*x)*A.c
  else x * A.a + (1-x)*A.b
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ} {A B C : Row m} {W : ℝ}
lemma fits.v444 (h : fits A B C W) :
    value A (1/3) + value B (1/3) + value C (1/3) ≤ (7/6)*W := by
  norm_num [value]
  rcases h.bca.pair with p011|⟨p312,p321⟩ <;>
    rcases h.acb.pair with p101|⟨p132,p231⟩ <;>
    rcases h.pair with p110|⟨p123,p213⟩
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, A.h2, h.p223, h.acb.p223, p011, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.acb.p223, h.bac.p134, h.cab.p134, p011, p123]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h2, h.p223, h.bca.p223, h.bac.p134, p011, p132, p231]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.bca.p223, h.bac.p134, h.cab.p134, p011, p132, p231, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h2, h.p120, h.p223, h.cba.p134, p312, p101]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h2, h.cba.p120, h.acb.p223, h.p134, p312, p321, p101, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h2, h.cba.p120, h.p223, p312, p321, p132, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, p312, p231, p123]

lemma fits.v633 (h : fits A B C W) :
    value A (1/2) + value B (1/4) + value C (1/4) ≤ (7/6)*W := by
  norm_num [value]
  rcases h.bca.pair with p011|⟨p312,p321⟩ <;>
    rcases h.acb.pair with p101|⟨p132,p231⟩ <;>
    rcases h.pair with p110|⟨p123,p213⟩
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.p223, h.acb.p223, h.acb.p134, p011, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h2, B.h3, C.h3, h.bac.p120, h.cab.p120, h.acb.p223, p011, p123]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.bca.p120, h.acb.p120, h.p223, h.acb.p134, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h3, C.h3, p132, p231, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h3, h.cab.p120, h.bca.p120, h.p223, h.acb.p223, h.cba.p134, h.p134, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.cba.p120, h.bac.p120, h.acb.p223, h.acb.p134, p101, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.bca.p120, h.acb.p120, h.p223, h.acb.p134, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, B.h3, C.h3, p132, p231, p123, p213]

lemma fits.v543 (h : fits A B C W) :
    value A (5/12) + value B (1/3) + value C (1/4) ≤ (7/6)*W := by
  norm_num [value]
  rcases h.bca.pair with p011|⟨p312,p321⟩ <;>
    rcases h.acb.pair with p101|⟨p132,p231⟩ <;>
    rcases h.pair with p110|⟨p123,p213⟩
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.p223, h.acb.p223, h.bca.p223, h.bac.p134, h.p134, p011, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.cba.p120, h.acb.p223, h.bac.p134, h.p134, p101, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.p223, h.bca.p223, h.bac.p134, h.acb.p134, p011, p132, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.p120, h.bca.p223, h.bac.p134, p011, p132, p231, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.cba.p120, h.bac.p120, h.p223, h.acb.p223, h.cba.p134, h.p134, p312, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.cba.p120, h.p120, h.acb.p223, h.p134, p312, p321, p101, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.cba.p120, h.acb.p120, h.p223, h.p134, p312, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, p321, p132, p231, p123, p213]

lemma fits.v642 (h : fits A B C W) :
    value A (1/2) + value B (1/3) + value C (1/6) ≤ (7/6)*W := by
  norm_num [value]
  rcases h.bca.pair with p011|⟨p312,p321⟩ <;>
    rcases h.acb.pair with p101|⟨p132,p231⟩ <;>
    rcases h.pair with p110|⟨p123,p213⟩
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.p223, h.acb.p223, h.p125, h.bac.p125, h.p134, p011, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, C.h4, h.p223, h.acb.p223, h.p134, p011, p101, p123, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.cab.p120, h.p223, h.p125, h.bac.p125, h.p134, p011, p132, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.p125, p132, p231, p213]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h4, h.cba.p120, h.bca.p120, h.p223, h.acb.p223, h.p125, h.bac.p125, h.p134, p101, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.acb.p223, h.bac.p125, h.cba.p134, h.p134, p101, p123]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, h.cab.p120, h.bca.p120, h.p223, h.p125, h.bac.p125, h.p134, p132, p231, p110]
  · linarith only [h.nonneg,A.h3,B.h3,C.h3,A.h4,B.h4,C.h4,A.h5,B.h5,C.h5, C.h3, h.bac.p125, p132, p231, p123]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

variable {m : ℕ} {A B C : Row m} {W x y z : ℝ}

def cut (x : ℝ) := x=0 ∨ x=1/4 ∨ x=1/3 ∨ x=1/2 ∨ x=1

lemma span (A : Row m) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    ∃ l r s : ℝ, 0 ≤ l ∧ l ≤ x ∧ x ≤ r ∧ r ≤ 1 ∧ cut l ∧ cut r ∧
      ∀ u, l ≤ u → u ≤ r → value A u = value A x + (u-x)*s := by
  by_cases h : x ≤ 1/4
  · refine ⟨0,1/4,A.a+A.b+A.c+A.d-4*A.e,le_rfl,hx,h,by norm_num,by simp [cut],
      by simp [cut],fun u _ hu => ?_⟩
    simp only [value,hu,h,if_true]
    ring
  by_cases k : x ≤ 1/3
  · refine ⟨1/4,1/3,A.a+A.b+A.c-3*A.d,by norm_num,le_of_not_ge h,k,by norm_num,
      by simp [cut],by simp [cut],fun u hl hu => ?_⟩
    simp only [value,hu,h,k,if_true,if_false]
    split
    · rw [show u=1/4 by linarith]; ring
    ring
  by_cases l : x ≤ 1/2
  · refine ⟨1/3,1/2,A.a+A.b-2*A.c,by norm_num,le_of_not_ge k,l,by norm_num,
      by simp [cut],by simp [cut],fun u hl hu => ?_⟩
    have ht : ¬u ≤ 1/4 := by linarith
    simp only [value,hu,h,k,l,ht,if_true,if_false]
    split
    · rw [show u=1/3 by linarith]; ring
    ring
  refine ⟨1/2,1,A.a-A.b,by norm_num,le_of_not_ge l,hx',le_rfl,
    by simp [cut],by simp [cut],fun u hl _ => ?_⟩
  have ht : ¬u ≤ 1/4 := by linarith
  have ht' : ¬u ≤ 1/3 := by linarith
  simp only [value,h,k,l,ht,ht',if_false]
  split
  · rw [show u=1/2 by linarith]; ring
  ring

lemma move (A B : Row m) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y ≤ 1) :
    ∃ u v, 0 ≤ u ∧ 0 ≤ v ∧ u+v=x+y ∧ (cut u ∨ cut v) ∧
      value A x + value B y ≤ value A u + value B v := by
  obtain ⟨a,b,s,ha,hax,hxb,_,ka,kb,fa⟩ := span A hx (by linarith)
  obtain ⟨c,d,t,hc,hcy,hyd,_,kc,kd,fb⟩ := span B hy (by linarith)
  rcases le_total s t with hst|hst
  · rcases le_total (x-a) (d-y) with hl|hl
    · refine ⟨a,y+(x-a),ha,by linarith,by ring,Or.inl ka,?_⟩
      rw [fa a le_rfl (by linarith),fb (y+(x-a)) (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hst)]
    · refine ⟨x-(d-y),d,by linarith,by linarith,by ring,Or.inr kd,?_⟩
      rw [fa (x-(d-y)) (by linarith) (by linarith),fb d (by linarith) le_rfl]
      nlinarith [mul_nonneg (sub_nonneg.mpr hyd) (sub_nonneg.mpr hst)]
  · rcases le_total (b-x) (y-c) with hl|hl
    · refine ⟨b,y-(b-x),by linarith,by linarith,by ring,Or.inl kb,?_⟩
      rw [fa b (by linarith) le_rfl,fb (y-(b-x)) (by linarith) (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hst)]
    · refine ⟨x+(y-c),c,by linarith,hc,by ring,Or.inr kc,?_⟩
      rw [fa (x+(y-c)) (by linarith) (by linarith),fb c le_rfl (by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hcy) (sub_nonneg.mpr hst)]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

variable {m : ℕ} {A B C : Row m} {W x y z : ℝ}
lemma value_le (R : Row m) (hx : 0 ≤ x) : value R x ≤ x*R.a + (1-x)*R.b := by
  unfold value
  split_ifs
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr R.h2),
      mul_nonneg hx (sub_nonneg.mpr (R.h3.trans R.h2)),
      mul_nonneg (show 0≤1-4*x by linarith) (sub_nonneg.mpr (R.h4.trans (R.h3.trans R.h2)))]
  · nlinarith [mul_nonneg hx (sub_nonneg.mpr R.h2),
      mul_nonneg (show 0≤1-3*x by linarith) (sub_nonneg.mpr (R.h3.trans R.h2))]
  · nlinarith [mul_nonneg (show 0≤1-2*x by linarith) (sub_nonneg.mpr R.h2)]
  exact le_rfl

lemma fits.zero (h : fits A B C W) (hx : 0 ≤ x) (hy : 0 ≤ y) (he : x+y=1) :
    value A x + value B y + value C 0 ≤ (7/6)*W := by
  have hc : value C 0 = C.e := by norm_num [value]
  have aux : x*(A.a+B.b+C.e)+y*(B.a+A.b+C.e) ≤ x*W+y*W :=
    add_le_add (mul_le_mul_of_nonneg_left h.p125 hx) (mul_le_mul_of_nonneg_left h.bac.p125 hy)
  have he' := show y=1-x by linarith
  subst y
  linarith only [h.nonneg,hc,aux,value_le A hx,value_le B hy]

lemma fits.two (h : fits A B C W) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x+y+z=1) (ha : cut x) (hb : cut y) :
    value A x + value B y + value C z ≤ (7/6)*W := by
  rcases ha with hx'|hx'|hx'|hx'|hx' <;> rcases hb with hy'|hy'|hy'|hy'|hy'
  · have H := h.bca.zero (x:=y) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show x=0 by linarith]
    linarith only [H]
  · have H := h.bca.zero (x:=y) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show x=0 by linarith]
    linarith only [H]
  · have H := h.bca.zero (x:=y) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show x=0 by linarith]
    linarith only [H]
  · have H := h.bca.zero (x:=y) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show x=0 by linarith]
    linarith only [H]
  · have H := h.bca.zero (x:=y) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show x=0 by linarith]
    linarith only [H]
  · have H := h.acb.zero (x:=x) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show y=0 by linarith]
    linarith only [H]
  · rw [show x = 1/4 by linarith, show y = 1/4 by linarith, show z = 1/2 by linarith]
    linarith only [h.cab.v633]
  · rw [show x = 1/4 by linarith, show y = 1/3 by linarith, show z = 5/12 by linarith]
    linarith only [h.cba.v543]
  · rw [show x = 1/4 by linarith, show y = 1/2 by linarith, show z = 1/4 by linarith]
    linarith only [h.bac.v633]
  · linarith
  · have H := h.acb.zero (x:=x) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show y=0 by linarith]
    linarith only [H]
  · rw [show x = 1/3 by linarith, show y = 1/4 by linarith, show z = 5/12 by linarith]
    linarith only [h.cab.v543]
  · rw [show x = 1/3 by linarith, show y = 1/3 by linarith, show z = 1/3 by linarith]
    linarith only [h.v444]
  · rw [show x = 1/3 by linarith, show y = 1/2 by linarith, show z = 1/6 by linarith]
    linarith only [h.bac.v642]
  · linarith
  · have H := h.acb.zero (x:=x) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show y=0 by linarith]
    linarith only [H]
  · rw [show x = 1/2 by linarith, show y = 1/4 by linarith, show z = 1/4 by linarith]
    linarith only [h.v633]
  · rw [show x = 1/2 by linarith, show y = 1/3 by linarith, show z = 1/6 by linarith]
    linarith only [h.v642]
  · have H := h.zero (x:=x) (y:=y) (by linarith) (by linarith) (by linarith)
    rw [show z=0 by linarith]
    linarith only [H]
  · linarith
  · have H := h.acb.zero (x:=x) (y:=z) (by linarith) (by linarith) (by linarith)
    rw [show y=0 by linarith]
    linarith only [H]
  · linarith
  · linarith
  · linarith
  · linarith

lemma fits.one (h : fits A B C W) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x+y+z=1) (ha : cut x) :
    value A x + value B y + value C z ≤ (7/6)*W := by
  obtain ⟨u,v,hu,hv,he',hh,hv'⟩ := move B C hy hz (by linarith)
  rcases hh with hk|hk
  · linarith only [hv',h.two hx hu hv (by linarith) ha hk]
  · linarith only [hv',h.acb.two hx hv hu (by linarith) ha hk]

lemma fits.bound (h : fits A B C W) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x+y+z=1) :
    value A x + value B y + value C z ≤ (7/6)*W := by
  obtain ⟨u,v,hu,hv,he',hh,hv'⟩ := move A B hx hy (by linarith)
  rcases hh with hk|hk
  · linarith only [hv',h.one hu hv hz (by linarith) hk]
  · linarith only [hv',h.bac.one hv hu hz (by linarith) hk]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}

variable {p w : Price m} {b : ℝ} {f : Price m}
structure Book (p w f : Price m) (b : ℝ) : Prop where
  lot : p ∈ Lottery ℝ (Bundle m)
  nn : ∀ S, 0 ≤ f S
  pos : ∀ S, 0 ≤ w S
  zero : w ∅ = 0
  small : ∀ S, S ≠ ∅ → p S ≤ b
  cover : ∀ S, under f (w S) S
  dis : ∀ S T, S ≠ T → 0 < w S → 0 < w T → Disjoint S T

def excessPrice (p w : Price m) (R : Finset (Bundle m)) (z : ℝ) :=
  ∑ S ∈ R, max (w S - z) 0 * p S

structure Peel (p w : Price m) (b : ℝ) (R T : Finset (Bundle m)) (S : Bundle m) : Prop where
  here : S ∈ R
  live : S = ∅ ∨ 0 < w S
  top : ∀ U ∈ R, w U ≤ w S
  next : ∅ ∈ T
  sub : T ⊆ R
  off : ∀ U ∈ T, U ≠ ∅ → U ≠ S
  spend : ∀ z, 0 ≤ z → z ≤ w S → excessPrice p w R z ≤ (w S-z)*b + excessPrice p w T z

lemma peel (h : Book p w f b) (hb : 0 ≤ b) (R : Finset (Bundle m)) (hr : ∅ ∈ R) :
    ∃ S T, Peel p w b R T S := by
  obtain ⟨A,ha,hA⟩ := R.exists_max_image w ⟨∅,hr⟩
  by_cases hp : 0 < w A
  · have hn : A ≠ ∅ := by rintro rfl; rw [h.zero] at hp; exact hp.false
    refine ⟨A,R.erase A,ha,Or.inr hp,hA,mem_erase.mpr ⟨hn.symm,hr⟩,erase_subset _ _,
      fun U hU _ => (mem_erase.mp hU).1,?_⟩
    intro z _ hz
    unfold excessPrice
    rw [← add_sum_erase _ _ ha,max_eq_left (sub_nonneg.mpr hz)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h.small _ hn) (sub_nonneg.mpr hz)) le_rfl
  refine ⟨∅,R,hr,Or.inl rfl,fun U hU => (hA _ hU).trans ((not_lt.mp hp).trans (h.pos _)),
    hr,Subset.rfl,fun _ _ h => h,?_⟩
  intro z _ hz
  exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hz) hb)

def chain (w : Price m) (R : Finset (Bundle m)) (z : ℝ) (k : ℕ) :=
  ∃ L : Fin k → Bundle m, (∀ i j, i ≠ j → Disjoint (L i) (L j)) ∧
    ∀ i, L i ∈ R ∧ (L i = ∅ ∨ 0 < w (L i)) ∧ z ≤ w (L i)

variable {S : Bundle m} {R T : Finset (Bundle m)} {z : ℝ} {k : ℕ}

lemma Peel.last (a : Peel p w b R T S) : chain w R (w S) 1 :=
  ⟨fun _ => S,fun i j hij => (hij (Subsingleton.elim i j)).elim,fun _ => ⟨a.here,a.live,le_rfl⟩⟩

lemma Peel.disjoint (a : Peel p w b R T S) (h : Book p w f b)
    {U : Bundle m} (hu : U ∈ T) (hl : U = ∅ ∨ 0 < w U) : Disjoint S U := by
  rcases hl with he|hp
  · simp [he]
  rcases a.live with he|hs
  · simp [he]
  have hn : U ≠ ∅ := by rintro rfl; rw [h.zero] at hp; exact hp.false
  exact h.dis _ _ (a.off U hu hn).symm hs hp

lemma Peel.grow (a : Peel p w b R T S) (h : Book p w f b)
    (ch : chain w T z (k+1)) : chain w R z ((k+1)+1) := by
  obtain ⟨L,hl,hz⟩ := ch
  refine ⟨Fin.cons S L,?_,?_⟩
  · intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · rename_i i
      simpa using a.disjoint h (hz i).1 (hz i).2.1
    · rename_i i
      simpa using (a.disjoint h (hz i).1 (hz i).2.1).symm
    · rename_i i j
      simpa using hl i j (fun he => hij (congrArg Fin.succ he))
  intro i
  cases i using Fin.cases
  · simp only [Fin.cons_zero]
    exact ⟨a.here,a.live,(hz 0).2.2.trans (a.top _ (a.sub (hz 0).1))⟩
  · rename_i i
    simp only [Fin.cons_succ]
    exact ⟨a.sub (hz i).1,(hz i).2⟩

lemma chain.menu_of (ch : chain w R z k) (h : Book p w f b) : menu f z k := by
  obtain ⟨L,hl,hz⟩ := ch
  exact ⟨L,hl,fun i A B hc => (h.cover (L i) A B hc).imp
    (fun H => (hz i).2.2.trans H) (fun H => (hz i).2.2.trans H)⟩

lemma Peel.zero (a : Peel p w b R T S) : excessPrice p w R (w S) = 0 := by
  unfold excessPrice
  exact sum_eq_zero fun U hU => by rw [max_eq_right (sub_nonpos.mpr (a.top U hU)),zero_mul]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}

lemma select {p w f : Price m} {b : ℝ} (h : Book p w f b) (hb : 0 ≤ b) :
    ∃ A : Row m, A.f = f ∧ (∑ S, w S * p S) ≤ value A b := by
  obtain ⟨s,R,a⟩ := peel h hb univ (mem_univ _)
  obtain ⟨t,T,d⟩ := peel h hb R a.next
  obtain ⟨u,U,e⟩ := peel h hb T d.next
  obtain ⟨v,V,l⟩ := peel h hb U e.next
  obtain ⟨q,Q,j⟩ := peel h hb V l.next
  have ab := a.top _ (a.sub d.here)
  have bc := d.top _ (d.sub e.here)
  have cd := e.top _ (e.sub l.here)
  have de := l.top _ (l.sub j.here)
  have h1 := a.last.menu_of h
  have h2 := (a.grow h d.last).menu_of h
  have h3 := (a.grow h (d.grow h e.last)).menu_of h
  have h4 := (a.grow h (d.grow h (e.grow h l.last))).menu_of h
  have h5 := (a.grow h (d.grow h (e.grow h (l.grow h j.last)))).menu_of h
  have ha : Top f (w s) (w t) := ⟨s,t,a.disjoint h d.here d.live,h.cover _,h.cover _⟩
  refine ⟨⟨f,w s,w t,w u,w v,w q,ab,bc,cd,de,h.pos _,h.nn,h1,h2,h3,h4,h5,ha⟩,rfl,?_⟩
  have bound (z : ℝ) : (∑ S, w S*p S) ≤ z + excessPrice p w univ z := by
    have hh : (∑ S, z*p S) = z := by rw [← mul_sum,h.lot.2,mul_one]
    conv_rhs => lhs; rw [← hh]
    rw [excessPrice,← sum_add_distrib]
    refine sum_le_sum fun S _ => ?_
    linarith [mul_le_mul_of_nonneg_right (le_max_left (w S-z) 0) (h.lot.1 S)]
  unfold value
  dsimp only
  split_ifs
  · linarith only [bound (w q),a.spend _ (h.pos q) (by linarith),
      d.spend _ (h.pos q) (by linarith),e.spend _ (h.pos q) (by linarith),
      l.spend _ (h.pos q) de,j.zero]
  · linarith only [bound (w v),a.spend _ (h.pos v) (by linarith),
      d.spend _ (h.pos v) (by linarith),e.spend _ (h.pos v) cd,l.zero]
  · linarith only [bound (w u),a.spend _ (h.pos u) (by linarith),
      d.spend _ (h.pos u) bc,e.zero]
  · linarith only [bound (w t),a.spend _ (h.pos t) ab,d.zero]
end HalfMenus
end

noncomputable section
namespace HalfMenus
open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000
variable {m : ℕ}
lemma make_book {p v : Price m} {b : ℝ}
    (hv : is_monotone_valuation v) (hsub : ∀ S T, v (S ∪ T) ≤ v S + v T)
    (hp : p ∈ Lottery ℝ (Bundle m)) (w : Bundle m → Bool → ℝ)
    (hs : ∀ S, S ≠ ∅ → p S ≤ b)
    (hd : ∀ S T, S ≠ T → 0 < p S → 0 < p T → Disjoint S T) :
    Book p (uplift v p w) (gain v w) b := by
  refine ⟨hp,gain_nn hv w,fun S => ?_,uplift_zero hv p w,hs,uplift_cover hv hsub p w,?_⟩
  · unfold uplift
    split
    · exact le_max_right _ _
    exact le_rfl
  intro S T hst hS hT
  exact hd _ _ hst (by by_contra hn; simp [uplift,hn] at hS)
    (by by_contra hn; simp [uplift,hn] at hT)

lemma wanted {A B C : Row m} {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (he : x+y+z=1) :
    ∃ X Y Z, Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      (6/7)*(value A x + value B y + value C z) ≤ A.f X + B.f Y + C.f Z := by
  let T : Finset (Bundle m × Bundle m × Bundle m) :=
    univ.filter fun t => Disjoint t.1 t.2.1 ∧ Disjoint t.1 t.2.2 ∧ Disjoint t.2.1 t.2.2
  have hne : T.Nonempty := ⟨(∅,∅,∅),by simp [T]⟩
  obtain ⟨⟨X,Y,Z⟩,ht,hh⟩ := exists_max_image T
    (fun t => A.f t.1 + B.f t.2.1 + C.f t.2.2) hne
  obtain ⟨hu,hv,hw⟩ := (mem_filter.mp ht).2
  have h : fits A B C (A.f X + B.f Y + C.f Z) := fun u v w hu hv hw =>
    hh (u,v,w) (mem_filter.mpr ⟨mem_univ _,hu,hv,hw⟩)
  exact ⟨X,Y,Z,hu,hv,hw,by linarith [h.bound hx hy hz he]⟩
end HalfMenus
end

set_option maxHeartbeats 3200000
open HalfMenus

theorem half_bundle_lottery_three_disjoint_requests
    {m : ℕ} (b : Fin 3 → ℝ) (v p : Fin 3 → Finset (Fin m) → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hbs : (∑ i, b i) = 1)
    (hv : ∀ i, is_monotone_valuation (v i) ∧ ∀ S T, v i (S ∪ T) ≤ v i S + v i T)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hs : ∀ i S, S ≠ ∅ → p i S ≤ b i)
    (hd : ∀ i S T, S ≠ T → 0 < p i S → 0 < p i T → Disjoint S T) :
    half_bundle_lottery v p (6/7) := by
  refine HalfMenus.access v p (fun i => (hv i).1) hp (6/7) (by norm_num) (by norm_num) ?_
  intro w
  have rows i := HalfMenus.select
    (make_book (hv i).1 (hv i).2 (hp i) (w i) (hs i) (hd i)) (hb i)
  obtain ⟨A,ha,ha'⟩ := rows 0
  obtain ⟨B,hb',hb''⟩ := rows 1
  obtain ⟨C,hc,hc'⟩ := rows 2
  rw [Fin.sum_univ_three] at hbs
  obtain ⟨X,Y,Z,hxy,hxz,hyz,hw⟩ :=
    wanted (A:=A) (B:=B) (C:=C) (hb 0) (hb 1) (hb 2) hbs
  refine ⟨![X,Y,Z],?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm | exact (hij rfl).elim
  rw [Fin.sum_univ_three,Fin.sum_univ_three]
  rw [ha,hb',hc] at hw
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ha' hb'') hc')
    (by norm_num)) hw
