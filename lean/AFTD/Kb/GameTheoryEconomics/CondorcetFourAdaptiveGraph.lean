import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourScanPrices
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFourClockComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedResampling
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSingletonGateExpectation
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedClockDistance

/-!
# condorcet_four_adaptive_graph

Topic: social_choice   Node: 6251fba7b600

Provenance: helper lemma. OP-4157, IN-2704. Independent adaptive exposure of two layers in the local fold construction. Experiment 76922 and state/campaigns/condorcet_four_tools/two_scan.md.

Given positive integers b and N, and N positive integer cutoffs with each successive one above eight times its predecessor plus 8b, consider a finite acyclic directed graph with at most four children per vertex. There are scores for each assignment of marks, zero on a given muted set and elsewhere obtained by folding the maximum child score m to z = min(m, 2t − m) with natural subtraction at the marked cutoff t, then taking the lesser of 4b² and z + 8b − floor(z/b). For any set of at most four vertices, the expected number of cutoffs at or below its maximum score under uniform independent marks is at most .5163655 N + 856.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset FoldDAG
namespace ScanBound
set_option maxHeartbeats 5000000
variable {X : Type} [Fintype X] [DecidableEq X] {b N : ℕ}

def ticks (t : Fin N → ℕ) (m : ℕ) := (univ.filter (fun i => m < t i)).card
lemma cap (t : Fin N → ℕ) (m : ℕ) : ticks t m ≤ N := card_finset_fin_le _
lemma rev (t : Fin N → ℕ) {m n : ℕ} (h : m ≤ n) : ticks t n ≤ ticks t m := by
  exact card_le_card fun _ hi => mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt h (mem_filter.mp hi).2⟩

lemma tick_close {t : Fin N → ℕ} (sep : ∀ i j, i < j → 8*t i + 8*b < t j)
    {m n : ℕ} (h : n ≤ 8*m+8*b) : ticks t m ≤ ticks t n+1 := by
  rcases le_total n m with e|e
  · exact (rev t e).trans (Nat.le_add_right _ _)
  have a : Nat.dist (ticks t m) (ticks t n) ≤ 1 :=
    condorcet_pruned_clock_distance t (8*b) sep _ _ (by omega) h
  unfold Nat.dist at a
  omega

lemma orderRank (ch : X → Finset X)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x) :
    ∃ r : X → ℕ, ∀ x, ∀ y ∈ ch x, r y < r x := by
  obtain ⟨r,hr⟩ := FoldDAG.solve ch univ (fun _ _ => subset_univ _) dag (fun _ m => m+1)
  refine ⟨r,fun x y h => ?_⟩
  rw [hr x (mem_univ _)]
  exact Nat.lt_succ_of_le (le_sup h)

lemma spread (ch : X → Finset X) (r : X → ℕ)
    (down : ∀ x, ∀ y ∈ ch x, r y < r x)
    (A B : X → ℕ) (Q : Finset X) (K : ℕ) (z : X)
    (low : ∀ x ∈ Q, r x < r z → A x ≤ K ∧ B x ≤ K)
    (keep : ∀ x ∉ Q, Nat.dist ((ch x).sup A) ((ch x).sup B) ≤ K → Nat.dist (A x) (B x) ≤ K) :
    Nat.dist ((ch z).sup A) ((ch z).sup B) ≤ K := by
  have ih (k : ℕ) (x : X) (hx : r x < k) (h : r x < r z) : Nat.dist (A x) (B x) ≤ K := by
    induction k generalizing x with
    | zero => omega
    | succ k ih =>
      by_cases e : x ∈ Q
      · obtain ⟨a,b⟩ := low x e h
        unfold Nat.dist
        omega
      exact keep x e (FoldDAG.close _ (fun y hy =>
        ih y (by have := down x y hy; omega) ((down x y hy).trans h)))
  exact FoldDAG.close _ (fun y hy => ih _ y (down _ _ hy) (down _ _ hy))

abbrev Marks (X : Type) (N : ℕ) := X → Fin N

structure Data (X : Type) [Fintype X] [DecidableEq X] (N : ℕ) where
  b : ℕ
  hb : 0 < b
  t : Fin N → ℕ
  lo : ∀ i, 0 < t i
  sep : ∀ i j, i < j → 8*t i + 8*b < t j
  ch : X → Finset X
  dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x
  muted : Finset X
  A : Marks X N → X → ℕ
  eqn : ∀ u x, A u x =
    if x ∈ muted then 0 else gate b (t (u x)) ((ch x).sup (A u))

variable (P : Data X N)

def pin (U : Finset X) (a u : Marks X N) : Marks X N :=
  fun i => if i ∈ U then u i else a i

lemma ground (u : Marks X N) (x : X) : P.A u x ≤ 4*P.b*P.b := by
  rw [P.eqn]
  split
  · exact Nat.zero_le _
  exact min_le_left _ _

lemma key (r : X → ℕ) (U : Finset X) (J : X → ℕ) (pos : U.Nonempty) (sz : U.card ≤ 16) :
    ∃ z ∈ U, (∀ i ∈ U, J z ≤ J i + 48) ∧
      ∀ i ∈ U, r i < r z → J z+3 ≤ J i := by
  let B (i) := U.filter (fun j => r j < r i)
  obtain ⟨z,hz,best⟩ := U.exists_min_image (fun i => J i + 3*(B i).card) pos
  refine ⟨z,hz,fun i hi => ?_, fun i hi h => ?_⟩
  · have s : (B i).card ≤ 16 := (card_le_card (filter_subset _ U)).trans sz
    have e := best i hi
    omega
  · have d : (B i).card < (B z).card := by
      apply card_lt_card
      constructor
      · intro j hj
        obtain ⟨u,v⟩ := mem_filter.mp hj
        exact mem_filter.mpr ⟨u,v.trans h⟩
      · intro e
        exact (lt_irrefl (r i)) (mem_filter.mp (e (mem_filter.mpr ⟨hi,h⟩))).2
    have e := best i hi
    omega

lemma front (hn : 0 < N) (U : Finset X) (a : Marks X N)
    (pos : U.Nonempty) (sz : U.card ≤ 16) :
    ∃ z ∈ U, ∃ l : ℕ, ∀ u : Marks X N,
      let B := P.A (pin U a u)
      (l ≤ (P.ch z).sup B ∧ (P.ch z).sup B ≤ 2*l) ∧
      ∀ i ∈ U, ticks P.t l ≤ ticks P.t (B i) + 50 := by
  let M (i : X) (u : Marks X N) := (P.ch i).sup (P.A (pin U a u))
  let A (i : X) := univ.sup (M i)
  have bd (i u) : M i u ≤ A i := le_sup (f:=M i) (mem_univ u)
  have score (i u) : P.A (pin U a u) i ≤ A i+8*P.b := by
    have q := bd i u
    rw [P.eqn]
    split
    · omega
    apply (min_le_right _ _).trans
    exact (Nat.sub_le _ _).trans (Nat.add_le_add_right ((min_le_left _ _).trans q) _)
  obtain ⟨r,down⟩ := orderRank P.ch P.dag
  obtain ⟨z,hz,first,earlier⟩ := key r U (fun i => ticks P.t (A i)) pos sz
  have ne : (univ : Finset (Marks X N)).Nonempty := ⟨a,mem_univ _⟩
  obtain ⟨w,_,eq⟩ := univ.exists_mem_eq_sup ne (M z)
  change A z = M z w at eq
  let l := (A z+1)/2
  refine ⟨z,hz,l,fun u => ⟨?_,?_⟩⟩
  · have low (i) (hi : i ∈ U) (e : r i < r z) : A i + 8*P.b ≤ A z/2 := by
      have hh := earlier i hi e
      by_contra! fail
      have t := tick_close P.sep (m:=A i + 8*P.b) (n:=A z) (by omega)
      have t2 := tick_close P.sep (m:=A i) (n:=A i+8*P.b) (by omega)
      omega
    have close : Nat.dist (M z w) (M z u) ≤ A z/2 := by
      apply spread P.ch r down _ _ U _ z
      · exact fun x hx g => ⟨(score x w).trans (low x hx g),(score x u).trans (low x hx g)⟩
      · intro x hx h
        rw [P.eqn,P.eqn]
        split
        · simp
        simp only [pin,if_neg hx]
        exact tame P.hb _ h
    change l ≤ M z u ∧ M z u ≤ 2*l
    unfold Nat.dist at close
    have h := bd z u
    unfold l
    omega
  · intro i hi
    have e := first i hi
    have e1 := tick_close P.sep (m:=l) (n:=A z) (by unfold l; omega)
    have e2 := tick_close P.sep (m:=A i) (n:=P.A (pin U a u) i) (by have := score i u; omega)
    omega

lemma pass (a : Marks X N) (z : X) (act : z ∉ P.muted) (l : ℕ)
    (hl : l ≤ (P.ch z).sup (P.A a)) (hu : (P.ch z).sup (P.A a) ≤ 2*l)
    (big : 2*l < P.t (a z)) : l ≤ P.A a z := by
  let m := (P.ch z).sup (P.A a)
  have h : m ≤ 4*P.b*P.b := Finset.sup_le (fun i _ => ground P a i)
  have b : m/P.b ≤ 4*P.b := Nat.div_le_of_le_mul (by rw [mul_comm];exact h)
  change m ≤ 2*l at hu
  change l ≤ m at hl
  rw [P.eqn,if_neg act]
  change l ≤ min _ (min m (2*P.t (a z)-m)+8*P.b-min m (2*P.t (a z)-m)/P.b)
  rw [min_eq_left (show m ≤ 2*P.t (a z)-m by omega)]
  omega

lemma fail (a : Marks X N) (z : X) (act : z ∉ P.muted) (l : ℕ)
    (hl : l ≤ (P.ch z).sup (P.A a))
    (small : 2*P.t (a z) ≤ l) : P.A a z ≤ 8*P.b := by
  rw [P.eqn,if_neg act]
  unfold gate
  rw [show 2*P.t (a z)-(P.ch z).sup (P.A a) = 0 by omega,_root_.min_zero]
  exact (min_le_right _ _).trans (by simp)

lemma scarce (l : ℕ) :
    (univ.filter (fun i => l < 2*P.t i ∧ P.t i ≤ 2*l)).card ≤ 1 := by
  refine card_le_one.mpr fun i hi j hj => ?_
  have a := (mem_filter.mp hi).2
  have b := (mem_filter.mp hj).2
  rcases lt_trichotomy i j with h|h|h
  · have := P.sep _ _ h; omega
  · exact h
  · have := P.sep _ _ h; omega

noncomputable def mean {Y : Type} [Fintype Y] (f : Y → ℝ) :=
  (∑ y, f y)/(Fintype.card Y : ℝ)
variable {Y Z : Type} [Fintype Y] [Fintype Z]

lemma avg_le {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun y _ => h y) (by positivity)

lemma avconst [Nonempty Y] (a : ℝ) : mean (fun _ : Y => a) = a := by
  have h : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  field_simp

lemma avadd (f g : Y → ℝ) : mean (fun y => f y + g y) = mean f + mean g := by
  rw [mean,mean,mean,sum_add_distrib,add_div]

lemma avmul (r : ℝ) (f : Y → ℝ) : mean (fun y => r * f y) = r * mean f := by
  rw [mean,mean,← mul_sum,mul_div_assoc]

lemma avswap (f : Y → Z → ℝ) :
    mean (fun y => mean (f y)) = mean (fun z => mean (fun y => f y z)) := by
  simp only [mean,← sum_div]
  rw [sum_comm]
  ring

lemma avreset (z : X) (f : Marks X N → ℝ) (hn : 0 < N) :
    mean f = mean (fun i : Fin N => mean (fun u => f (Function.update u z i))) := by
  rw [avswap (fun i u => f (Function.update u z i))]
  simp only [mean,Fintype.card_fin,← sum_div,FoldQuery.reset]
  rw [mul_div_cancel_left₀ _ (by positivity : (N:ℝ) ≠ 0)]

lemma avtwo (S : Finset (Fin N)) (a b : ℝ) (hn : 0 < N) :
    mean (fun i => if i ∈ S then a else b) = (S.card:ℝ)/N*a + (1-(S.card:ℝ)/N)*b := by
  rw [mean,Fintype.card_fin,FoldQuery.two]
  field_simp

lemma all_clear (hn : 0 < N) (S : Finset (Fin N)) (a : ℝ)
    (f : Marks X N → ℝ) (H : Finset X)
    (free : ∀ x ∈ H, ∀ (u : Marks X N) (i : Fin N), f (Function.update u x i) = f u) :
    mean (fun v : Marks X N => if ∀ x ∈ H, v x ∉ S then f v else a) =
    (1-(1-(S.card:ℝ)/N)^H.card)*a + (1-(S.card:ℝ)/N)^H.card*mean f := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  induction H using Finset.induction_on with
  | empty => simp
  | @insert x H hx ih =>
    have sm := ih (fun z hz => free z (mem_insert_of_mem hz))
    let G (v : Marks X N) := if ∀ z ∈ H, v z ∉ S then f v else a
    let F (v : Marks X N) := if ∀ z ∈ insert x H, v z ∉ S then f v else a
    have e (i : Fin N) (v : Marks X N) : F (Function.update v x i) =
        if i ∈ S then a else G v := by
      have eq : (∀ z ∈ H, Function.update v x i z ∉ S) ↔ (∀ z ∈ H, v z ∉ S) := by
        apply forall_congr'
        intro z
        apply forall_congr'
        intro hz
        rw [Function.update_of_ne (show z ≠ x by rintro rfl; contradiction)]
      simp only [F,G,Finset.forall_mem_insert,Function.update_self,eq,free x (mem_insert_self _ _)]
      split_ifs <;> tauto
    have ex (i : Fin N) : mean (fun v => F (Function.update v x i)) =
        if i ∈ S then a else mean G := by
      simp only [e]
      split
      · exact avconst _
      · rfl
    rw [avreset x F hn]
    simp_rw [ex]
    rw [avtwo S _ _ hn,show mean G = _ from sm,card_insert_of_notMem hx,pow_succ]
    ring

def pay (t : Fin N → ℕ) (S : Finset X) (C : X → Finset X) (B : X → ℕ)
    (v : Marks X N) :=
  S.sup (fun x => if (C x).sup B < t (v x) then (C x).sup B else 0)

noncomputable def loss (t : Fin N → ℕ) (S : Finset X) (C : X → Finset X) (B : X → ℕ)
    (v : Marks X N) : ℝ :=
  (N:ℝ) - ticks t (pay t S C B v)

lemma pay_aux (t : Fin N → ℕ) (S : Finset X) (C : X → Finset X) (B : X → ℕ)
    (v : Marks X N) (m : ℕ) (h : ∀ x ∈ S, (C x).sup B < t (v x) → (C x).sup B ≤ m) :
    pay t S C B v ≤ m := by
  apply Finset.sup_le
  intro x hx
  split
  · exact h _ hx ‹_›
  · omega

lemma loss_nonneg (t : Fin N → ℕ) (S : Finset X) (C : X → Finset X) (B : X → ℕ)
    (v : Marks X N) : 0 ≤ loss t S C B v :=
  sub_nonneg.mpr (by exact_mod_cast cap t (pay t S C B v))

lemma loss_out (t : Fin N → ℕ) (S : Finset X) (C : X → Finset X) (B : X → ℕ)
    (v : Marks X N) (i : Fin N) (x : X) (h : x ∉ S) :
    loss t S C B (Function.update v x i) = loss t S C B v := by
  have eq : pay t S C B (Function.update v x i) = pay t S C B v := by
    apply Finset.sup_congr rfl
    intro z hz
    rw [Function.update_of_ne (show z ≠ x by rintro rfl; contradiction)]
  rw [loss,loss,eq]

lemma sup_bound (t : Fin N → ℕ) (x : ℕ) (B : X → ℕ) (S : Finset X) (k : ℕ)
    (h : ∀ j ∈ S, ticks t x ≤ ticks t (B j) + k) : ticks t x ≤ ticks t (S.sup B) + k := by
  rcases S.eq_empty_or_nonempty with e|ne
  · subst S
    simpa using (rev t (Nat.zero_le x)).trans (Nat.le_add_right _ k)
  obtain ⟨i,hi,top⟩ := S.exists_mem_eq_sup ne B
  rw [top]
  exact h i hi

lemma pass_bound (S H : Finset X) (C : X → Finset X) (B : X → ℕ)
    (l : ℕ) (low : ∀ i ∈ H, l ≤ (C i).sup B)
    (near : ∀ i ∈ S, ∀ j ∈ C i, ticks P.t l ≤ ticks P.t (B j) + 50)
    (hn : 0 < N) :
    let y : ℝ := 1 - (ticks P.t l:ℝ)/N
    mean (loss P.t S C B) ≤ (1-y^H.card)*(y*N) +
      y^H.card*mean (loss P.t (S \ H) C B) + 50 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let R := univ.filter (fun i => l < P.t i)
  let f := loss P.t (S \ H) C B
  let w : ℝ := (N:ℝ) - ticks P.t l
  let g := fun v : Marks X N => if ∀ x ∈ H, v x ∉ R then f v else w
  have h (v : Marks X N) : loss P.t S C B v ≤ g v + 50 := by
    unfold g
    split
    next good =>
      have b : pay P.t S C B v ≤ pay P.t (S \ H) C B v := by
        apply pay_aux
        intro i hi pass
        have e : i ∉ H := fun hit =>
          good i hit (mem_filter.mpr ⟨mem_univ _,(low i hit).trans_lt pass⟩)
        have a : (if (C i).sup B < P.t (v i) then (C i).sup B else 0)
            ≤ pay P.t (S \ H) C B v :=
          Finset.le_sup (f:=fun j => if (C j).sup B < P.t (v j) then (C j).sup B else 0)
            (mem_sdiff.mpr ⟨hi,e⟩)
        simpa only [if_pos pass] using a
      have d : (ticks P.t (pay P.t (S \ H) C B v):ℝ) ≤ ticks P.t (pay P.t S C B v) := by
        exact_mod_cast rev P.t b
      unfold f loss
      linarith
    next =>
      have e : ticks P.t l ≤ ticks P.t (pay P.t S C B v) + 50 := by
        apply sup_bound
        intro i hi
        split
        · exact sup_bound _ _ _ _ _ (near i hi)
        · exact (rev P.t (Nat.zero_le l)).trans (Nat.le_add_right _ _)
      have a : (ticks P.t l:ℝ) ≤ ticks P.t (pay P.t S C B v) + 50 := by exact_mod_cast e
      unfold w loss
      linarith
  have clear : mean g = (1-(1-(R.card:ℝ)/N)^H.card)*w +
      (1-(R.card:ℝ)/N)^H.card*mean f :=
    all_clear hn R w f H (fun i hi v k => loss_out _ _ _ _ _ _ _ (fun t => (mem_sdiff.mp t).2 hi))
  intro y
  have comp : y * N = w := by unfold w y; field_simp
  apply (avg_le h).trans
  rw [avadd,avconst,clear,comp]
  rfl

lemma fail_bound (S : Finset X) (C : X → Finset X) (B : X → ℕ) (z : X)
    (small : B z ≤ 8*P.b) (v : Marks X N) :
    loss P.t S C B v ≤ loss P.t S (fun i => (C i).erase z) B v + 1 := by
  let D (i) := (C i).erase z
  have top : pay P.t S C B v ≤ 8*P.b + pay P.t S D B v := by
    apply pay_aux
    intro i hi e
    have ve : (D i).sup B < P.t (v i) :=
      lt_of_le_of_lt (Finset.sup_mono (erase_subset _ _)) e
    have aux : (if (D i).sup B < P.t (v i) then (D i).sup B else 0) ≤ pay P.t S D B v :=
      Finset.le_sup (f:=fun j => if (D j).sup B < P.t (v j) then (D j).sup B else 0) hi
    rw [if_pos ve] at aux
    apply Finset.sup_le
    intro j hj
    by_cases he : j = z
    · subst j
      omega
    · have b : B j ≤ (D i).sup B := Finset.le_sup (mem_erase.mpr ⟨he,hj⟩)
      omega
  have f : (ticks P.t (pay P.t S D B v):ℝ) ≤ ticks P.t (pay P.t S C B v) + 1 :=
    by exact_mod_cast tick_close P.sep (m:=pay P.t S D B v) (n:=pay P.t S C B v) (by omega)
  change loss P.t S C B v ≤ loss P.t S D B v + 1
  unfold loss
  linarith only [f]

lemma charge (hn : 0 < N) (l : ℕ) (f : Fin N → ℝ) (A B : ℝ) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (small : ∀ i, 2*P.t i ≤ l → f i ≤ A)
    (big : ∀ i, 2*l < P.t i → f i ≤ B)
    (cap : ∀ i, f i ≤ N) :
    let y := 1 - (ticks P.t l:ℝ)/N
    mean f ≤ y*A + (1-y)*B + 1 := by
  intro y
  let W := univ.filter (fun i => l < 2*P.t i ∧ P.t i ≤ 2*l)
  let S := univ.filter (fun i => l < P.t i)
  let g (i) := if i ∈ S then B else A
  let h (i) : ℝ := if i ∈ W then N else 0
  have up (i) : f i ≤ g i + h i := by
    by_cases e : i ∈ W
    · rw [show h i = N from if_pos e]
      have g0 : 0 ≤ g i := by unfold g; split <;> assumption
      linarith [cap i]
    unfold g h
    rw [if_neg e,add_zero]
    simp only [W,mem_filter,mem_univ,true_and] at e
    split
    next h => exact big i (by have := (mem_filter.mp h).2; omega)
    next h => exact small i (by simp [S] at h; omega)
  apply (avg_le up).trans
  rw [avadd,avtwo W (N:ℝ) 0 hn,avtwo S B A hn]
  have c : (W.card:ℝ) ≤ 1 := by exact_mod_cast scarce P l
  rw [div_mul_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)]
  change (S.card:ℝ)/N*B+_+_ ≤ (1-(S.card:ℝ)/N)*A + (1-(1-(S.card:ℝ)/N))*B + 1
  linarith

lemma combine (hn : 0 < N) (l : ℕ) (s L : ℕ) (F G V : ℝ) (f : Fin N → ℝ)
    (pf : 0 ≤ F) (pg : 0 ≤ G)
    (price : ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      y*F+(1-y)*((1-y^s)*y+y^s*G) ≤ V)
    (short : ∀ i, 2*P.t i ≤ l → f i ≤ F*N+52*L+1)
    (long : ∀ i, 2*l < P.t i →
      let y := 1 - (ticks P.t l:ℝ)/N
      f i ≤ (1-y^s)*(y*N)+y^s*(G*N+52*L)+50)
    (limit : ∀ i, f i ≤ N) :
    mean f ≤ V*N + 52*((L:ℝ)+1) := by
  let y := 1 - (ticks P.t l:ℝ)/N
  have zn : (0:ℝ) < N := by positivity
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_one zn).mpr (by exact_mod_cast cap P.t l))
  have hi : y ≤ 1 := sub_le_self _ (by positivity)
  have a := pow_nonneg hy s
  have c : y^s ≤ 1 := pow_le_one₀ hy hi
  have b := sub_nonneg.mpr c
  have e := charge P hn l f (F*N+52*L+1) ((1-y^s)*(y*N)+y^s*(G*N+52*L)+50)
    (by positivity) (by positivity) short long limit
  apply e.trans
  change y*_+(1-y)*_+1 ≤ _
  linarith only [mul_le_mul_of_nonneg_right (price y hy hi) zn.le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) b) (Nat.cast_nonneg (α:=ℝ) L),hy]

noncomputable def amount (U : Finset X) (a : Marks X N) (S : Finset X) (C : X → Finset X)
    (u : Marks X N) := mean (loss P.t S C (P.A (pin U a u)))

lemma restrict (U : Finset X) (a : Marks X N) (S : Finset X) (C : X → Finset X)
    (z : X) (hz : z ∈ U) (i : Fin N) (u : Marks X N) :
    amount P U a S C (Function.update u z i) =
    amount P (U.erase z) (Function.update a z i) S C u := by
  have e : pin U a (Function.update u z i) = pin (U.erase z) (Function.update a z i) u := by
    funext x
    by_cases h : x=z
    · subst x; simp [pin,hz]
    · simp [pin,h]
  rw [amount,amount,e]

lemma amount_cap (hn : 0 < N) (U : Finset X) (a : Marks X N)
    (S : Finset X) (C : X → Finset X) :
    mean (amount P U a S C) ≤ N := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  apply le_trans _ (avconst (Y:=Marks X N) (N:ℝ)).le
  apply avg_le
  intro u
  apply le_trans _ (avconst (Y:=Marks X N) (N:ℝ)).le
  exact avg_le (fun v => sub_le_self _ (Nat.cast_nonneg _))

open TwoScan

lemma small_case (hn : 0 < N) (U S : Finset X) (a : Marks X N) (C : X → Finset X)
    (z : X) (hz : z ∈ U) (act : z ∉ P.muted)
    (l : ℕ) (low : ∀ u, l ≤ (P.ch z).sup (P.A (pin U a u)))
    (i : Fin N) (small : 2*P.t i ≤ l) :
    mean (amount P (U.erase z) (Function.update a z i) S C) ≤
      mean (amount P (U.erase z) (Function.update a z i) S (fun j => (C j).erase z)) + 1 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let f := amount P (U.erase z) (Function.update a z i) S (fun j => (C j).erase z)
  have e (u) : amount P (U.erase z) (Function.update a z i) S C u ≤ f u + 1 := by
    unfold f
    rw [← restrict P U a _ _ z hz,← restrict P U a _ _ z hz]
    let b := pin U a (Function.update u z i)
    have d : P.A b z ≤ 8*P.b := fail P b z act l (low _)
      (by simpa [b,pin,hz] using small)
    apply (avg_le (fail_bound P S C (P.A b) z d)).trans
    rw [avadd,avconst]
    exact le_rfl
  apply (avg_le e).trans
  rw [avadd,avconst]

lemma large_case (hn : 0 < N) (U S H : Finset X) (a : Marks X N) (C : X → Finset X)
    (z : X) (hz : z ∈ U) (act : z ∉ P.muted)
    (sub : ∀ i ∈ S, C i ⊆ U)
    (hit : ∀ i ∈ H, z ∈ C i)
    (l : ℕ) (low : ∀ u, l ≤ (P.ch z).sup (P.A (pin U a u)))
    (high : ∀ u, (P.ch z).sup (P.A (pin U a u)) ≤ 2*l)
    (near : ∀ u i, i ∈ U → ticks P.t l ≤ ticks P.t (P.A (pin U a u) i)+50)
    (i : Fin N) (big : 2*l < P.t i) :
    let y := 1 - (ticks P.t l:ℝ)/N
    mean (amount P (U.erase z) (Function.update a z i) S C) ≤
      (1-y^H.card)*(y*N)+y^H.card*mean (amount P (U.erase z) (Function.update a z i) (S \ H) C)+50 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  intro y
  let f := amount P (U.erase z) (Function.update a z i) (S \ H) C
  have e (u) : amount P (U.erase z) (Function.update a z i) S C u ≤
      (1-y^H.card)*(y*N)+y^H.card*f u+50 := by
    unfold f
    rw [← restrict P U a _ _ z hz,← restrict P U a _ _ z hz]
    let b := pin U a (Function.update u z i)
    have d : l ≤ P.A b z := pass P b z act l (low _) (high _)
      (by simpa [b,pin,hz] using big)
    exact pass_bound P S H C (P.A b) l
      (fun j hj => d.trans (le_sup (hit _ hj)))
      (fun j hj k hk => near _ k (sub j hj hk)) hn
  apply (avg_le e).trans
  rw [avadd,avadd,avconst,avconst,avmul]

lemma cost_mean (hn : 0 < N) (U : Finset X) (a : Marks X N)
    (S : Finset X) (C : X → Finset X) (size : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (live : ∀ x ∈ U, x ∉ P.muted) (sz : U.card ≤ 16)
    (sub : ∀ i ∈ S, C i ⊆ U) :
    mean (amount P U a S C) ≤ value S (fun i => (C i).card)*N + 52*U.card := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  induction U using Finset.strongInductionOn generalizing a S C with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with e|pos
    · subst U
      have z : ticks P.t 0 = N := by simp [ticks,P.lo]
      have term (u v) : loss P.t S C (P.A (pin ∅ a u)) v = 0 := by
        have b : pay P.t S C (P.A (pin ∅ a u)) v ≤ 0 :=
          pay_aux _ _ _ _ _ _ (fun j hj _ => by rw [subset_empty.mp (sub j hj)]; simp)
        rw [loss,Nat.eq_zero_of_le_zero b,z,sub_self]
      have eq : amount P ∅ a S C = fun _ => 0 := by
        funext u; unfold amount; rw [show loss P.t S C (P.A (pin ∅ a u)) = _ from funext (term u)]; exact avconst _
      rw [eq,avconst]
      have := (condorcet_four_scan_prices S _ size deg).1.1
      positivity
    obtain ⟨z,hz,l,pivot⟩ := front P hn U a pos sz
    have act := live z hz
    let H := S.filter (fun j => z ∈ C j)
    have hs : H ⊆ S := filter_subset _ _
    have hit (j) (hj : j ∈ H) : z ∈ C j := (mem_filter.mp hj).2
    let B := U.erase z
    let K (j) := (C j).erase z
    have fewer : B ⊂ U := erase_ssubset hz
    have live' : ∀ x ∈ B, x ∉ P.muted := fun x hx => live x (mem_erase.mp hx).2
    have sz' : B.card ≤ 16 := (card_le_card fewer.1).trans sz
    have inc : (B.card:ℝ)+1 = U.card := by exact_mod_cast card_erase_add_one hz
    let w (i) := Function.update a z i
    rw [avreset z _ hn]
    simp_rw [restrict P U a _ _ z hz]
    have away (j) (hj : j ∈ S \ H) : C j ⊆ B := by
      obtain ⟨u,v⟩ := mem_sdiff.mp hj
      intro k hk
      exact mem_erase.mpr ⟨fun e => v (mem_filter.mpr ⟨u,e ▸ hk⟩),sub j u hk⟩
    by_cases empty : H = ∅
    · have e : S \ H = S := by simp [empty]
      rw [e] at away
      have bound (i : Fin N) := ih B fewer (w i) S C size deg live' sz' away
      apply (avg_le bound).trans
      rw [avconst]
      linarith only [inc]
    have s2 := (card_le_card (sdiff_subset (s:=S) (t:=H))).trans size
    have d2 (j) (hj : j ∈ S \ H) : (C j).card ≤ 4 := deg _ (mem_sdiff.mp hj).1
    have ds (j) (hj : j ∈ S) : (K j).card ≤ 4 := (card_le_card (erase_subset _ _)).trans (deg _ hj)
    have ss (j) (hj : j ∈ S) : K j ⊆ B := erase_subset_erase z (sub j hj)
    let F := value S (fun i => (K i).card)
    let G := value (S \ H) (fun i => (C i).card)
    let V := value S (fun i => (C i).card)
    have rate (y : ℝ) (hy : 0 ≤ y) (hi : y ≤ 1) :
        y*F+(1-y)*((1-y^H.card)*y+y^H.card*G) ≤ V := by
      have ok := (condorcet_four_scan_prices S (fun i => (C i).card) size deg).2 H hs (nonempty_iff_ne_empty.mpr empty)
        (fun i hh => card_pos.mpr ⟨z,hit i hh⟩) y hy hi
      have e : F = value S (fun i => if i ∈ H then (C i).card-1 else (C i).card) := by
        unfold F value
        congr 3
        apply sum_congr rfl
        intro i h
        dsimp only [K]
        by_cases q : z ∈ C i
        · rw [if_pos (show i ∈ H from mem_filter.mpr ⟨h,q⟩),card_erase_of_mem q]
        · rw [if_neg (show i ∉ H from fun f => q (hit i f)),erase_eq_of_notMem q]
      rw [e]
      exact ok
    rw [← inc]
    apply combine P hn l H.card B.card F G V _ (condorcet_four_scan_prices _ _ size ds).1.1 (condorcet_four_scan_prices _ _ s2 d2).1.1 rate
    · intro i h
      apply (small_case P hn U S a C z hz act l (fun u => (pivot u).1.1) i h).trans
      exact add_le_add_left (ih B fewer (w i) S K size ds live' sz' ss) _
    · intro i h
      apply (large_case P hn U S H a C z hz act sub hit l
        (fun u => (pivot u).1.1) (fun u => (pivot u).1.2) (fun u => (pivot u).2) i h).trans
      have t : 0 ≤ 1-(ticks P.t l:ℝ)/N := sub_nonneg.mpr
        ((div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast cap P.t l))
      gcongr
      exact ih B fewer (w i) (S \ H) C s2 d2 live' sz' away
    · exact fun i => amount_cap P hn B (w i) S C

lemma resample (hn : 0 < N) (U : Finset X) (g : Marks X N → Marks X N → ℝ)
    (outside : ∀ u v w, (∀ x ∉ U, u x = v x) → g u w = g v w)
    (inside : ∀ u v w, (∀ x ∈ U, u x = v x) → g w u = g w v) :
    mean (fun u => g u u) = mean (fun u => mean (g u)) := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have h : (Fintype.card (Marks X N):ℝ) ≠ 0 := by positivity
  simp only [mean,← sum_div]
  rw [← condorcet_pruned_resampling U g outside inside,mul_div_cancel_left₀ _ h]

lemma twice (hn : 0 < N) (S : Finset X) (C : X → Finset X)
    (size : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (live : ∀ i ∈ S, ∀ j ∈ C i, j ∉ P.muted) :
    mean (fun u => mean (loss P.t S C (P.A u))) ≤ 0.5163655*N + 832 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let U := S.biUnion C
  have sz : U.card ≤ 16 := (card_biUnion_le_card_mul S C 4 deg).trans (by omega)
  have sub (i) (hi : i ∈ S) : C i ⊆ U := fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
  have run (j) (hj : j ∈ U) : j ∉ P.muted := by
    obtain ⟨i,hi,t⟩ := mem_biUnion.mp hj
    exact live i hi j t
  let g := fun a => amount P U a S C
  have out (u v w : Marks X N) (e : ∀ x ∉ U, u x = v x) : g u w = g v w := by
    have eq : pin U u w = pin U v w := by
      funext x; by_cases hx : x ∈ U <;> simp [pin,hx,e]
    unfold g amount; rw [eq]
  have ins (u v w : Marks X N) (e : ∀ x ∈ U, u x = v x) : g w u = g w v := by
    have eq : pin U w u = pin U w v := by
      funext x; by_cases hx : x ∈ U <;> simp [pin,hx,e]
    unfold g amount; rw [eq]
  have id (u : Marks X N) : mean (loss P.t S C (P.A u)) = g u u := by
    have eq : pin U u u = u := by funext x; simp [pin]
    unfold g amount; rw [eq]
  simp_rw [id]
  rw [resample hn U g out ins]
  apply (avg_le (fun a => cost_mean P hn U a S C size deg run sz sub)).trans
  rw [avconst]
  have sm : (U.card:ℝ) ≤ 16 := by exact_mod_cast sz
  linarith only [sm,mul_le_mul_of_nonneg_right (condorcet_four_scan_prices S _ size deg).1.2
    (Nat.cast_nonneg (α:=ℝ) N)]

end ScanBound

open ScanBound Finset

theorem condorcet_four_adaptive_graph
    {X : Type} [Fintype X] [DecidableEq X] {b N : ℕ} (hn : 0 < N) (hb : 0 < b)
    (t : Fin N → ℕ) (lo : ∀ i, 0 < t i)
    (sep : ∀ i j, i < j → 8*t i + 8*b < t j)
    (ch : X → Finset X) (deg : ∀ x, (ch x).card ≤ 4)
    (dag : ∀ W : Finset X, W.Nonempty → ∃ z ∈ W, ∀ x ∈ W, z ∉ ch x)
    (H : Finset X) :
    ∃ A : (X → Fin N) → X → ℕ,
      (∀ u x, A u x = if x ∈ H then 0 else
        let m := (ch x).sup (A u)
        let z := min m (2*t (u x)-m)
        min (4*b*b) (z+8*b-z/b)) ∧
      ∀ Q : Finset X, Q.card ≤ 4 →
        (∑ u, (N - ((univ.filter (fun i => Q.sup (A u) < t i)).card:ℝ))) ≤
          (Fintype.card (X → Fin N):ℝ)*(0.5163655*N+856) := by
  classical
  obtain ⟨A,step,blind,prune⟩ := condorcet_four_silenced_scores ch dag hb t
  let U := X → Fin N
  let V : ℝ := Fintype.card U
  let T (z : ℕ) := (univ.filter (fun i => z < t i)).card
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have vpos : 0 < V := by unfold V U; positivity
  refine ⟨A H,step H,fun Q size => ?_⟩
  let S := H
  let J (x : X) := if x ∈ S then (∅ : Finset X) else ch x
  let m (u : U) (x : X) := (J x).sup (A (S ∪ Q) u)
  let B (u : U) (x : X) := if x ∈ S then 0 else
      let w := (ch x).sup (A (S ∪ Q) u)
      let z := min w (2*t (u x)-w)
      min (4*b*b) (z+8*b-z/b)
  have out (u v : U) (h : ∀ x ∉ Q, u x = v x) : m u = m v := by
    have e := blind (S ∪ Q) u v (fun x hx => h x (fun a => hx (mem_union_right _ a)))
    unfold m
    rw [e]
  have free (u : U) (x) (hx : x ∈ Q) (i) : m (Function.update u x i) x = m u x := by
    have eq := out (Function.update u x i) u (fun y hy =>
      Function.update_of_ne (show y ≠ x from fun e => hy (e.symm ▸ hx)) _ _)
    exact congrFun eq x
  have pruned (u : U) : Q.sup (A S u) ≤ 4*Q.sup (B u) ∧ Q.sup (B u) ≤ 2*Q.sup (A S u) := by
    exact ⟨(prune S Q u).1.trans (Nat.mul_le_mul_right _ size),(prune S Q u).2⟩
  have pass (u : U) (safe : ∀ x ∈ Q, ¬(t (u x) ≤ m u x ∧ m u x ≤ 2*t (u x))) :
      Nat.dist (Q.sup (B u)) (Q.sup fun x => if m u x < t (u x) then m u x else 0) ≤ 8*b := by
    apply FoldDAG.close
    intro x hx
    have s := safe x hx
    by_cases h : x ∈ S
    · simp [B,m,J,h,Nat.dist]
    have e : B u x =
        let w := m u x
        let z := min w (2*t (u x)-w)
        min (4*b*b) (z+8*b-z/b) := by simp [B,m,J,h]
    rw [e]
    dsimp only
    by_cases f : m u x < t (u x)
    · rw [if_pos f,min_eq_left (show m u x ≤ 2*t (u x)-m u x by omega)]
      have a := Nat.div_le_self (m u x) b
      have hhi : m u x ≤ 4*b*b := by
        have := step (S ∪ Q) u
        unfold m
        refine Finset.sup_le fun y _ => ?_
        rw [this y]
        split
        · exact Nat.zero_le _
        · exact min_le_left _ _
      have small := Nat.div_le_of_le_mul (show m u x ≤ b*(4*b) by rw [mul_comm b];exact hhi)
      have le : m u x ≤ min (4*b*b) (m u x+8*b-m u x/b) := le_min hhi (by omega)
      rw [Nat.dist_eq_sub_of_le_right le]
      exact Nat.sub_le_iff_le_add.mpr ((min_le_right _ _).trans ((Nat.sub_le _ _).trans (le_of_eq (Nat.add_comm _ _))))
    · rw [if_neg f,show 2*t (u x)-m u x = 0 by omega,_root_.min_zero,Nat.zero_div]
      unfold Nat.dist
      omega
  let p := fun k : ℕ => (N:ℝ)-k
  have lip (i) (_ : i < N) : |p (i+1)-p i| ≤ 4 := by unfold p; push_cast; rw [abs_le]; constructor <;> linarith
  have app := condorcet_four_clock_comparison Q size t sep T (fun _ => rfl)
    p lip m free (fun u => Q.sup (A S u)) (fun u => Q.sup (B u)) pruned pass
  apply app.trans
  let P : Data X N := ⟨b,hb,t,lo,sep,ch,dag,S ∪ Q,A (S ∪ Q),step (S ∪ Q)⟩
  let C := fun i => J i \ (S ∪ Q)
  have sz (i) (_ : i ∈ Q) : (C i).card ≤ 4 := by
    apply (card_le_card sdiff_subset).trans
    unfold J
    split
    · simp
    exact deg _
  have active (i) (_ : i ∈ Q) (j) (hj : j ∈ C i) : j ∉ P.muted := (mem_sdiff.mp hj).2
  have reduce (u : U) (i : X) : (C i).sup (A (S ∪ Q) u) = m u i := by
    apply le_antisymm (Finset.sup_mono sdiff_subset)
    apply Finset.sup_le
    intro j hj
    by_cases h : j ∈ S ∪ Q
    · rw [step _ u j,if_pos h]
      exact Nat.zero_le _
    exact Finset.le_sup (mem_sdiff.mpr ⟨hj,h⟩)
  let g := fun (u v : U) => loss t Q C (A (S ∪ Q) u) v
  have h1 (u v w : U) (e : ∀ x ∉ Q, u x = v x) : g u w = g v w := by
    unfold g
    rw [blind (S ∪ Q) u v (fun x hx => e x (fun a => hx (mem_union_right _ a)))]
  have h2 (u v w : U) (e : ∀ x ∈ Q, u x = v x) : g w u = g w v := by
    unfold g loss pay
    congr 3
    exact Finset.sup_congr rfl (fun i hi => by rw [e i hi])
  have h3 : mean (fun u => g u u) ≤ 0.5163655*N + 832 := by
    rw [resample hn Q g h1 h2]
    exact twice P hn Q C size sz active
  have id (u : U) : p (T (Q.sup fun x => if m u x < t (u x) then m u x else 0)) = g u u := by
    unfold p g loss pay
    simp_rw [reduce]
    rfl
  simp_rw [id]
  have e := (div_le_iff₀ vpos).mp h3
  change (∑ u, g u u) + 24*V ≤ V*(0.5163655*N+856)
  linarith only [e]
