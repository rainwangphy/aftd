import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetPlannedEchoBound
import AFTD.Kb.GameTheoryEconomics.CondorcetDimensionGtFourOfEchoBound
import AFTD.Kb.GameTheoryEconomics.CondorcetFourOppositionOfRankCalibration
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinningSet
import AFTD.Kb.GameTheoryEconomics.CondorcetEchoBound
import AFTD.Kb.GameTheoryEconomics.CondorcetRankForcedCone
import AFTD.Kb.GameTheoryEconomics.CondorcetRankLocalRadius
import AFTD.Kb.GameTheoryEconomics.CondorcetRankStrictRefinement

/-!
# condorcet_dimension_gt_four_of_planned_echo

Topic: social_choice   Node: aa619048d46b

Provenance: helper lemma. IN-2762, OP-4157. Generalises condorcet_echo_bound: the numbers of marks may be any function of the estimated law. See state/campaigns/condorcet_four_tools/damped_echo.md.

Let N, n, c, l be natural numbers with c>0 and n·c<N, let δ>0 and β>1/2, and let Q, T assign to every real function f on ℕ two threshold sequences satisfying EchoRank.Valid N n (Q f) (T f). If condorcet_planned_echo_bound N n c l Q T δ β holds, then there is an election with at least one voter, given by permutations P : Fin v → Equiv.Perm (Fin m), in which no set of at most four candidates is a Condorcet winning set.
-/

open Finset
namespace PlannedEcho
open RankMenu RankForcing EchoRank
open scoped Classical

variable {N n c : ℕ} {Q T : (ℕ → ℝ) → ℕ → ℕ}

noncomputable def chooser (V : ∀ f, Valid N n (Q f) (T f)) : Selector (Colour N n) N :=
  fun _ _ _ F => pack _ _ (V (freq F))

variable {X : Type} [Fintype X] [DecidableEq X]

lemma credited (hc : 0 < c) (hN : n*c < N) {q t : ℕ → ℕ} (V : Valid N n q t)
    (P : System X (Fin N) (n+1) (1-1/(N:ℝ))) (x : X)
    (m : matchesAt (rules N n c hc hN) P x (pack q t V))
    (u : X → Fin N) (y : ℕ) (hy : y < n) (top : (P.C x).sup (P.S u) = y)
    (lo : (u x).val < min (t y) (t (y+1))) :
    credit P.C P.A P.S (n+1) u x := by
  have g : P.S u x = act n q t (u x).val y := by
    rw [P.gate,m.1,top]
    exact rank_pack (c:=c) V _ _ hy.le
  have below : ∀ i ∈ P.C x, P.S u i ≤ y := fun i hi => top ▸ Finset.le_sup (f := P.S u) hi
  by_cases a : (u x).val < q (y+1)
  · left
    intro i hi
    refine (below i hi).trans_lt ?_
    have : y+1 ≤ P.S u x := by
      rw [g,act,if_pos a]
      exact (le_level V (by omega) (by omega)).mpr a
    omega
  · right
    have e : P.S u x = y := by
      rw [g,act,if_neg a,if_pos (by omega)]
    rw [e]
    refine ⟨by omega,⟨by omega,?_⟩,below⟩
    rw [m.2 (y+1)]
    have := V.step (y+1) (by omega) (by omega)
    have := V.high (y+1) (by omega)
    have := V.room
    have := V.anti (a:=1) (b:=y+1) le_rfl (by omega) (by omega)
    change u x ∈ pick N _ _ (y+1)
    simp only [pick,mem_filter,mem_univ,true_and,Fin.ofNat]
    rw [dif_pos (by omega)]
    have h1 : q (y+1+1) % (N+1) = q (y+1+1) := Nat.mod_eq_of_lt (by omega)
    have h2 : t (y+1) % (N+1) = t (y+1) := Nat.mod_eq_of_lt (by omega)
    rw [dif_pos (by omega),h1,h2]
    omega

lemma kern_pack (hc : 0 < c) (hN : n*c < N) {q t : ℕ → ℕ} (V : Valid N n q t)
    (P : System X (Fin N) (n+1) (1-1/(N:ℝ))) (v : X)
    (m : matchesAt (rules N n c hc hN) P v (pack q t V)) (a : ℕ) (ha : a ≤ n) (y : ℕ) :
    kern n P.g v a y = rate N (fun z => act n q t z a) y := by
  rw [rate_eq]
  unfold kern
  rw [m.1]
  have : ∀ z : Fin N, min ((rules N n c hc hN).g (pack q t V) z a) n = act n q t z.val a := fun z => by
    have e : (rules N n c hc hN).g (pack q t V) z a = act n q t z.val a := rank_pack (c:=c) V _ _ ha
    rw [e]; exact min_eq_left (act_le ha)
  simp only [this]

theorem adequate_planned (l : ℕ) (δ β : ℝ) (hc : 0 < c) (hN : n*c < N) (hn : n < N)
    (V : ∀ f, Valid N n (Q f) (T f)) (B : condorcet_planned_echo_bound N n c l Q T δ β) :
    adequate (rules N n c hc hN) (chooser V) δ l β := by
  intro X _ _ P x cal rec
  let R := rules N n c hc hN
  let ch := chooser V
  have N0 : 0 < N := (Nat.zero_le n).trans_lt hn
  have np : (0:ℝ) < N := by exact_mod_cast N0
  have : Nonempty (Fin N) := ⟨⟨0,N0⟩⟩
  have p : (0:ℝ) < Fintype.card (X → Fin N) := by exact_mod_cast Fintype.card_pos
  let age : X → ℕ := fun v => Nat.findGreatest (fun a => recent R ch δ P a v) l
  have ager (v : X) : recent R ch δ P (age v) v :=
    Nat.findGreatest_spec (P := fun a => recent R ch δ P a v) (Nat.zero_le l) trivial
  have key := B X P.C P.height age (kern n P.g) P.dag P.degree
    (fun v m hm => ⟨fun y => kern_nonneg _ _ _ _,
      kern_sum N0 _ v m⟩)
    (by
      intro v i hi
      by_contra h
      push Not at h
      have r1 : recent R ch δ P (age i+1+1) v := recent_mono R ch δ P v h (ager v)
      have : age i + 1 ≤ age i := Nat.le_findGreatest
        (by have : age v ≤ l := Nat.findGreatest_le _; omega) (r1.2 i hi)
      omega)
    (by
      intro v hv
      obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
      have r1 := ager v
      rw [ha] at r1
      rcases r1.1 with b|⟨ne,pred,close,mt⟩
      · exact Or.inl fun m _ y _ => kern_seed hc hN P v b m y
      · refine Or.inr ⟨ne,freq pred,fun y => ?_,fun m hm y _ => kern_pack hc hN (V _) P v mt m hm y⟩
        rw [law_eq N0]
        exact freq_near _ _ _ N0 close y)
    (P.C x)
  obtain ⟨ne,pred,close,mt⟩ := cal
  let M := fun u : X → Fin N => (P.C x).sup (P.S u)
  have lawM : law n P.C (kern n P.g) (P.C x) = freq M := funext fun y => law_eq N0 P _ y
  have key := key ne (P.degree x) (fun i hi => Nat.le_findGreatest le_rfl (rec.2 i hi)) (freq pred)
    (fun y => by rw [lawM]; exact freq_near _ _ _ N0 close y)
  rw [lawM] at key
  have inv : ∀ u z, M (Function.update u x z) = M u := fun u z =>
    Finset.sup_congr rfl fun i hi =>
      EchoRank.untouched (n:=n) P x u z (P.height i+1) i (Nat.lt_succ_self _) (P.dag x i hi)
  have W0 := V (freq pred)
  let t := fun y => min (T (freq pred) y) (T (freq pred) (y+1))
  let W := fun y => univ.filter fun u : X → Fin N => M u = y ∧ (u x).val < t y
  have cardW (y : ℕ) (hy : y ∈ range n) : ((W y).card:ℝ) =
      freq M y * (t y:ℝ)/N * Fintype.card (X → Fin N) := by
    have hy := mem_range.mp hy
    have := split_mark M x inv y (t y) ((min_le_left _ _).trans (W0.high y hy.le))
    have : (N:ℝ)*(W y).card = t y * (univ.filter fun u : X → Fin N => M u = y).card := by exact_mod_cast this
    unfold freq
    field_simp
    linarith
  have disj : ((range n).biUnion W).card = ∑ y ∈ range n, (W y).card := by
    apply card_biUnion
    intro a _ b _ h
    exact disjoint_left.mpr fun u h1 h2 => h ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have sub : (range n).biUnion W ⊆ univ.filter fun u : X → Fin N => credit P.C P.A P.S (n+1) u x := by
    intro u hu
    obtain ⟨y,hy,hw⟩ := mem_biUnion.mp hu
    obtain ⟨h1,h2⟩ := (mem_filter.mp hw).2
    rw [mem_filter]
    exact ⟨mem_univ _,credited hc hN W0 P x mt u y (mem_range.mp hy) h1 h2⟩
  have cs : ((univ.filter fun u : X → Fin N => credit P.C P.A P.S (n+1) u x).card:ℝ) ≥
      ∑ y ∈ range n, ((W y).card:ℝ) := by
    rw [← Nat.cast_sum,← disj]
    exact_mod_cast card_le_card sub
  rw [sum_congr rfl cardW,← sum_mul] at cs
  exact (mul_le_mul_of_nonneg_right key p.le).trans cs

end PlannedEcho

theorem condorcet_dimension_gt_four_of_planned_echo (N n c l : ℕ) (Q T : (ℕ → ℝ) → ℕ → ℕ)
    (δ β : ℝ) (hc : 0 < c) (hN : n*c < N) (hδ : 0 < δ) (hβ : 1/2 < β)
    (V : ∀ f, EchoRank.Valid N n (Q f) (T f))
    (B : condorcet_planned_echo_bound N n c l Q T δ β) :
    ∃ (v m : ℕ) (P : Fin v → Equiv.Perm (Fin m)), 0 < v ∧
      ∀ S : Finset (Fin m), S.card ≤ 4 → ¬ is_condorcet_winning_set P S := by
  classical
  have hn : n < N := lt_of_le_of_lt (Nat.le_mul_of_pos_right n hc) hN
  have N0 : 0 < N := (Nat.zero_le n).trans_lt hn
  have np : (0:ℝ) < N := by exact_mod_cast N0
  let gap := β-1/2
  have gp : 0 < gap := by unfold gap; linarith
  let ε := min (δ/4) (gap/10)
  have ep : 0 < ε := lt_min (by positivity) (by positivity)
  have e1 : ε ≤ gap/10 := min_le_right _ _
  have e2 : 4*ε ≤ δ := by have : ε ≤ δ/4 := min_le_left _ _; linarith
  have B' : condorcet_planned_echo_bound N n c l Q T (4*ε) β := by
    intro V _ _ C height age κ a1 a2 a3 a4 a5 S s0 s4 sl f hf
    refine B V C height age κ a1 a2 a3 a4 (fun v hv => ?_) S s0 s4 sl f (fun y => (hf y).trans e2)
    rcases a5 v hv with h|⟨h,g,hg,k⟩
    · exact Or.inl h
    · exact Or.inr ⟨h,g,fun y => (hg y).trans e2,k⟩
  obtain ⟨k,hk⟩ := exists_nat_gt (1/gap)
  have kp : (0:ℝ) < k := (by positivity : (0:ℝ) < 1/gap).trans hk
  have k0 : 0 < k := by exact_mod_cast kp
  have kg : 1 < k*gap := by rwa [div_lt_iff₀ gp] at hk
  have r0 : (0:ℝ) ≤ 1-1/N := by
    have : (1:ℝ)/N ≤ 1 := by rw [div_le_one np]; exact_mod_cast N0
    linarith
  have r1 : (1:ℝ)-1/N < 1 := by
    have : (0:ℝ) < 1/N := by positivity
    linarith
  have mar : 1/2 + gap/2 ≤ β-5*ε := by
    have : β = 1/2+gap := by unfold gap; ring
    linarith
  obtain ⟨v,m,P,hv,h⟩ := condorcet_four_opposition_of_rank_calibration k (2*k) l N (n+1)
    k0 (by omega) N0 (1-1/(N:ℝ)) ε β r0 r1 ep (EchoRank.rules N n c hc hN)
    (PlannedEcho.chooser V) (PlannedEcho.adequate_planned l (4*ε) β hc hN hn V B')
    (by
      push_cast
      have := mul_le_mul_of_nonneg_left mar (by positivity : (0:ℝ) ≤ 2*k)
      nlinarith)
  refine ⟨v,m,P,hv,fun S hS w => ?_⟩
  obtain ⟨x,xs,hx⟩ := h S hS
  have a := w x xs
  have b := Nat.le_of_mul_le_mul_left (hx.trans_eq (by rw [mul_comm 2 k,mul_assoc])) k0
  refine absurd a (not_lt.mpr ?_)
  refine b.trans (le_of_eq ?_)
  congr!
