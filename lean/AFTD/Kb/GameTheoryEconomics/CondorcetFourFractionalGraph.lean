import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFractionalStep
import AFTD.Kb.GameTheoryEconomics.CondorcetFourAdaptiveGraph
import AFTD.Kb.GameTheoryEconomics.CondorcetFourSilencedScores
import AFTD.Kb.GameTheoryEconomics.CondorcetFourClockComparison
import AFTD.Kb.GameTheoryEconomics.CondorcetPrunedResampling
import AFTD.Kb.GameTheoryEconomics.CondorcetFourFractionalPrices

/-!
# condorcet_four_fractional_graph

Topic: social_choice   Node: 4ca6bd198c04

Provenance: helper lemma. OP-4157, IN-2704. Independent extension of the adaptive scan by interpolation of slot prices with simultaneous roles at three levels. Experiments 76947, 76955 and 76962. See state/campaigns/condorcet_four_tools/fractional_scan.md and the AFTD tool condorcet_fractional_scan.

For any finite acyclic directed graph of outdegree at most four with any muted set and positive integers b and N, let N positive cutoffs each exceed eight times the previous one plus 8b. There are scores for every assignment of marks, zero on muted vertices, folding the largest child score m at the current cutoff t via z = min(m, 2t − m) with natural subtraction, followed by min(4b², z+8b−floor(z/b)) everywhere else. Under uniform independent marks, for every query of at most four vertices the expected number of cutoffs at or below its maximum score is at most .514764 N + 64024.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset ScanBound Fractional Third
namespace LinkedScan
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} (P : Data X N)
lemma key (r : X → ℕ) (U : Finset X) (J : X → ℕ) (pos : U.Nonempty) (sz : U.card ≤ 80) :
    ∃ z ∈ U, (∀ i ∈ U, J z ≤ J i + 240) ∧
      ∀ i ∈ U, r i < r z → J z+3 ≤ J i := by
  let B (i) := U.filter (fun j => r j < r i)
  obtain ⟨z,hz,best⟩ := U.exists_min_image (fun i => J i + 3*(B i).card) pos
  refine ⟨z,hz,fun i hi => ?_, fun i hi h => ?_⟩
  · have s : (B i).card ≤ 80 := (card_le_card (filter_subset _ U)).trans sz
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
    (pos : U.Nonempty) (sz : U.card ≤ 80) :
    ∃ z ∈ U, ∃ l : ℕ, ∀ u : Marks X N,
      let B := P.A (pin U a u)
      (l ≤ (P.ch z).sup B ∧ (P.ch z).sup B ≤ 2*l) ∧
      (∀ i ∈ U, ticks P.t l ≤ ticks P.t (B i) + 242) ∧
      (∀ i ∈ U, i ∈ P.ch z → B i < l ∨ l = 0) := by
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
  refine ⟨z,hz,l,fun u => ⟨?_,?_,?_⟩⟩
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
        exact FoldDAG.tame P.hb _ h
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
  · intro i hi ch
    have hh := earlier i hi (down z i ch)
    have t2 := tick_close P.sep (m:=A i) (n:=A i+8*P.b) (by omega)
    have upper : A i + 8*P.b ≤ A z/4 := by
      by_contra! fail
      have t := tick_close P.sep (m:=A i + 8*P.b) (n:=A z) (by omega)
      omega
    have := score i u
    unfold l; omega

lemma pass_bound (S H : Finset X) (C : X → Finset X) (B : X → ℕ)
    (l : ℕ) (low : ∀ i ∈ H, l ≤ (C i).sup B)
    (near : ∀ i ∈ S, ∀ j ∈ C i, ticks P.t l ≤ ticks P.t (B j) + 242)
    (hn : 0 < N) :
    let y : ℝ := 1 - (ticks P.t l:ℝ)/N
    mean (loss P.t S C B) ≤ (1-y^H.card)*(y*N) +
      y^H.card*mean (loss P.t (S \ H) C B) + 242 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let R := univ.filter (fun i => l < P.t i)
  let f := loss P.t (S \ H) C B
  let w : ℝ := (N:ℝ) - ticks P.t l
  let g := fun v : Marks X N => if ∀ x ∈ H, v x ∉ R then f v else w
  have h (v : Marks X N) : loss P.t S C B v ≤ g v + 242 := by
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
      have e : ticks P.t l ≤ ticks P.t (pay P.t S C B v) + 242 := by
        apply sup_bound
        intro i hi
        split
        · exact sup_bound _ _ _ _ _ (near i hi)
        · exact (rev P.t (Nat.zero_le l)).trans (Nat.le_add_right _ _)
      have a : (ticks P.t l:ℝ) ≤ ticks P.t (pay P.t S C B v) + 242 := by exact_mod_cast e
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
lemma large_case (hn : 0 < N) (U S H : Finset X) (a : Marks X N) (C : X → Finset X)
    (z : X) (hz : z ∈ U) (act : z ∉ P.muted)
    (sub : ∀ i ∈ S, C i ⊆ U)
    (hit : ∀ i ∈ H, z ∈ C i)
    (l : ℕ) (low : ∀ u, l ≤ (P.ch z).sup (P.A (pin U a u)))
    (high : ∀ u, (P.ch z).sup (P.A (pin U a u)) ≤ 2*l)
    (near : ∀ u i, i ∈ U → ticks P.t l ≤ ticks P.t (P.A (pin U a u) i)+242)
    (i : Fin N) (big : 2*l < P.t i) :
    let y := 1 - (ticks P.t l:ℝ)/N
    mean (amount P (U.erase z) (Function.update a z i) S C) ≤
      (1-y^H.card)*(y*N)+y^H.card*mean (amount P (U.erase z) (Function.update a z i) (S \ H) C)+242 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  intro y
  let f := amount P (U.erase z) (Function.update a z i) (S \ H) C
  have e (u) : amount P (U.erase z) (Function.update a z i) S C u ≤
      (1-y^H.card)*(y*N)+y^H.card*f u+242 := by
    unfold f
    rw [← restrict P U a _ _ z hz,← restrict P U a _ _ z hz]
    let b := pin U a (Function.update u z i)
    have d : l ≤ P.A b z := pass P b z act l (low _) (high _)
      (by simpa [b,pin,hz] using big)
    exact LinkedScan.pass_bound P S H C (P.A b) l
      (fun j hj => d.trans (le_sup (hit _ hj)))
      (fun j hj k hk => near _ k (sub j hj hk)) hn
  apply (avg_le e).trans
  rw [avadd,avadd,avconst,avconst,avmul]

noncomputable def clock (l : ℕ) := (ticks P.t l:ℝ)/N
noncomputable def slack (N : ℕ) := 500/(N:ℝ)

def ready (U : Finset X) (a : Marks X N) (j : X) (v : ℝ) :=
  ∀ u : Marks X N, Third.q (clock P ((P.ch j).sup (P.A (pin U a u)))) ≤ v+slack N
def cold (U : Finset X) (a : Marks X N) (j : X) (v : ℝ) :=
  Fractional.rate (P.ch j ∩ U).card ≤ v ∧
    ∀ u, ∀ k ∈ P.ch j, k ∉ U → P.A (pin U a u) k ≤ 8*P.b
def good (U : Finset X) (a : Marks X N) (j : X) (v : ℝ) :=
  ready P U a j v ∨ cold P U a j v

lemma pin_reset (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U)
    (i : Fin N) (u : Marks X N) :
    pin (U.erase z) (Function.update a z i) u = pin U a (Function.update u z i) := by
  funext j
  by_cases h : j=z
  · subst j; simp [pin,hz]
  simp [pin,h]

lemma rem (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U) (i : Fin N)
    (j : X) (v : ℝ) (h : ready P U a j v) :
    good P (U.erase z) (Function.update a z i) j v := by
  left
  intro u
  rw [pin_reset U a z hz]
  exact h _

lemma zero (hn : 0 < N) (l : ℕ) (h : l ≤ 8*P.b) : 2*(1-clock P l) ≤ slack N := by
  have pos : (0:ℝ) < N := by positivity
  have near : N ≤ ticks P.t l + 1 := by
    have r : ticks P.t 0 = N := by simp [ticks,P.lo]
    have a := tick_close P.sep (m:=0) (n:=l) (by omega)
    omega
  have e : (N:ℝ) ≤ ticks P.t l + 1 := by exact_mod_cast near
  unfold clock slack
  field_simp
  linarith

lemma enough (hn : 0 < N) (U : Finset X) (a : Marks X N) (z : X)
    (l : ℕ) (v : ℝ) (h : good P U a z v)
    (low : l ≤ (P.ch z).sup (P.A (pin U a a)))
    (before : ∀ i ∈ U, i ∈ P.ch z → P.A (pin U a a) i < l ∨ l = 0) :
    Third.q (clock P l) ≤ v+slack N ∨ 2*(1-clock P l) ≤ slack N := by
  rcases h with h|h
  · left
    have e : clock P ((P.ch z).sup (P.A (pin U a a))) ≤ clock P l := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast rev P.t low
    have t := qLip (clock P l) (clock P ((P.ch z).sup (P.A (pin U a a)))) 0 (by norm_num) (by simpa using e)
    simpa using t.trans (add_le_add_left (h a) _)
  right
  apply zero P hn
  by_contra! ht
  have s : (P.ch z).sup (P.A (pin U a a)) ≤ l-1 := by
    apply Finset.sup_le
    intro i hi
    by_cases g : i ∈ U
    · have := before i g hi; omega
    have := h.2 a i hi g; omega
  omega

lemma warm (hn : 0 < N) (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U)
    (l : ℕ) (frontier : ∀ u i, i ∈ U → ticks P.t l ≤ ticks P.t (P.A (pin U a u) i)+242)
    (j : X) (v : ℝ) (h : cold P U a j v) (i : Fin N) :
    good P (U.erase z) (Function.update a z i) j (max v (Third.q (clock P l))) := by
  have pos : (0:ℝ) < N := by positivity
  left
  intro u
  rw [pin_reset U a z hz]
  let b := pin U a (Function.update u z i)
  let m := (P.ch j).sup (P.A b)
  have le : ticks P.t l ≤ ticks P.t m + 242 := by
    apply sup_bound
    intro k hk
    by_cases act : k ∈ U
    · exact frontier _ _ act
    have sm : P.A b k ≤ 8*P.b := h.2 _ k hk act
    have t := tick_close P.sep (m:=l) (n:=P.A b k) (by omega)
    omega
  have e : (ticks P.t l:ℝ) ≤ ticks P.t m + 242 := by exact_mod_cast le
  have t : clock P l ≤ clock P m + 242/(N:ℝ) := by
    unfold clock
    rw [← add_div]
    exact div_le_div_of_nonneg_right e pos.le
  apply (qLip _ _ _ (by positivity) t).trans
  apply add_le_add (le_max_right _ _)
  unfold slack
  field_simp
  norm_num

lemma stable (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U)
    (j : X) (v : ℝ) (h : cold P U a j v) (i : Fin N) (off : z ∉ P.ch j) :
    good P (U.erase z) (Function.update a z i) j v := by
  right
  have eq : P.ch j ∩ U.erase z = P.ch j ∩ U := by ext; simp; grind
  refine ⟨by rw [eq]; exact h.1,?_⟩
  intro u k hk ne
  rw [pin_reset U a z hz]
  have q : k ≠ z := by rintro rfl; contradiction
  exact h.2 _ k hk (fun g => ne (mem_erase.mpr ⟨q,g⟩))

lemma lower (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U) (act : z ∉ P.muted)
    (l : ℕ) (low : ∀ u, l ≤ (P.ch z).sup (P.A (pin U a u)))
    (j : X) (v : ℝ) (h : cold P U a j v) (i : Fin N) (small : 2*P.t i ≤ l) :
    good P (U.erase z) (Function.update a z i) j (Fractional.rate (P.ch j ∩ U.erase z).card) := by
  right
  refine ⟨le_rfl,?_⟩
  intro u k hk ne
  rw [pin_reset U a z hz]
  by_cases e : k=z
  · subst k
    apply fail P _ z act l (low _)
    simpa [pin,hz] using small
  exact h.2 _ k hk (fun g => ne (mem_erase.mpr ⟨e,g⟩))

lemma clock_ok (hn : 0 < N) (l : ℕ) : 0 ≤ clock P l ∧ clock P l ≤ 1 := by
  unfold clock
  exact ⟨by positivity,(div_le_one (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast cap P.t l)⟩

lemma move (hn : 0 < N) (U : Finset X) (a : Marks X N) (z : X) (hz : z ∈ U) (act : z ∉ P.muted)
    (l : ℕ) (low : ∀ u, l ≤ (P.ch z).sup (P.A (pin U a u)))
    (frontier : ∀ u i, i ∈ U → ticks P.t l ≤ ticks P.t (P.A (pin U a u) i)+242)
    (s : ℕ) (small : s ≤ 4) (j : X) (deg : (P.ch j).card ≤ 4) (v : ℝ)
    (ok : 0 ≤ v ∧ v ≤ 1) :
    let y := 1-clock P l
    ∃ b c : ℝ, (0 ≤ b ∧ b ≤ 1) ∧ (0 ≤ c ∧ c ≤ 1) ∧
      (b ≤ v ∧ v ≤ c ∧ (1-y)*y^s*ratio s*(c-v) ≤ y*(v-b)) ∧
      (good P U a j v → ∀ i, 2*P.t i ≤ l → good P (U.erase z) (Function.update a z i) j b) ∧
      (good P U a j v → ∀ i, 2*l < P.t i → good P (U.erase z) (Function.update a z i) j c) := by
  intro y
  by_cases trigger : cold P U a j v ∧ z ∈ P.ch j
  · obtain ⟨h,ch⟩ := trigger
    let k := (P.ch j ∩ U.erase z).card
    have eq : k+1 = (P.ch j ∩ U).card := by
      unfold k
      rw [show P.ch j ∩ U.erase z = (P.ch j ∩ U).erase z by ext; simp; tauto]
      exact card_erase_add_one (mem_inter.mpr ⟨ch,hz⟩)
    have d : (P.ch j ∩ U).card ≤ 4 := (card_le_card inter_subset_left).trans deg
    have ra : Fractional.rate (k+1) ≤ v := by rw [eq]; exact h.1
    have rb := stepOK k
    have t := clock_ok P hn l
    have hy : 0 ≤ y := sub_nonneg.mpr t.2
    have hi : y ≤ 1 := sub_le_self _ t.1
    have pq := qOK t.2
    refine ⟨Fractional.rate k,max v (Third.q (clock P l)),⟨(rateOK k).1,by linarith [(rateOK k).2]⟩,
      ⟨ok.1.trans (le_max_left _ _),max_le ok.2 pq.2⟩,⟨rb.trans ra,le_max_left _ _,?_⟩,
      fun _ i g => lower P U a z hz act l low j v h i g,
      fun _ i _ => warm P hn U a z hz l frontier j v h i⟩
    have q := role hy hi s small k (by omega)
    rw [show 1-y = clock P l from sub_sub_cancel _ _] at q ⊢
    have rpos : 0 ≤ ratio s := by unfold ratio; split <;> positivity
    apply le_trans _ (q.trans (mul_le_mul_of_nonneg_left (show Fractional.rate (k+1)-Fractional.rate k ≤ v-Fractional.rate k by linarith) hy))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg t.1 (pow_nonneg hy _)) rpos)
    have r := le_max_left (Fractional.rate (k+1)) (Third.q (clock P l))
    have t2 := le_max_right (Fractional.rate (k+1)) (Third.q (clock P l))
    rw [sub_le_iff_le_add]
    apply max_le <;> linarith only [ra,r,t2]
  have stay (hh : good P U a j v) (i) : good P (U.erase z) (Function.update a z i) j v := by
    rcases hh with hh|hh
    · exact rem P U a z hz i _ _ hh
    exact stable P U a z hz j v hh i (fun e => trigger ⟨hh,e⟩)
  exact ⟨v,v,ok,ok,⟨le_rfl,le_rfl,by simp⟩,fun h i _ => stay h i,fun h i _ => stay h i⟩

lemma combine (hn : 0 < N) (l : ℕ) (s L : ℕ) (F G V : ℝ) (f : Fin N → ℝ)
    (pf : 0 ≤ F) (pg : 0 ≤ G)
    (price : let y := 1-clock P l
      y*F+(1-y)*((1-y^s)*y+y^s*G) ≤ V + slack N)
    (short : ∀ i, 2*P.t i ≤ l → f i ≤ F*N+800*L+1)
    (long : ∀ i, 2*l < P.t i →
      let y := 1 - (ticks P.t l:ℝ)/N
      f i ≤ (1-y^s)*(y*N)+y^s*(G*N+800*L)+242)
    (limit : ∀ i, f i ≤ N) :
    mean f ≤ V*N + 800*((L:ℝ)+1) := by
  let y := 1 - (ticks P.t l:ℝ)/N
  have zn : (0:ℝ) < N := by positivity
  have hy : 0 ≤ y := sub_nonneg.mpr ((div_le_one zn).mpr (by exact_mod_cast cap P.t l))
  have hi : y ≤ 1 := sub_le_self _ (by positivity)
  have a := pow_nonneg hy s
  have c : y^s ≤ 1 := pow_le_one₀ hy hi
  have b := sub_nonneg.mpr c
  have e := charge P hn l f (F*N+800*L+1) ((1-y^s)*(y*N)+y^s*(G*N+800*L)+242)
    (by positivity) (by positivity) short long limit
  apply e.trans
  change y*_+(1-y)*_+1 ≤ _
  have cancel : slack N*N = 500 := by unfold slack; field_simp
  unfold clock at price
  dsimp only at price
  try unfold y
  try unfold y at *
  linarith only [cancel,mul_le_mul_of_nonneg_right (price) zn.le,
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hi) b) (Nat.cast_nonneg (α:=ℝ) L),hy]

lemma cost_mean (hn : 0 < N) (dg : ∀ x, (P.ch x).card ≤ 4)
    (U : Finset X) (a : Marks X N) (S : Finset X) (C : X → Finset X)
    (size : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (live : ∀ x ∈ U, x ∉ P.muted) (sz : U.card ≤ 80)
    (sub : ∀ i ∈ S, C i ⊆ U)
    (v : X → ℝ) (ok : unitW U v)
    (safe : ∀ i ∈ S, ∀ j ∈ C i, good P U a j (v j)) :
    mean (amount P U a S C) ≤ Fractional.val U S C v*N + 800*U.card := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  induction U using Finset.strongInductionOn generalizing a S C v with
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
      have := price_nonneg ∅ S C v ok
      positivity
    obtain ⟨z,hz,l,pivot⟩ := LinkedScan.front P hn U a pos sz
    have act := live z hz
    let H := S.filter (fun j => z ∈ C j)
    have hs : H ⊆ S := filter_subset _ _
    have hit (j) (hj : j ∈ H) : z ∈ C j := (mem_filter.mp hj).2
    let B := U.erase z
    let K (j) := (C j).erase z
    have fewer : B ⊂ U := erase_ssubset hz
    have live' : ∀ x ∈ B, x ∉ P.muted := fun x hx => live x (mem_erase.mp hx).2
    have sz' : B.card ≤ 80 := (card_le_card fewer.1).trans sz
    have inc : (B.card:ℝ)+1 = U.card := by exact_mod_cast card_erase_add_one hz
    let w (i) := Function.update a z i
    rw [avreset z _ hn]
    simp_rw [restrict P U a _ _ z hz]
    have away (j) (hj : j ∈ S \ H) : C j ⊆ B := by
      obtain ⟨u,v⟩ := mem_sdiff.mp hj
      intro k hk
      exact mem_erase.mpr ⟨fun e => v (mem_filter.mpr ⟨u,e ▸ hk⟩),sub j u hk⟩
    have s2 := (card_le_card (sdiff_subset (s:=S) (t:=H))).trans size
    have d2 (j) (hj : j ∈ S \ H) : (C j).card ≤ 4 := deg _ (mem_sdiff.mp hj).1
    have ds (j) (hj : j ∈ S) : (K j).card ≤ 4 := (card_le_card (erase_subset _ _)).trans (deg _ hj)
    have ss (j) (hj : j ∈ S) : K j ⊆ B := erase_subset_erase z (sub j hj)
    have ct := clock_ok P hn l
    let y := 1-clock P l
    have hy : 0 ≤ y := sub_nonneg.mpr ct.2
    have hi : y ≤ 1 := sub_le_self _ ct.1
    have sub' : H.card ≤ 4 := (card_le_card hs).trans size
    have e : Third.q (1-y) ≤ v z+slack N ∨ 2*y ≤ slack N ∨ H = ∅ := by
      by_cases em : H = ∅
      · exact Or.inr (Or.inr em)
      obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr em
      have g := safe j (hs hj) z (hit _ hj)
      have r := enough P hn U a z l (v z) g (pivot a).1.1 (pivot a).2.2
      rw [show 1-y = clock P l from sub_sub_cancel _ _]
      exact Or.imp id Or.inl r
    choose! m n step using fun j (hj : j ∈ B) =>
      move P hn U a z hz act l (fun u => (pivot u).1.1) (fun u => (pivot u).2.1)
        H.card sub' j (dg j) (v j) (ok _ (mem_erase.mp hj).2)
    have om : unitW B m := fun j hj => (step j hj).1
    have on_ : unitW B n := fun j hj => (step j hj).2.1
    have ne : z ∉ B := notMem_erase _ _
    have back : insert z B = U := insert_erase hz
    have pr := condorcet_four_fractional_step B S H C z ne rfl size deg m v n y (slack N) hy hi
      (by unfold slack; positivity) om (by rwa [back]) on_ e (fun j hj => (step j hj).2.2.1)
    rw [back] at pr
    rw [← inc]
    apply LinkedScan.combine P hn l H.card B.card (Fractional.val B S K m)
      (Fractional.val B (S \ H) C n) (Fractional.val U S C v) _
      (price_nonneg _ _ _ _ om) (price_nonneg _ _ _ _ on_) pr
    · intro i h
      apply (small_case P hn U S a C z hz act l (fun u => (pivot u).1.1) i h).trans
      apply add_le_add_left _ _
      apply ih B fewer (w i) S K size ds live' sz' ss m om
      intro j hj k hk
      exact (step k (ss j hj hk)).2.2.2.1 (safe j hj k (mem_erase.mp hk).2) i h
    · intro i h
      apply (LinkedScan.large_case P hn U S H a C z hz act sub hit l
        (fun u => (pivot u).1.1) (fun u => (pivot u).1.2) (fun u => (pivot u).2.1) i h).trans
      have t : 0 ≤ 1-(ticks P.t l:ℝ)/N := hy
      gcongr
      apply ih B fewer (w i) (S \ H) C s2 d2 live' sz' away n on_
      intro j hj k hk
      exact (step k (away j hj hk)).2.2.2.2 (safe j (mem_sdiff.mp hj).1 k hk) i h
    · exact fun i => amount_cap P hn B (w i) S C

lemma twice (hn : 0 < N) (S : Finset X) (C : X → Finset X)
    (size : S.card ≤ 4) (deg : ∀ i ∈ S, (C i).card ≤ 4)
    (live : ∀ i ∈ S, ∀ j ∈ C i, j ∉ P.muted)
    (dg : ∀ x, (P.ch x).card ≤ 4) :
    mean (fun u => mean (loss P.t S C (P.A u))) ≤ 0.514764*N + 64000 := by
  haveI : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  let J := S.biUnion C
  let K (j) := P.ch j \ P.muted
  let U := J ∪ J.biUnion K
  have sj : J.card ≤ 16 := (card_biUnion_le_card_mul S C 4 deg).trans (by omega)
  have ks (j) (_ : j ∈ J) : (K j).card ≤ 4 := (card_le_card sdiff_subset).trans (dg j)
  have sz : U.card ≤ 80 := (card_union_le _ _).trans (by
    have := card_biUnion_le_card_mul J K 4 ks
    omega)
  have inJ (i) (hi : i ∈ S) (j) (hj : j ∈ C i) : j ∈ J := mem_biUnion.mpr ⟨i,hi,hj⟩
  have sub (i) (hi : i ∈ S) : C i ⊆ U := fun j hj => mem_union_left _ (inJ i hi j hj)
  have run (j) (hj : j ∈ U) : j ∉ P.muted := by
    rcases mem_union.mp hj with q|q
    · obtain ⟨i,hi,t⟩ := mem_biUnion.mp q
      exact live i hi j t
    obtain ⟨i,_,he⟩ := mem_biUnion.mp q
    exact (mem_sdiff.mp he).2
  have safe (a : Marks X N) (i) (hi : i ∈ S) (j) (hj : j ∈ C i) :
      good P U a j 0.97275 := by
    right
    refine ⟨(rateOK _).2,?_⟩
    intro u k hk notU
    have muted : k ∈ P.muted := by
      by_contra ne
      apply notU
      exact mem_union_right _ (mem_biUnion.mpr ⟨j,inJ i hi j hj,mem_sdiff.mpr ⟨hk,ne⟩⟩)
    rw [P.eqn,if_pos muted]
    exact Nat.zero_le _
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
  have ok : unitW U (fun _ => 0.97275) := fun _ _ => by norm_num
  apply (avg_le (fun a => LinkedScan.cost_mean P hn dg U a S C size deg run sz sub _ ok (safe a))).trans
  rw [avconst]
  have sm : (U.card:ℝ) ≤ 80 := by exact_mod_cast sz
  linarith only [sm,mul_le_mul_of_nonneg_right (initial U S C size deg sub)
    (Nat.cast_nonneg (α:=ℝ) N)]
end LinkedScan

open ScanBound Finset

theorem condorcet_four_fractional_graph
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
          (Fintype.card (X → Fin N):ℝ)*(0.514764*N+64024) := by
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
    unfold g loss ScanBound.pay
    congr 3
    exact Finset.sup_congr rfl (fun i hi => by rw [e i hi])
  have h3 : mean (fun u => g u u) ≤ 0.514764*N + 64000 := by
    rw [resample hn Q g h1 h2]
    exact LinkedScan.twice P hn Q C size sz active deg
  have id (u : U) : p (T (Q.sup fun x => if m u x < t (u x) then m u x else 0)) = g u u := by
    unfold p g loss ScanBound.pay
    simp_rw [reduce]
    rfl
  simp_rw [id]
  have e := (div_le_iff₀ vpos).mp h3
  change (∑ u, g u u) + 24*V ≤ V*(0.514764*N+64024)
  linarith only [e]
