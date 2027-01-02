import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.PickingSequenceOutcome
import AFTD.Kb.GameTheoryEconomics.PickingTurn
import AFTD.Kb.GameTheoryEconomics.RoundRobinSequence
import AFTD.Kb.GameTheoryEconomics.IsAdjacentSwapBid
import AFTD.Kb.GameTheoryEconomics.RankingSwap
import AFTD.Kb.GameTheoryEconomics.IrrStepChangedAgentStrict

/-!
# irr_adjacent_gain_decomposition

Topic: fair_division   Node: 76b0ee2ab191

Provenance: helper lemma. IN-4002. OP-339, arXiv:2610.23040 Conjecture 3.14 and Appendix A.3. The paper treats four goods. See state/campaigns/iterated_round_robin_two_agents_adjacent_swaps_converges/virtual.md and experiment 102841.

In two-agent round robin on a positive number of goods, consider a change from reports b to c by agent i swapping two consecutive goods. If her additive utility strictly increases then, for some x,y, either the oriented swing b to c has the score on the common lower set of x in b greater than her value for x, or the oriented swing c to b has that score in c less than her value for x. In an oriented swing the mover puts y in front of x, the other agent ranks x above y, and the mover acts when the remaining number is one plus the size of the common lower set of x. The score is the value of the first choice plus the payoff starting again on the remainder minus the payoff when the other agent starts on the entire set.
-/

set_option maxHeartbeats 1000000
namespace RRV
open Finset
abbrev I := Fin 2
abbrev G (m : ℕ) := Fin m
abbrev B (m : ℕ) := I → G m ≃ G m
abbrev Lot (m : ℕ) := Finset (G m)
def opp (i : I) : I := if i = 0 then 1 else 0
def actor (t : ℕ) : I := ⟨t%2, by omega⟩
@[simp] lemma opp_opp (i : I) : opp (opp i) = i := by fin_cases i <;> rfl
@[simp] lemma opp_ne (i : I) : opp i ≠ i := by fin_cases i <;> decide
lemma other {i j : I} (h : j ≠ i) : j = opp i := by fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim
lemma act_succ (t : ℕ) : actor (t+1) = opp (actor t) := by
  apply Fin.ext
  unfold actor opp
  split <;> simp_all [Fin.ext_iff] <;> omega

variable {m : ℕ}
def pos (b : B m) (i : I) (x : G m) : ℕ := ((b i).symm x).val
def down (b : B m) (x : G m) : Lot m := univ.filter fun y => ∀ i, pos b i x < pos b i y
@[simp] lemma mem_down {b : B m} {x y : G m} :
    y ∈ down b x ↔ ∀ i, pos b i x < pos b i y := by simp [down]
def Lower (b : B m) (s : Lot m) : Prop := ∀ x ∈ s, down b x ⊆ s
structure Pair (b c : B m) (i : I) (x y : G m) : Prop where
  ne : x ≠ y
  lt : pos b i x < pos b i y
  gt : pos c i y < pos c i x
  near : ∀ z, z ≠ x → z ≠ y → pos b i x < pos b i z → pos b i y < pos b i z
  same : ∀ j u v, (j = i → (u = x → v ≠ y) ∧ (u = y → v ≠ x)) →
    (pos b j u < pos b j v ↔ pos c j u < pos c j v)
structure Swing (b c : B m) (i : I) (x y : G m) : Prop extends Pair b c i x y where
  rival : pos b (opp i) x < pos b (opp i) y
  time : actor (m - ((down b x).card + 1)) = i

variable [NeZero m]
noncomputable def top (b : B m) (i : I) (s : Lot m) : G m :=
  if h : s.Nonempty then b i ((s.image (b i).symm).min' (h.image _)) else 0
lemma top_mem (b : B m) (i : I) {s : Lot m} (h : s.Nonempty) : top b i s ∈ s := by
  rw [top,dif_pos h]
  obtain ⟨x,hx,e⟩ := mem_image.mp (min'_mem (s.image (b i).symm) (h.image _))
  rw [← e,Equiv.apply_symm_apply]
  exact hx
lemma top_le (b : B m) (i : I) {s : Lot m} {x : G m} (h : x ∈ s) :
    pos b i (top b i s) ≤ pos b i x := by
  unfold pos
  rw [top,dif_pos (show s.Nonempty from ⟨x,h⟩),Equiv.symm_apply_apply]
  exact Fin.le_def.mp (Finset.min'_le (s.image (b i).symm) ((b i).symm x) (mem_image_of_mem (b i).symm h))
lemma pos_inj (b : B m) (i : I) {x y : G m} (h : pos b i x = pos b i y) : x = y :=
  (b i).symm.injective (Fin.ext h)
lemma top_lt (b : B m) (i : I) {s : Lot m} {x : G m} (h : x ∈ s) (ne : top b i s ≠ x) :
    pos b i (top b i s) < pos b i x :=
  lt_of_le_of_ne (top_le b i h) (fun e => ne (pos_inj b i e))
lemma top_eq (b : B m) (i : I) {s : Lot m} {x : G m} (h : x ∈ s)
    (f : ∀ y ∈ s, y ≠ x → pos b i x < pos b i y) : top b i s = x := by
  by_contra n
  exact (top_le b i h).not_gt (f _ (top_mem b i ⟨x,h⟩) n)

noncomputable def pay (b : B m) (v : G m → ℝ) (i j : I) (s : Lot m) : ℝ :=
  if h : s.Nonempty then
    (if j = i then v (top b j s) else 0) + pay b v i (opp j) (s.erase (top b j s))
  else 0
termination_by s.card
decreasing_by exact card_erase_lt_of_mem (top_mem b j h)
lemma pay_step (b : B m) (v : G m → ℝ) (i j : I) {s : Lot m} (h : s.Nonempty) :
    pay b v i j s = (if j = i then v (top b j s) else 0) + pay b v i (opp j) (s.erase (top b j s)) := by
  rw [pay,dif_pos h]
noncomputable def score (b : B m) (v : G m → ℝ) (i : I) (s : Lot m) : ℝ :=
  v (top b i s) + pay b v i i (s.erase (top b i s)) - pay b v i (opp i) s
end RRV

namespace RRV
open Finset
variable {m : ℕ} [NeZero m] {b c : B m} {i : I} {x y : G m}

omit [NeZero m] in
private lemma swap_order {k l u v : Fin m} (kl : k.val + 1 = l.val)
    (h : u = k → v ≠ l) (g : u = l → v ≠ k) :
    u.val < v.val ↔ (Equiv.swap k l u).val < (Equiv.swap k l v).val := by
  have a : u ≠ k ∨ v ≠ l := (eq_or_ne u k).elim (fun e => .inr (h e)) Or.inl
  have d : u ≠ l ∨ v ≠ k := (eq_or_ne u l).elim (fun e => .inr (g e)) Or.inl
  simp only [Equiv.swap_apply_def]
  split_ifs <;> omega

lemma as_pair (h : is_adjacent_swap_bid b i (c i)) (hc : c = Function.update b i (c i)) :
    ∃ x y, Pair b c i x y := by
  obtain ⟨k,hk,h⟩ := h
  let l : Fin m := ⟨k.val+1,hk⟩
  change c i = ranking_swap (b i) k l at h
  have kl : k.val + 1 = l.val := rfl
  have pc (z : G m) : pos c i z = (Equiv.swap k l ((b i).symm z)).val := by
    simp [pos,h,ranking_swap]
  have px : pos b i (b i k) = k.val := by simp [pos]
  have py : pos b i (b i l) = l.val := by simp [pos]
  refine ⟨b i k,b i l,?_,?_,?_,?_,?_⟩
  · exact (b i).injective.ne (show k ≠ l by omega)
  · omega
  · rw [pc,pc,Equiv.symm_apply_apply,Equiv.symm_apply_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    omega
  · intro z _ zy zl
    have : pos b i z ≠ pos b i (b i l) := fun eq => zy (pos_inj b i eq)
    omega
  intro j u v ht
  by_cases ji : j = i
  · subst j
    obtain ⟨k₁,k₂⟩ := ht rfl
    rw [pc,pc]
    apply swap_order kl
    · intro ku lv
      exact k₁ ((b i).symm_apply_eq.mp ku) ((b i).symm_apply_eq.mp lv)
    · intro lu kv
      exact k₂ ((b i).symm_apply_eq.mp lu) ((b i).symm_apply_eq.mp kv)
  have cj : c j = b j := (congrFun hc j).trans (Function.update_of_ne ji _ _)
  simp only [pos,cj]

omit [NeZero m] in
lemma Pair.rev (e : Pair b c i x y) : Pair c b i y x := by
  refine ⟨e.ne.symm,e.gt,e.lt,?_,?_⟩
  · intro z zx zy h
    have g := (e.same i y z (fun _ => ⟨fun _ => zx,fun _ => zy⟩)).mpr h
    exact (e.same i x z (fun _ => ⟨fun _ => zx,fun _ => zy⟩)).mp (lt_trans e.lt g)
  intro j u v f
  exact (e.same j u v (fun ji => (f ji).symm)).symm

lemma Pair.diff (e : Pair b c i x y) {s : Lot m} (hs : s.Nonempty) {j : I}
    (h : top b j s ≠ top c j s) : j = i ∧ top b j s = x ∧ top c j s = y := by
  have p := top_lt b j (top_mem c j hs) h
  have q := top_lt c j (top_mem b j hs) h.symm
  have bad : ¬ (j = i → (top b j s = x → top c j s ≠ y) ∧
      (top b j s = y → top c j s ≠ x)) :=
    fun a => q.not_ge ((e.same j _ _ a).mp p).le
  have ji : j = i := by
    by_contra n
    exact bad (fun t => (n t).elim)
  subst j
  refine ⟨rfl,?_⟩
  by_contra n
  apply bad
  intro _
  refine ⟨fun h₁ h₂ => n ⟨h₁,h₂⟩,?_⟩
  intro h₁ h₂
  rw [h₁,h₂] at p
  exact e.lt.not_ge p.le

lemma Pair.snd (e : Pair b c i x y) {s : Lot m} (hy : y ∈ s)
    (hx : top b i s = x) : top b i (s.erase x) = y := by
  apply top_eq _ _ (mem_erase.mpr ⟨e.ne.symm,hy⟩)
  intro z hz zy
  obtain ⟨zx,zm⟩ := mem_erase.mp hz
  apply e.near z zx zy
  rw [← hx]
  exact top_lt b i zm (by rw [hx]; exact zx.symm)

omit [NeZero m] in
lemma Swing.yd (e : Swing b c i x y) : y ∈ down b x := by
  rw [mem_down]
  intro j
  by_cases ji : j = i
  · exact ji.symm ▸ e.lt
  rw [other ji]
  exact e.rival

omit [NeZero m] in
lemma Swing.remove (e : Swing b c i x y) : down c x = (down b x).erase y := by
  ext z
  rw [mem_down,mem_erase,mem_down]
  constructor
  · intro h
    have zy : z ≠ y := by
      intro g
      subst z
      exact e.gt.not_ge (h i).le
    exact ⟨zy, fun j => (e.same j x z (fun _ => ⟨fun _ => zy,fun g => (e.ne g).elim⟩)).mpr (h j)⟩
  rintro ⟨zy,h⟩ j
  exact (e.same j x z (fun _ => ⟨fun _ => zy,fun g => (e.ne g).elim⟩)).mp (h j)

omit [NeZero m] in
lemma Swing.fixed (e : Swing b c i x y) {p : G m} (n : p ≠ x) :
    down c p = down b p := by
  ext z
  rw [mem_down,mem_down]
  by_cases ex : p = y ∧ z = x
  · obtain ⟨h₁,h₂⟩ := ex
    subst p
    subst z
    have g := (e.same (opp i) x y (fun h => (opp_ne i h).elim)).mp e.rival
    exact iff_of_false (fun h => g.not_ge (h _).le) (fun h => e.rival.not_ge (h _).le)
  exact forall_congr' fun j =>
    (e.same j p z (fun _ => ⟨fun h => (n h).elim,fun h g => ex ⟨h,g⟩⟩)).symm

end RRV

namespace RRV
open Finset
variable {m : ℕ} {b c : B m} {i : I} {x y : G m} {s : Lot m}
@[simp] lemma down_ne (b : B m) (x : G m) : x ∉ down b x := by
  intro h
  exact (lt_irrefl _ (mem_down.mp h 0))
lemma down_lower (b : B m) (x : G m) : Lower b (down b x) := by
  intro y hy z hz
  exact mem_down.mpr (fun j => (mem_down.mp hy j).trans (mem_down.mp hz j))
lemma down_small (b : B m) (x : G m) : (down b x).card < m := by
  have h := card_le_univ (insert x (down b x))
  rw [card_insert_of_notMem (down_ne b x), Fintype.card_fin] at h
  exact h
lemma down_inside (h : Lower b s) (hx : x ∈ s) : (down b x).card < s.card := by
  have g := card_le_card (insert_subset hx (h x hx))
  rw [card_insert_of_notMem (down_ne b x)] at g
  exact g

variable [NeZero m]
lemma Lower.pop (h : Lower b s) (j : I) : Lower b (s.erase (top b j s)) := by
  intro x hx y hy
  obtain ⟨ne,hx⟩ := mem_erase.mp hx
  refine mem_erase.mpr ⟨?_,h x hx hy⟩
  intro e
  subst y
  exact (top_le b j hx).not_gt (mem_down.mp hy j)
lemma Pair.agree (e : Pair b c i x y) (h : x ∈ s → y ∉ s) (j : I) : top b j s = top c j s := by
  rcases s.eq_empty_or_nonempty with emp|hs
  · simp [emp,top]
  by_contra neq
  obtain ⟨_,a,d⟩ := e.diff hs neq
  exact h (a ▸ top_mem b j hs) (d ▸ top_mem c j hs)
lemma Pair.equalPay (e : Pair b c i x y) (h : x ∈ s → y ∉ s) (v : G m → ℝ) (k j : I) :
    pay b v k j s = pay c v k j s := by
  induction s using Finset.strongInductionOn generalizing j with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with emp|hs
    · subst s
      rw [pay,dif_neg (by simp),pay,dif_neg (by simp)]
    rw [pay_step b v k j hs,pay_step c v k j hs,e.agree h j]
    have sub := erase_ssubset (top_mem c j hs)
    rw [ih _ sub (fun hx hy => h (sub.1 hx) (sub.1 hy))]
lemma Pair.score_eq (e : Pair b c i x y) (h : x ∈ s → y ∉ s) (v : G m → ℝ) (k : I) :
    score b v k s = score c v k s := by
  unfold score
  rw [e.agree h, e.equalPay h]
  have h' : x ∈ s.erase (top c k s) → y ∉ s.erase (top c k s) :=
    fun hx hy => h (mem_of_mem_erase hx) (mem_of_mem_erase hy)
  rw [e.equalPay h']
end RRV

namespace RRV
open Finset

variable {m : ℕ} [NeZero m]

private lemma bridge_turn (b : B m) (j : I) (A : I → Lot m) (D : Lot m)
    (h : (univ \ D).Nonempty) :
    picking_turn (List.ofFn (b j)) j (A,D) =
      (Function.update A j (insert (top b j (univ \ D)) (A j)),
       insert (top b j (univ \ D)) D) := by
  let x := top b j (univ \ D)
  have hx : x ∉ D := (mem_sdiff.mp (top_mem b j h)).2
  have hf : (List.ofFn (b j)).find? (fun y => decide (y ∉ D)) = some x := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using hx, ((b j).symm x).val, by simp, by simp, ?_⟩
    intro k hk
    simp only [List.getElem_ofFn, decide_not, Bool.not_not, decide_eq_true_eq]
    by_contra hc
    have le := top_le b j (mem_sdiff.mpr ⟨mem_univ _, hc⟩)
    simp only [pos, Equiv.symm_apply_apply] at le
    exact hk.not_ge le
  simp only [picking_turn, hf, x]

private lemma bridge_fold (b : B m) (v : G m → ℝ) (i : I) (k t : ℕ)
    (A : I → Lot m) (D : Lot m) (sub : A i ⊆ D) (size : (univ \ D).card = k) :
    (∑ g ∈ ((List.ofFn (fun s : Fin k => actor (t+s.val))).foldl
      (fun st j => picking_turn (List.ofFn (b j)) j st) (A,D)).1 i, v g) =
    (∑ g ∈ A i, v g) + pay b v i (actor t) (univ \ D) := by
  induction k generalizing t A D with
  | zero =>
    have emp := card_eq_zero.mp size
    rw [List.ofFn_zero, List.foldl_nil, emp, pay, dif_neg (by simp), add_zero]
  | succ k ih =>
    have h : (univ \ D).Nonempty := card_pos.mp (by omega)
    let x := top b (actor t) (univ \ D)
    let A' := Function.update A (actor t) (insert x (A (actor t)))
    have hx : x ∈ univ \ D := top_mem b _ h
    have ns : (univ \ insert x D).card = k := by
      rw [sdiff_insert, card_erase_of_mem hx, size, Nat.add_sub_cancel]
    have sub' : A' i ⊆ insert x D := by
      by_cases e : i = actor t
      · simpa [A', e] using insert_subset_insert (a := x) sub
      · rw [show A' i = A i from Function.update_of_ne e _ _]
        exact sub.trans (subset_insert _ _)
    have inc : (∑ g ∈ A' i, v g) =
        (∑ g ∈ A i, v g) + (if actor t = i then v x else 0) := by
      by_cases e : i = actor t
      · have nx : x ∉ A i := fun hmem => (mem_sdiff.mp hx).2 (sub hmem)
        rw [show A' i = insert x (A i) by simp [A', e],
          sum_insert nx, if_pos e.symm, add_comm]
      · rw [show A' i = A i from Function.update_of_ne e _ _, if_neg (Ne.symm e), add_zero]
    have seq : List.ofFn (fun s : Fin (k+1) => actor (t+s.val)) =
        actor t :: List.ofFn (fun s : Fin k => actor (t+1+s.val)) := by
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
      congr 2
      funext s
      congr 1
      omega
    rw [seq, List.foldl_cons, bridge_turn b _ _ _ h]
    change (∑ g ∈ ((List.ofFn (fun s : Fin k => actor (t+1+s.val))).foldl
      (fun st j => picking_turn (List.ofFn (b j)) j st) (A', insert x D)).1 i, v g) = _
    rw [ih (t+1) A' (insert x D) sub' ns, inc, act_succ, sdiff_insert, add_assoc,
      pay_step b v i (actor t) h]

lemma pay_actual {m : ℕ} [NeZero m] (b : B m) (v : G m → ℝ) (i : I) :
    (∑ g ∈ picking_sequence_outcome (round_robin_sequence 2 m) b i, v g) =
    pay b v i 0 univ := by
  have fold := bridge_fold b v i m 0 (fun _ => ∅) ∅ (by simp) (by simp)
  simpa [picking_sequence_outcome, round_robin_sequence, actor] using fold

end RRV

namespace RRV
open Finset
variable {m : ℕ} [NeZero m] {b c : B m} {i : I} {x y : G m} {s : Lot m}

lemma profit_keep {j : I} (hs : s.Nonempty) (h : top b j s = x) (n : x ≠ y) :
    top b j (s.erase y) = x := by
  subst x
  refine top_eq b j (mem_erase.mpr ⟨n, top_mem b j hs⟩) ?_
  intro z hz ne
  exact top_lt b j (mem_of_mem_erase hz) ne.symm

lemma profit_three (e : Pair b c i x y) (v : G m → ℝ) (hs : s.Nonempty)
    (hx : top b i s = x) (hy : y ∈ s) {z : G m} (hz : top b (opp i) s = z)
    (zx : z ≠ x) (zy : z ≠ y) :
    pay b v i i s = v x + (v y + pay b v i (opp i) (((s.erase x).erase z).erase y)) := by
  have hy' : y ∈ s.erase x := mem_erase.mpr ⟨e.ne.symm,hy⟩
  have hn : (s.erase x).Nonempty := ⟨y,hy'⟩
  have hn' : ((s.erase x).erase z).Nonempty := ⟨y,mem_erase.mpr ⟨zy.symm,hy'⟩⟩
  rw [pay_step b v i i hs, if_pos rfl, hx, pay_step b v i (opp i) hn,
    if_neg (opp_ne i), zero_add, opp_opp, profit_keep hs hz zx,
    pay_step b v i i hn', if_pos rfl, profit_keep hn (e.snd hy hx) zy.symm]

lemma profit_delta (e : Pair b c i x y) (v : G m → ℝ) (hs : s.Nonempty)
    (lo : Lower b s) (time : actor (m - s.card) = i) (hx : top b i s = x)
    (hy : top c i s = y) (ho : top b (opp i) s = x) (ho' : top c (opp i) s = x) :
    Swing b c i x y ∧
      pay c v i i s - pay b v i i s = score b v i (down b x) - v x := by
  have mx : x ∈ s := hx ▸ top_mem b i hs
  have my : y ∈ s := hy ▸ top_mem c i hs
  have rem : s.erase x = down b x := by
    ext z
    rw [mem_erase]
    constructor
    · rintro ⟨n,h⟩
      apply mem_down.mpr
      intro j
      have jt : top b j s = x := by
        by_cases eq : j = i
        · rwa [eq]
        · rwa [other eq]
      rw [← jt]
      exact top_lt b j h (by rwa [jt,ne_comm])
    · intro h
      refine ⟨?_,lo x mx h⟩
      have lt := mem_down.mp h i
      exact fun eq => (lt_irrefl _) (eq ▸ lt)
  constructor
  · refine ⟨e,?_,?_⟩
    · rw [← ho]
      exact top_lt b (opp i) my (by rw [ho]; exact e.ne)
    · rwa [← rem,card_erase_add_one mx]
  · have nx : (s.erase y).Nonempty := ⟨x,mem_erase.mpr ⟨e.ne,mx⟩⟩
    have same := e.equalPay (s := (s.erase y).erase x)
      (fun h => False.elim ((mem_erase.mp h).1 rfl)) v i i
    rw [score, ← rem, e.snd my hx, pay_step c v i i hs, if_pos rfl, hy,
      pay_step c v i (opp i) nx, if_neg (opp_ne i), zero_add, opp_opp,
      profit_keep hs ho' e.ne, ← same, erase_right_comm (s:=s) (a:=y) (b:=x),
      pay_step b v i i hs, if_pos rfl, hx]
    ring

lemma profit_at (e : Pair b c i x y) (v : G m → ℝ) (hs : s.Nonempty)
    (lb : Lower b s) (lc : Lower c s) (time : actor (m - s.card) = i)
    (hx : top b i s = x) (hy : top c i s = y) (h : pay b v i i s < pay c v i i s) :
    (Swing b c i x y ∧ v x < score b v i (down b x)) ∨
    (Swing c b i y x ∧ score c v i (down c y) < v y) := by
  have op : top b (opp i) s = top c (opp i) s := by
    by_contra n
    exact opp_ne i (e.diff hs n).1
  by_cases zx : top b (opp i) s = x
  · obtain ⟨sw,eq⟩ := profit_delta e v hs lb time hx hy zx (op.symm.trans zx)
    exact Or.inl ⟨sw, by linarith only [eq,h]⟩
  by_cases zy : top b (opp i) s = y
  · obtain ⟨sw,eq⟩ := profit_delta e.rev v hs lc time hy hx (op.symm.trans zy) zy
    exact Or.inr ⟨sw, by linarith only [eq,h]⟩
  let z := top b (opp i) s
  have mx : x ∈ s := hx ▸ top_mem b i hs
  have my : y ∈ s := hy ▸ top_mem c i hs
  have tails : ((s.erase x).erase z).erase y = ((s.erase y).erase z).erase x := by
    ext w
    simp only [mem_erase]
    tauto
  have same := e.equalPay (s := ((s.erase y).erase z).erase x)
    (fun h' => False.elim ((mem_erase.mp h').1 rfl)) v i (opp i)
  change z ≠ x at zx
  change z ≠ y at zy
  rw [profit_three e v hs hx my (rfl : top b (opp i) s = z) zx zy,
    profit_three e.rev v hs hy mx op.symm zy zx, tails, same] at h
  exact False.elim ((ne_of_lt h) (by ring))

lemma profit (e : Pair b c i x y) (v : G m → ℝ) (h : pay b v i 0 univ < pay c v i 0 univ) :
    (Swing b c i x y ∧ v x < score b v i (down b x)) ∨
    (Swing c b i y x ∧ score c v i (down c y) < v y) := by
  suffices aux : ∀ (s : Lot m) (j : I), Lower b s → Lower c s → actor (m - s.card) = j →
      pay b v i j s < pay c v i j s →
      (Swing b c i x y ∧ v x < score b v i (down b x)) ∨
      (Swing c b i y x ∧ score c v i (down c y) < v y) by
    apply aux univ 0 (fun x _ => subset_univ _) (fun x _ => subset_univ _) _ h
    simp [G,actor]
  intro s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro j lb lc time u
    by_cases hs : s.Nonempty
    · by_cases eq : top b j s = top c j s
      · have mem := top_mem b j hs
        have rem : s.card ≤ m := by simpa [G] using card_le_univ s
        have step : actor (m - (s.erase (top b j s)).card) = opp j := by
          rw [show m - (s.erase (top b j s)).card = m - s.card + 1 by
            have := card_erase_add_one mem
            omega, act_succ, time]
        rw [pay_step b v i j hs, pay_step c v i j hs, ← eq] at u
        exact ih _ (erase_ssubset mem) (opp j) (lb.pop j) (by rw [eq]; exact lc.pop j)
          step ((add_lt_add_iff_left _).mp u)
      · obtain ⟨rfl,hx,hy⟩ := e.diff hs eq
        exact profit_at e v hs lb lc time hx hy u
    · rw [pay,dif_neg hs,pay,dif_neg hs] at u
      exact False.elim ((lt_irrefl _) u)
end RRV

open RRV Finset

theorem irr_adjacent_gain_decomposition {m : ℕ} [NeZero m] (b c : RRV.B m)
    (i : Fin 2) (v : Fin m → ℝ)
    (h : is_adjacent_swap_bid b i (c i)) (hc : c = Function.update b i (c i))
    (gain : ∑ g ∈ picking_sequence_outcome (round_robin_sequence 2 m) b i, v g <
      ∑ g ∈ picking_sequence_outcome (round_robin_sequence 2 m) c i, v g) :
    ∃ x y, (RRV.Swing b c i x y ∧ v x < RRV.score b v i (RRV.down b x)) ∨
      (RRV.Swing c b i x y ∧ RRV.score c v i (RRV.down c x) < v x) := by
  rw [pay_actual b v i,pay_actual c v i] at gain
  obtain ⟨x,y,e⟩ := as_pair h hc
  rcases profit e v gain with p|p
  · exact ⟨x,y,.inl p⟩
  exact ⟨y,x,.inr p⟩
