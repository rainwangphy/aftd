import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundleLotteryOfLocalLoad
import AFTD.Kb.GameTheoryEconomics.HalfBundleLottery
import AFTD.Kb.GameTheoryEconomics.Lottery
import AFTD.Kb.GameTheoryEconomics.HalfBundleConfig

/-!
# half_bundle_lottery_sparse_rotations

Topic: fair_division   Node: 8d75a3ec3909

Provenance: original. Related work: OP-4146. Compare arXiv:2612.31277, Lemma 3.1 on unconditional half-share success, and half_bundle_lottery_of_local_load. For these label laws the previous load criterion at mean k needs k(d−1)≤N for maximum incidence d.

For any natural numbers n,m and N with N at least two, take n agents and m goods. Each agent has a real-valued subadditive valuation on sets of goods and N equally likely labels. The number of agents need not equal the number of labels. Fix a map L from agent-label pairs to sets of goods, and request distributions p_i with p_i(S) equal to the number of labels a such that L(i,a)=S divided by N. Each good appears in at most one label of any agent. At most D+2 agents ever request a given good. Here D is a natural number. For any probability distribution t of k in {0,…,N−1} with D times the mean of k at most N−1, there exists a joint lottery preserving the given request laws, issuing pairwise disjoint subsets of the requests, and attaining half the requested value with conditional probability at least the mean of k/(k+1) on every request of positive probability.
-/

open scoped Classical
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

abbrev Profile (n N : ℕ) := Fin n → Fin N
abbrev Labels (n N m : ℕ) := Fin n → Fin N → Lot m
abbrev Dist (n N m : ℕ) := Profile n N → Law (Board n m)

def uni (X : Type) [Fintype X] [Nonempty X] : Law X where
  Ω := X
  ft := inferInstance
  val := id
  q _ := (Fintype.card X : ℝ)⁻¹
  nn _ := by positivity
  mass := by simp

variable {n N m k : ℕ} [NeZero N]

def move (p : Profile n N) (i : Fin n) (s : Fin N) : Profile n N :=
  fun j => if j = i then p j else p j + s

def shift (hk : k < N) (σ : Equiv.Perm (Fin N)) (a b : Fin (k+1)) : Fin N :=
  σ (Fin.castLE hk b) - σ (Fin.castLE hk a)

def copies (hk : k < N) (d : Dist n N m) (i : Fin n) (p : Profile n N)
    (σ : Equiv.Perm (Fin N)) (a : Fin (k+1)) : Law (Fin (k+1) → Board n m) :=
  joint fun b => d (move p i (shift hk σ a b))

def reply (L : Labels n N m) (hk : k < N) (d : Dist n N m) (p : Profile n N)
    (i : Fin n) : Law (Bid m) :=
  (uni (Equiv.Perm (Fin N))).bind fun σ => (index k).bind fun a =>
    (copies hk d i p σ a).map (raise i (L i (p i)) a)

def duel (L : Labels n N m) (p : Profile n N) (i : Fin n) (e : Fin m) : Prop :=
  e ∈ L i (p i) ∧ ∃ j, j ≠ i ∧ e ∈ L j (p j)

def sparse (L : Labels n N m) (D : ℕ) : Prop :=
  ∀ e, (univ.filter fun j => ∃ a, e ∈ L j a).card ≤ D+2

def apart (L : Labels n N m) : Prop :=
  ∀ j a b e, e ∈ L j a → e ∈ L j b → a = b

def cost (d : Dist n N m) (p : Profile n N) (i : Fin n) (e : Fin m) :=
  (d p).avg fun x => (x i e : ℝ)

def safe (L : Labels n N m) (C : ℝ) (d : Dist n N m) : Prop :=
  ∀ p i e, (e ∉ L i (p i) → cost d p i e = 0) ∧
    (duel L p i e → cost d p i e ≤ C)

end HalfOrbit
end
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

lemma uni_equiv {X : Type} [Fintype X] [Nonempty X] (e : Equiv.Perm X) (f : X → ℝ) :
    (uni X).avg (fun x => f (e x)) = (uni X).avg f := by
  change (∑ x, (Fintype.card X : ℝ)⁻¹ * f (e x)) = ∑ x, (Fintype.card X : ℝ)⁻¹ * f x
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma uni_joint {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J]
    (i : I) (f : J → ℝ) :
    (uni (I → J)).avg (fun p => f (p i)) = (uni J).avg f := by
  rw [← marginal (fun _ : I => uni J) i f]
  change (∑ p : I → J, (Fintype.card (I → J) : ℝ)⁻¹ * f (p i)) =
    ∑ p : I → J, (∏ _ : I, (Fintype.card J : ℝ)⁻¹) * f (p i)
  simp

variable {n N m k : ℕ} [NeZero N]
def mass (t : Law (Fin N)) := t.avg fun a => (a.val : ℝ)
def gain (t : Law (Fin N)) := t.avg fun a => HalfAuction.rate a.val
def bidLaw (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m)
    (p : Profile n N) (i : Fin n) :=
  t.bind fun a => reply L a.isLt d p i

def advance (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m) : Dist n N m :=
  fun p => joint (bidLaw L t d p)

lemma growth (L : Labels n N m) (t : Law (Fin N)) {d z : Dist n N m}
    (hz : ∀ p, Below (d p) (z p)) (p : Profile n N) :
    Below (advance L t d p) (advance L t z p) := by
  apply below_joint
  intro i f hf
  simp only [bidLaw,reply,avg_bind,avg_map]
  refine t.mono fun k => mono _ fun σ => mono _ fun a => ?_
  exact below_joint (fun b => hz (move p i (shift k.isLt σ a b))) _
    (hf.comp (raise_mono i (L i (p i)) a))

lemma mass_nn (t : Law (Fin N)) : 0 ≤ mass t := by
  simpa [mass] using t.mono (f:=fun _ => 0) (g:=fun a => (a.val:ℝ)) (fun _ => by positivity)

lemma advance_cost (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m)
    (p : Profile n N) (i : Fin n) (e : Fin m) :
    cost (advance L t d) p i e =
      t.avg (fun a => (reply L a.isLt d p i).avg (fun z => (z e : ℝ))) := by
  unfold cost advance
  rw [marginal (bidLaw L t d p) i (fun z => (z e : ℝ))]
  exact avg_bind _ _ _

lemma outside (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m)
    (p : Profile n N) (i : Fin n) (e : Fin m) (he : e ∉ L i (p i)) :
    cost (advance L t d) p i e = 0 := by
  rw [advance_cost]
  simp [reply,avg_bind,avg_map,raise,he]

end HalfOrbit
end

open scoped Classical
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000

variable {N k : ℕ} [NeZero N]

lemma shift_avg (hk : k < N) (a b : Fin (k+1)) (h : b ≠ a) (f : Fin N → ℝ) :
    (uni (Equiv.Perm (Fin N))).avg (fun σ => f (shift hk σ a b)) * ((N:ℝ)-1) =
      ∑ s ∈ univ.erase (0 : Fin N), f s := by
  let i := Fin.castLE hk a
  let j := Fin.castLE hk b
  let D := uni (Equiv.Perm (Fin N))
  let F (r : Fin N) (σ : Equiv.Perm (Fin N)) := f (σ r - σ i)
  have hji : j ≠ i := (Fin.castLE_injective hk).ne h
  have same (r : Fin N) (hr : r ≠ i) : D.avg (F j) = D.avg (F r) := by
    refine (uni_equiv (Equiv.mulRight (Equiv.swap j r)) (F j)).symm.trans ?_
    refine D.congr fun σ => ?_
    change f ((σ * Equiv.swap j r) j - (σ * Equiv.swap j r) i) = f (σ r - σ i)
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hji.symm hr.symm]
  have fixed (σ : Equiv.Perm (Fin N)) :
      (∑ r ∈ univ.erase i, F r σ) = ∑ s ∈ univ.erase (0 : Fin N), f s := by
    let e : Equiv.Perm (Fin N) :=
      { toFun := fun r => σ r - σ i
        invFun := fun s => σ.symm (s + σ i)
        left_inv := by intro r; simp only [sub_add_cancel, σ.symm_apply_apply]
        right_inv := by intro s; simp only [σ.apply_symm_apply, add_sub_cancel_right] }
    have total : (∑ r, F r σ) = ∑ s, f s := Equiv.sum_comp e f
    have zero : F i σ = f 0 := by unfold F; rw [sub_self]
    rw [← add_sum_erase univ (fun r => F r σ) (mem_univ i),
      ← add_sum_erase univ f (mem_univ 0), zero] at total
    exact add_left_cancel total
  have hn : 1 ≤ N := by omega
  change D.avg (F j) * ((N:ℝ)-1) = _
  calc
    _ = ∑ _r ∈ univ.erase i, D.avg (F j) := by
      rw [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, mul_comm]
    _ = ∑ r ∈ univ.erase i, D.avg (F r) :=
      sum_congr rfl fun r hr => same r (mem_erase.mp hr).1
    _ = D.avg (fun σ => ∑ r ∈ univ.erase i, F r σ) := (D.sums _ F).symm
    _ = D.avg (fun _ => ∑ s ∈ univ.erase (0 : Fin N), f s) := D.congr fixed
    _ = _ := D.avg_const _

end HalfOrbit
end
open scoped Classical
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {n N m k : ℕ} [NeZero N]

-- Only a row that can request e but does not currently request it can
-- contribute on a nonzero shift. Each such row contributes at most once.
lemma sum_shift_cost {D : ℕ} (L : Labels n N m) (hl : apart L) (hs : sparse L D)
    (d : Dist n N m) {C : ℝ} (hc : 0 ≤ C) (hd : safe L C d)
    (p : Profile n N) (i : Fin n) (e : Fin m) (he : e ∈ L i (p i)) :
    (∑ s ∈ univ.erase (0 : Fin N), ∑ j ∈ univ.erase i, cost d (move p i s) j e) ≤
      (if duel L p i e then (D : ℝ) else ((D : ℝ)+2)) * C := by
  let A := univ.filter fun j => ∃ a, e ∈ L j a
  let U := A.filter fun j => e ∉ L j (p j)
  have hA : A.card ≤ D+2 := hs e
  have ui : i ∉ U := fun h => (mem_filter.mp h).2 he
  have ua : U ⊆ A := filter_subset _ _
  have uc : (U.card : ℝ) ≤ (if duel L p i e then (D : ℝ) else ((D : ℝ)+2)) := by
    by_cases h : duel L p i e
    · rw [if_pos h]
      obtain ⟨j,ne,hj⟩ := h.2
      have ia : i ∈ A := mem_filter.mpr ⟨mem_univ _,p i,he⟩
      have ja : j ∈ A := mem_filter.mpr ⟨mem_univ _,p j,hj⟩
      have uj : j ∉ U := fun h => (mem_filter.mp h).2 hj
      have ni : i ∉ insert j U := by simp [ne.symm,ui]
      have sub : insert i (insert j U) ⊆ A :=
        insert_subset ia (insert_subset ja ua)
      have hcard := card_le_card sub
      rw [card_insert_of_notMem ni,card_insert_of_notMem uj] at hcard
      exact_mod_cast (show U.card ≤ D by omega)
    · rw [if_neg h]
      exact_mod_cast (card_le_card ua).trans hA
  have row (j : Fin n) (hj : j ∈ univ.erase i) :
      (∑ s ∈ univ.erase (0 : Fin N), cost d (move p i s) j e) ≤
        if j ∈ U then C else 0 := by
    have ne := (mem_erase.mp hj).1
    by_cases h : ∃ s ∈ univ.erase (0 : Fin N), e ∈ L j (move p i s j)
    · obtain ⟨s,hs0,hse⟩ := h
      have unique (r : Fin N) (hr : e ∈ L j (move p i r j)) : r = s := by
        have a := hl j _ _ e hr hse
        simp only [move, if_neg ne] at a
        exact add_left_cancel a
      have off : e ∉ L j (p j) := by
        intro on
        exact (mem_erase.mp hs0).1 (unique 0 (by simpa [move,ne] using on)).symm
      have ju : j ∈ U := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,move p i s j,hse⟩,off⟩
      rw [if_pos ju, sum_eq_single_of_mem s hs0]
      · apply (hd _ _ _).2
        exact ⟨hse,i,ne.symm,by simpa [move] using he⟩
      · exact fun r _ hrs => (hd _ _ _).1 (fun hr => hrs (unique r hr))
    · have zero (s : Fin N) (hs0 : s ∈ univ.erase (0 : Fin N)) :
          cost d (move p i s) j e = 0 :=
        (hd _ _ _).1 (fun hse => h ⟨s,hs0,hse⟩)
      rw [sum_eq_zero zero]
      by_cases ju : j ∈ U
      · rw [if_pos ju]
        exact hc
      · simpa only [if_neg ju] using (le_refl (0 : ℝ))
  have sub : U ⊆ univ.erase i := by
    intro j hj
    exact mem_erase.mpr ⟨fun h => ui (h ▸ hj),mem_univ _⟩
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ univ.erase i, if j ∈ U then C else 0 := sum_le_sum row
    _ = (U.card : ℝ) * C := by
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right uc hc

lemma reply_cost {D : ℕ} (L : Labels n N m) (hk : k < N) (hN : 1 < N)
    (hl : apart L) (hs : sparse L D) (d : Dist n N m) {C : ℝ} (hc : 0 ≤ C)
    (hd : safe L C d) (p : Profile n N) (i : Fin n) (e : Fin m)
    (he : e ∈ L i (p i)) :
    (reply L hk d p i).avg (fun z => (z e : ℝ)) ≤
      1 + (k : ℝ) * (if duel L p i e then (D : ℝ) else ((D : ℝ)+2)) * C /
        ((N : ℝ)-1) := by
  let B := if duel L p i e then (D : ℝ) else ((D : ℝ)+2)
  let T (s : Fin N) := ∑ j ∈ univ.erase i, cost d (move p i s) j e
  have den : 0 < (N : ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have one (a b : Fin (k+1)) (h : b ≠ a) :
      (uni (Equiv.Perm (Fin N))).avg (fun σ => T (shift hk σ a b)) ≤
        B*C / ((N : ℝ)-1) := by
    rw [le_div_iff₀ den, shift_avg hk a b h T]
    exact sum_shift_cost L hl hs d hc hd p i e he
  have at_slot (σ : Equiv.Perm (Fin N)) (a : Fin (k+1)) :
      ((copies hk d i p σ a).map (raise i (L i (p i)) a)).avg (fun z => (z e : ℝ)) =
        (∑ b ∈ univ.erase a, T (shift hk σ a b)) + 1 := by
    rw [avg_map]
    simp only [raise,he,if_true,Nat.cast_add,Nat.cast_one,Nat.cast_sum]
    rw [Law.add,avg_const,Law.sums]
    simp only [Law.sums]
    unfold T
    refine congrArg (fun t : ℝ => t+1) (sum_congr rfl fun b _ => sum_congr rfl fun j _ => ?_)
    exact Law.marginal (fun l => d (move p i (shift hk σ a l))) b (fun x => (x j e : ℝ))
  simp only [reply,avg_bind,at_slot]
  rw [Law.comm]
  refine le_trans ?_ ((index k).avg_const _).le
  apply Law.mono
  intro a
  rw [Law.add,avg_const,Law.sums]
  calc
    _ ≤ (∑ _b ∈ univ.erase a, B*C / ((N : ℝ)-1)) + 1 :=
      add_le_add (sum_le_sum fun b hb => one a b (mem_erase.mp hb).1) le_rfl
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
        Fintype.card_fin,Nat.add_sub_cancel]
      unfold B
      ring

end HalfOrbit
end
open scoped Classical
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {n N m k : ℕ} [NeZero N]

lemma reply_score (L : Labels n N m) (hk : k < N) (d : Dist n N m) (i : Fin n)
    (v : Lot m → ℝ) (hv : ∀ A B, v (A ∪ B) ≤ v A + v B) (S : Lot m) :
    (uni (Profile n N)).avg (fun p => if L i (p i) = S then HalfAuction.rate k else 0) ≤
      (uni (Profile n N)).avg (fun p => if L i (p i) = S then
        (reply L hk d p i).avg (fun z => (d p).avg fun y => score v S (win i S z y))
        else 0) := by
  let P := uni (Profile n N)
  let R := uni (Equiv.Perm (Fin N))
  let J := index k
  let f (a : Fin (k+1)) (x : Fin (k+1) → Board n m) :=
    score v S (win i S (raise i S a x) (x a))
  let F (p : Profile n N) (σ : Equiv.Perm (Fin N)) (a : Fin (k+1)) :=
    if L i (p i) = S then (copies hk d i p σ a).avg (f a) else 0
  have zero (p : Profile n N) : move p i 0 = p := by
    funext j
    simp [move]
  have combine (p : Profile n N) (s t : Fin N) :
      move (move p i s) i t = move p i (s+t) := by
    funext j
    by_cases h : j = i <;> simp [move, h, add_assoc]
  -- The raised bid ignores its own slot, so this slot can supply the rival board.
  have repack (p : Profile n N) :
      R.avg (fun σ => J.avg (F p σ)) =
        if L i (p i) = S then
          (reply L hk d p i).avg (fun z => (d p).avg fun y => score v S (win i S z y))
        else 0 := by
    by_cases h : L i (p i) = S
    · simp only [R,J,F,h,if_true,reply,avg_bind,avg_map]
      apply Law.congr
      intro σ
      apply Law.congr
      intro a
      unfold copies
      rw [Law.resample _ a]
      have same : move p i (shift hk σ a a) = p := by
        rw [shift, sub_self, zero]
      simp only [f, raise_update, Function.update_self, same]
    · simp [F,h]
  let X (p : Profile n N) (σ : Equiv.Perm (Fin N)) :=
    joint fun b : Fin (k+1) => d (move p i (σ (Fin.castLE hk b)))
  let G (p : Profile n N) (σ : Equiv.Perm (Fin N)) (a : Fin (k+1)) :=
    if L i (p i) = S then (X p σ).avg (f a) else 0
  -- Translating the common profile leaves agent i's requested label unchanged.
  have translate (σ : Equiv.Perm (Fin N)) (a : Fin (k+1)) :
      P.avg (fun p => F p σ a) = P.avg (fun p => G p σ a) := by
    let t := σ (Fin.castLE hk a)
    let e : Equiv.Perm (Profile n N) :=
      { toFun := fun p => move p i t
        invFun := fun p => move p i (-t)
        left_inv := by intro p; simp only [combine, add_neg_cancel, zero]
        right_inv := by intro p; simp only [combine, neg_add_cancel, zero] }
    refine (uni_equiv e (fun p => F p σ a)).symm.trans ?_
    apply Law.congr
    intro p
    have own : (e p) i = p i := by
      change move p i t i = p i
      simp [move]
    have other (b : Fin (k+1)) :
        move (e p) i (shift hk σ a b) = move p i (σ (Fin.castLE hk b)) := by
      change move (move p i t) i (shift hk σ a b) = _
      rw [combine, show t + shift hk σ a b = σ (Fin.castLE hk b) by
        unfold t shift
        abel]
    have eq : copies hk d i (e p) σ a = X p σ := by
      unfold copies X
      exact congrArg (fun u : Fin (k+1) → Law (Board n m) => joint u)
        (funext fun b => congrArg d (other b))
    simp only [F,G,own,eq]
  have slots (p : Profile n N) (σ : Equiv.Perm (Fin N)) :
      (if L i (p i) = S then HalfAuction.rate k else 0) ≤ J.avg (G p σ) := by
    by_cases h : L i (p i) = S
    · simp only [G,h,if_true]
      rw [Law.comm J (X p σ) f, ← avg_const (X p σ) (HalfAuction.rate k)]
      apply Law.mono
      intro x
      rw [show J = index k from rfl, avg_index]
      exact div_le_div_of_nonneg_right (score_sum i S hv x) (by positivity)
    · simp [G,h]
  calc
    _ = R.avg (fun _ => P.avg (fun p =>
          if L i (p i) = S then HalfAuction.rate k else 0)) := (R.avg_const _).symm
    _ ≤ R.avg (fun σ => P.avg (fun p => J.avg (G p σ))) :=
      R.mono fun σ => P.mono fun p => slots p σ
    _ = R.avg (fun σ => P.avg (fun p => J.avg (F p σ))) := by
      apply Law.congr
      intro σ
      rw [Law.comm P J (fun p a => G p σ a), Law.comm P J (fun p a => F p σ a)]
      exact J.congr fun a => (translate σ a).symm
    _ = P.avg (fun p => R.avg (fun σ => J.avg (F p σ))) :=
      Law.comm R P (fun σ p => J.avg (F p σ))
    _ = _ := P.congr repack

end HalfOrbit
end
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {n N m D : ℕ} [NeZero N]

lemma estimate (L : Labels n N m) (hN : 1 < N) (hl : apart L) (hs : sparse L D)
    (t : Law (Fin N)) (d : Dist n N m) {C : ℝ} (hc : 0 ≤ C) (hd : safe L C d)
    (p : Profile n N) (i : Fin n) (e : Fin m) (he : e ∈ L i (p i)) :
    cost (advance L t d) p i e ≤ 1 + mass t *
      (if duel L p i e then (D:ℝ) else ((D:ℝ)+2)) * C / ((N:ℝ)-1) := by
  rw [advance_cost]
  let B := (if duel L p i e then (D:ℝ) else ((D:ℝ)+2)) * C / ((N:ℝ)-1)
  refine le_trans (b:=t.avg fun a => 1 + B * a.val) (t.mono fun a => ?_) ?_
  · exact (reply_cost L a.isLt hN hl hs d hc hd p i e he).trans_eq (by dsimp [B]; ring)
  rw [Law.add,Law.avg_const,Law.smul]
  dsimp only [B,mass]
  exact le_of_eq (by ring)

def footprint (d : Dist n N m) := ∑ p, (d p).avg total

lemma bounded (L : Labels n N m) (hN : 1 < N) (hl : apart L) (hs : sparse L D)
    (t : Law (Fin N)) (ht : mass t * D < (N:ℝ)-1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d : Dist n N m, (∀ p, Below (d p) (advance L t d p)) ∧
      ∀ p, (advance L t d p).avg total ≤ (d p).avg total + ε := by
  have hn : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  have hm := mass_nn t
  let C : ℝ := ((N:ℝ)-1) / ((N:ℝ)-1-mass t*D)
  have hc : 0 ≤ C := (div_pos hn (sub_pos.mpr ht)).le
  have eq : 1 + mass t * D * C / ((N:ℝ)-1) = C := by
    have h0 := (sub_pos.mpr ht).ne'
    unfold C
    field_simp
    ring
  let B : ℝ := 1 + mass t * ((D:ℝ)+2) * C / ((N:ℝ)-1)
  have hb : 0 ≤ B := by unfold B; positivity
  let P (d : Dist n N m) := (∀ p, Below (d p) (advance L t d p)) ∧ safe L C d ∧
    (∀ p i e, cost d p i e ≤ B)
  let G := {r : ℝ | ∃ d, P d ∧ footprint d = r}
  have g0 : G.Nonempty := by
    let z : Board n m := fun _ _ => 0
    refine ⟨_,fun _ => point z,⟨?_,?_,?_⟩,rfl⟩
    · intro p f hf
      rw [avg_point,← avg_const (advance L t (fun _ => point z) p) (f z)]
      exact mono _ fun x => hf (show z ≤ x from fun _ _ => Nat.zero_le _)
    · intro p i e
      simp [cost,z,hc]
    intro p i e
    simpa [cost,z] using hb
  have gu : BddAbove G := by
    refine ⟨∑ _ : Profile n N, ∑ _ : Fin n, ∑ _ : Fin m, B, ?_⟩
    rintro _ ⟨d,hd,rfl⟩
    apply sum_le_sum
    intro p _
    rw [avg_total]
    exact sum_le_sum fun i _ => sum_le_sum fun e _ => hd.2.2 p i e
  obtain ⟨_,⟨d,hd,rfl⟩,hr⟩ := exists_lt_of_lt_csSup g0
    (show sSup G - ε < sSup G by linarith)
  have hg : footprint (advance L t d) ∈ G := by
    refine ⟨_,⟨growth L t hd.1,?_,?_⟩,rfl⟩
    · intro p i e
      refine ⟨outside L t d p i e,fun h => ?_⟩
      exact (estimate L hN hl hs t d hc hd.2.1 p i e h.1).trans_eq (by rw [if_pos h,eq])
    intro p i e
    by_cases he : e ∈ L i (p i)
    · refine (estimate L hN hl hs t d hc hd.2.1 p i e he).trans ?_
      unfold B
      gcongr
      split <;> linarith
    rw [outside L t d p i e he]
    exact hb
  refine ⟨d,hd.1,fun p => ?_⟩
  have mt : Monotone (total (n:=n) (m:=m)) := by
    intro x y h
    exact sum_le_sum fun i _ => sum_le_sum fun e _ => Nat.cast_le.mpr (h i e)
  have hlb (p : Profile n N) : 0 ≤ (advance L t d p).avg total - (d p).avg total :=
    sub_nonneg.mpr (hd.1 p total mt)
  have h := single_le_sum (s:=univ) (f:=fun q =>
    (advance L t d q).avg total - (d q).avg total) (fun q _ => hlb q) (mem_univ p)
  rw [sum_sub_distrib] at h
  have htop := le_csSup gu hg
  unfold footprint at htop hr
  linarith

end HalfOrbit
end
noncomputable section
namespace HalfOrbit
open Finset HalfAuction HalfAuction.Law
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false

variable {n N m D : ℕ} [NeZero N]

def jointLaw (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m) :=
  (uni (Profile n N)).bind fun p =>
    (advance L t d p).map fun x => outcome (fun j => (L j (p j), x j))

lemma law_score (L : Labels n N m) (t : Law (Fin N)) (d : Dist n N m) (i : Fin n)
    (v : Lot m → ℝ) (hv : ∀ A B, v (A ∪ B) ≤ v A + v B) (S : Lot m)
    {ε : ℝ} (hb : ∀ p, Below (d p) (advance L t d p))
    (he : ∀ p, (advance L t d p).avg total ≤ (d p).avg total + ε) :
    (uni (Profile n N)).avg (fun p => if L i (p i) = S then gain t - ε else 0) ≤
      (jointLaw L t d).avg (won v i S) := by
  let P := uni (Profile n N)
  let f (p : Profile n N) (a : Fin N) := if L i (p i) = S then
    (reply L a.isLt d p i).avg (fun z => (d p).avg fun y => score v S (win i S z y))
    else 0
  let u (p : Profile n N) := if L i (p i) = S then ε else 0
  have r : P.avg (fun p => if L i (p i) = S then gain t else 0) ≤
      P.avg (fun p => t.avg (f p)) := by
    rw [Law.comm P t f]
    apply le_trans _ (t.mono fun a => reply_score L a.isLt d i v hv S)
    rw [Law.comm t P (fun a p => if L i (p i) = S then HalfAuction.rate a.val else 0)]
    exact P.mono fun p => by by_cases h : L i (p i) = S <;> simp [h,gain]
  have hpoint (p : Profile n N) :
      t.avg (f p) ≤ (advance L t d p).avg
        (fun x => won v i S (outcome (fun j => (L j (p j), x j)))) + u p := by
    let g (z : Bid m) (y : Board n m) := score v S (win i S z y)
    by_cases h : L i (p i) = S
    · have eq : (advance L t d p).avg
          (fun x => won v i S (outcome (fun j => (L j (p j), x j)))) =
          (bidLaw L t d p i).avg (fun z => (advance L t d p).avg (g z)) := by
        rw [Law.comm (bidLaw L t d p i) (advance L t d p) g]
        unfold advance
        rw [Law.resample (bidLaw L t d p) i]
        refine Law.congr _ fun y => Law.congr _ fun z => ?_
        have hw : win i S z (Function.update y i z) = win i S z y := by
          unfold win
          apply filter_congr
          intro e _
          exact forall_congr' fun j => forall_congr' fun hji =>
            by rw [Function.update_of_ne hji]
        change (if L i (p i) = S then score v S
          (win i (L i (p i)) (Function.update y i z i) (Function.update y i z)) else 0) = g z y
        simp only [h,if_true,Function.update_self,hw,g]
      rw [eq]
      simp only [f,h,if_true,u]
      rw [← avg_bind t (fun a => reply L a.isLt d p i) (fun z => (d p).avg (g z))]
      rw [← Law.avg_const (bidLaw L t d p i) ε,← Law.add]
      apply Law.mono
      intro z
      have hs := hb p _ (pay_mono i S z v)
      rw [Law.add,Law.add] at hs
      unfold g
      linarith [he p]
    simp [f,u,won,outcome,h]
  rw [jointLaw,avg_bind]
  simp only [avg_map]
  have q := P.mono hpoint
  rw [Law.add] at q
  have eq (p : Profile n N) :
      (if L i (p i) = S then gain t - ε else 0) + u p =
        (if L i (p i) = S then gain t else 0) := by
    unfold u
    split <;> ring
  refine le_of_add_le_add_right (a:=P.avg u) ?_
  rw [← Law.add]
  exact le_trans (le_of_eq (P.congr eq)) (r.trans q)

def scale (t : Law (Fin N)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : Law (Fin N) :=
  t.bind fun a => (blend 0 1 r hr hr').map fun x => if x = 0 then 0 else a

lemma scale_avg (t : Law (Fin N)) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (f : Fin N → ℝ) (hf : f 0 = 0) :
    (scale t hr hr').avg f = r * t.avg f := by
  simp only [scale,avg_bind,avg_map,avg_blend,if_true,one_ne_zero,if_false,hf,
    mul_zero,zero_add,Law.smul]

lemma reduce (t : Law (Fin N)) (hN : 1 < N) (ht : mass t * D ≤ (N:ℝ)-1)
    (a : ℝ) (ha : a < gain t) :
    ∃ s : Law (Fin N), mass s * D < (N:ℝ)-1 ∧ a < gain s := by
  have hn : 0 < (N:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hN)
  rcases lt_or_ge a 0 with h|h
  · refine ⟨point 0,?_,?_⟩
    · simpa [mass] using hn
    simpa [gain,HalfAuction.rate] using h
  have hg : 0 < gain t := h.trans_lt ha
  obtain ⟨r,hr,hr'⟩ := exists_between ((div_lt_one hg).mpr ha)
  have h0 := (div_nonneg h hg.le).trans hr.le
  refine ⟨scale t h0 hr'.le,?_,?_⟩
  · rw [mass,scale_avg _ _ _ _ (by simp),mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht h0) (by nlinarith)
  rw [gain,scale_avg _ _ _ _ (by simp [HalfAuction.rate])]
  exact (div_lt_iff₀ hg).mp hr

end HalfOrbit
end

open HalfOrbit HalfAuction HalfAuction.Law Finset

theorem half_bundle_lottery_sparse_rotations {n N m D : ℕ} (hN : 1 < N)
    (v p : Fin n → Finset (Fin m) → ℝ) (L : Fin n → Fin N → Finset (Fin m))
    (t : Fin N → ℝ) (ht : t ∈ Lottery ℝ (Fin N))
    (hD : (∑ k, t k * k.val) * D ≤ (N : ℝ) - 1)
    (hp : ∀ i, p i ∈ Lottery ℝ (Finset (Fin m)))
    (hlaw : ∀ i S, p i S = ∑ a, if L i a = S then (N : ℝ)⁻¹ else 0)
    (hl : ∀ i a b e, e ∈ L i a → e ∈ L i b → a = b)
    (hs : ∀ e, (univ.filter fun j => ∃ a, e ∈ L j a).card ≤ D + 2)
    (hv : ∀ i A B, v i (A ∪ B) ≤ v i A + v i B) :
    half_bundle_lottery v p (∑ k, t k * (k.val / ((k.val : ℝ)+1))) := by
  let : NeZero N := ⟨by omega⟩
  let T := Law.draw ht
  have label (i : Fin n) (S : Lot m) (b : ℝ) :
      (uni (Profile n N)).avg (fun p => if L i (p i) = S then b else 0) = b * p i S := by
    rw [uni_joint i (fun z => if L i z = S then b else 0),hlaw,mul_sum]
    change (∑ z : Fin N, (Fintype.card (Fin N) : ℝ)⁻¹ *
      (if L i z = S then b else 0)) = _
    apply sum_congr rfl
    intro z _
    simp [mul_ite,mul_comm]
  change half_bundle_lottery v p (gain T)
  apply config_law hp
  intro a ha
  obtain ⟨s,hs',has⟩ := HalfOrbit.reduce (D:=D) T hN hD a ha
  obtain ⟨d,hb,he⟩ := bounded L hN hl hs s hs' (sub_pos.mpr has)
  refine ⟨jointLaw L s d,fun i S => ⟨?_,?_⟩⟩
  · rw [jointLaw,avg_bind]
    refine Eq.trans ?_ (by simpa using label i S 1)
    refine Law.congr _ fun p' => ?_
    simp only [avg_map,requested,outcome]
    exact Law.avg_const (advance L s d p') (if L i (p' i) = S then 1 else 0)
  have r := law_score L s d i (v i) (hv i) S hb he
  rwa [label,sub_sub_cancel] at r
