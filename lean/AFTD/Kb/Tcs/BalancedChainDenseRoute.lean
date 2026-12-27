import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# balanced_chain_dense_route

Topic: combinatorics   Node: 58d319a26fcb

Provenance: helper lemma. Toward balanced_chain_quadratic, OP-4444, size gap in §7 of arXiv:2612.39219. Deterministic part of the reduction from joint probability bounds to density near a serving path.

Suppose a nonnegative measure of total mass at least one half on signings of n>0 labels satisfies the eight-rank probability bound with coefficient K for a family of at most C n² states. Fix S≥10^12 greater than 1024 C K (10^12)^104. There is a signing of positive mass for which every serving chain in the family, at every rank and every integer scale s≥S, has at least n²/s^16 family states within symmetric difference n/(10^9 s) of its state.
-/

open Finset in
set_option maxHeartbeats 2400000 in
theorem balanced_chain_eight_positions {n s : ℕ} (hs : 1000000000000 ≤ s)
    (big : s^16 < n^2) (a : Fin (n+1)) :
    let L := n / (1000000000000*s)
    n ≤ 2*L*(1000000000000*s) ∧
      ∃ f : (Fin 8 → Fin L) → Fin 8 → Fin (n+1), Function.Injective f ∧
        ∀ x, Monotone (f x) ∧
          (∀ j, (f x j).val % 2 = 0 ∧ n ≤ (1000000000000*s)*(f x j).val ∧
            n ≤ (1000000000000*s)*(n-(f x j).val) ∧
            4000000000*s*((f x j).val-a.val + (a.val-(f x j).val)) ≤ n) ∧
          ∀ j k, j < k → n ≤ (1000000000000*s)*((f x k).val-(f x j).val) := by
  have h8 : s^8 < n := by
    by_contra! bad
    have weak : n^2 ≤ s^16 := by
      calc
        n^2 ≤ (s^8)^2 := Nat.pow_le_pow_left bad 2
        _ = s^16 := by ring
    exact (not_le_of_gt big) weak
  let D := 1000000000000*s
  have hd : 80 ≤ D := by unfold D; omega
  have hd0 : 0 < D := by omega
  have hdn : D ≤ n := by
    calc
      D ≤ s*s := Nat.mul_le_mul_right s hs
      _ = s^2 := (sq s).symm
      _ ≤ s^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ n := h8.le
  let L := n / D
  have hl : 0 < L := by
    change 1 ≤ n / D
    exact (Nat.le_div_iff_mul_le hd0).mpr (by simpa using hdn)
  have floorEq : n % D + D*L = n := Nat.mod_add_div n D
  have budget : D*L ≤ n := by omega
  have room : 80*L ≤ n := (Nat.mul_le_mul_right L hd).trans budget
  have cover : n < D*(2*L) := by
    have hr := Nat.mod_lt n hd0
    have hu : D ≤ D*L := Nat.le_mul_of_pos_right D hl
    rw [mul_left_comm D 2 L]
    omega
  have enough (t : ℕ) (ht : 2*L ≤ t) : n ≤ D*t :=
    cover.le.trans (Nat.mul_le_mul_left D ht)
  let u := min (a.val/2) (n/2 - 40*L)
  have left : 2*u ≤ a.val := by unfold u; omega
  have right : 2*u + 80*L ≤ n := by unfold u; omega
  have near : a.val ≤ 2*u + 81*L := by unfold u; omega
  let pos (x : Fin 8 → Fin L) (j : Fin 8) :=
    2*(u+(4*j.val+2)*L+(x j).val)
  have bounds (x : Fin 8 → Fin L) (j : Fin 8) :
      2*u + 4*L ≤ pos x j ∧ pos x j ≤ 2*u + 62*L := by
    have hmin : 2*L ≤ (4*j.val+2)*L := Nat.mul_le_mul_right L (by omega)
    have hmax : (4*j.val+2)*L ≤ 30*L := Nat.mul_le_mul_right L (by omega)
    have hx := (x j).isLt
    unfold pos
    omega
  let f (x : Fin 8 → Fin L) (j : Fin 8) : Fin (n+1) :=
    ⟨pos x j,by have h := bounds x j; omega⟩
  have gap (x : Fin 8 → Fin L) (j k : Fin 8) (hjk : j < k) :
      2*L ≤ (f x k).val - (f x j).val := by
    have hlt : j.val < k.val := hjk
    have hblocks : (4*j.val+2)*L + 4*L ≤ (4*k.val+2)*L := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right L (by omega)
    have hx := (x j).isLt
    change 2*L ≤ pos x k - pos x j
    unfold pos
    omega
  refine ⟨?_,f,?_,?_⟩
  · rw [mul_comm (2*L)]
    exact cover.le
  · intro x y he
    funext j
    apply Fin.ext
    have eq := congrArg Fin.val (congrFun he j)
    change pos x j = pos y j at eq
    unfold pos at eq
    omega
  · intro x
    refine ⟨?_,?_,?_⟩
    · intro j k hjk
      rcases lt_or_eq_of_le hjk with h|h
      · have g := gap x j k h
        change (f x j).val ≤ (f x k).val
        omega
      · exact le_of_eq (congrArg (f x) h)
    · intro j
      have h : 2*u + 4*L ≤ (f x j).val ∧ (f x j).val ≤ 2*u + 62*L := bounds x j
      refine ⟨?_,enough _ (by omega),enough _ (by omega),?_⟩
      · change 2*(u+(4*j.val+2)*L+(x j).val) % 2 = 0
        omega
      · have close : (f x j).val-a.val + (a.val-(f x j).val) ≤ 250*L := by omega
        calc
          _ ≤ 4000000000*s*(250*L) := Nat.mul_le_mul_left _ close
          _ = D*L := by unfold D; ring
          _ ≤ n := budget
    · intro j k hjk
      exact enough _ (gap x j k hjk)

open Finset in
set_option maxHeartbeats 2000000 in
theorem balanced_chain_tuple_count {α : Type} [DecidableEq α]
    (F : Finset α) (T : Finset (Fin 8 → α)) (R : α → Finset α) (B : ℕ)
    (bound : ∀ x, (R x).card ≤ B)
    (contained : ∀ f ∈ T, f 0 ∈ F ∧ ∀ i, f i ∈ R (f 0)) :
    T.card ≤ F.card * B^7 := by
  classical
  have one (x : α) : (T.filter fun f => f 0 = x).card ≤ B^7 := by
    let S := T.filter fun f => f 0 = x
    let code (f : ↥S) (i : Fin 7) : ↥(R x) :=
      ⟨f.val i.succ, by
        obtain ⟨ft,fx⟩ := mem_filter.mp f.property
        have h := (contained f.val ft).2 i.succ
        rw [fx] at h
        exact h⟩
    have inj : Function.Injective code := by
      intro f g e
      apply Subtype.ext
      funext i
      refine Fin.cases (motive := fun t => f.val t = g.val t) ?_ (fun j => ?_) i
      · exact (mem_filter.mp f.property).2.trans (mem_filter.mp g.property).2.symm
      · exact congrArg Subtype.val (congrFun e j)
    have h := Fintype.card_le_of_injective code inj
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h
    exact h.trans (Nat.pow_le_pow_left (bound x) 7)
  have count : (∑ x ∈ F, (T.filter fun f => f 0 = x).card) = T.card := by
    rw [sum_card_fiberwise_eq_card_filter T F (fun f => f 0), filter_true_of_mem]
    exact fun f hf => (contained f hf).1
  calc
    T.card = ∑ x ∈ F, (T.filter fun f => f 0 = x).card := count.symm
    _ ≤ ∑ _x ∈ F, B^7 := sum_le_sum fun x _ => one x
    _ = F.card * B^7 := by rw [sum_const, smul_eq_mul]

open Finset in
theorem balanced_chain_weighted_incidence {α β : Type} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (T : Finset β) (μ : α → ℝ) (R : α → β → Prop)
    [dec : ∀ x, DecidablePred (R x)] (L : ℕ) (B : ℝ)
    (pos : ∀ x ∈ V, 0 ≤ μ x)
    (many : ∀ x ∈ V, L ≤ (T.filter (R x)).card)
    (few : ∀ y ∈ T, (∑ x ∈ V.filter (fun x => R x y), μ x) ≤ B) :
    (L : ℝ) * (∑ x ∈ V, μ x) ≤ (T.card : ℝ)*B := by
  calc
    (L : ℝ) * (∑ x ∈ V, μ x) = ∑ x ∈ V, (L : ℝ) * μ x := by rw [mul_sum]
    _ ≤ ∑ x ∈ V, ∑ _y ∈ T.filter (R x), μ x := by
      apply sum_le_sum
      intro x hx
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast many x hx) (pos x hx)
    _ = ∑ y ∈ T, ∑ x ∈ V.filter (fun x => R x y), μ x := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _y ∈ T, B := sum_le_sum few
    _ = (T.card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]

open Finset in
set_option maxHeartbeats 2200000 in
theorem balanced_chain_heavy_scale {α : Type} [DecidableEq α]
    (V : Finset α) (μ : α → ℝ) (_p : ∀ x ∈ V, 0 ≤ μ x)
    (one : 1 ≤ 2 * (∑ x ∈ V, μ x))
    (S : ℕ) (pos : 1 ≤ S) (f : α → ℕ) (high : ∀ x ∈ V, S ≤ f x) :
    ∃ s : ℕ, S ≤ s ∧ 1 ≤ (4 : ℝ)*(s : ℝ)^2*(∑ x ∈ V.filter (fun x => f x = s), μ x) := by
  let N := V.sup f + S + 1
  have sn : S ≤ N := by unfold N; omega
  have maps (x : α) (hx : x ∈ V) : f x ∈ Ico S N := by
    have le : f x ≤ V.sup f := Finset.le_sup hx
    exact mem_Ico.mpr ⟨high x hx,by unfold N; omega⟩
  let weight := fun s : ℕ => ∑ x ∈ V.filter (fun x => f x = s), μ x
  have total : (∑ s ∈ Ico S N, weight s) = ∑ x ∈ V, μ x := by
    exact sum_fiberwise_of_maps_to (g := f) maps μ
  let g := fun s : ℕ => (-1 : ℝ) / (s : ℝ)
  by_contra bad
  have small (s : ℕ) (hs : s ∈ Ico S N) :
      2 * weight s ≤ g (s+1) - g s := by
    have lo := (mem_Ico.mp hs).1
    have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast pos.trans lo
    have hs0 : 0 < (s : ℝ) := by linarith
    have raw : (4 : ℝ) * (s : ℝ)^2 * weight s < 1 :=
      lt_of_not_ge (fun e => bad ⟨s,lo,e⟩)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2 * (s : ℝ)^2 by positivity)
    calc
      _ = (4 : ℝ) * (s : ℝ)^2 * weight s := by ring
      _ ≤ 1 := raw.le
      _ ≤ 2 * (s : ℝ)^2 * (g (s+1) - g s) := by
        dsimp only [g]
        push_cast
        field_simp
        nlinarith
  have h := sum_le_sum small
  rw [← mul_sum, total, sum_Ico_sub g sn] at h
  have gN : g N < 0 := by
    have np : 0 < N := by omega
    exact div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) (by positivity : (0:ℝ) < N)
  have gS : -1 ≤ g S := by
    have hs : (1 : ℝ) ≤ S := by exact_mod_cast pos
    exact (le_div_iff₀ (show 0 < (S : ℝ) by linarith)).mpr (by linarith)
  linarith only [h,gN,gS,one]

open Finset in
set_option maxHeartbeats 1500000 in
theorem balanced_chain_eight_cost {n s D C K L B : ℕ} {x : ℝ}
    (np : 0 < n) (sp : 1 ≤ s)
    (cut : n ≤ 2*L*(D*s)) (bs : s^16*B ≤ n^2)
    (heavy : 1 ≤ 4*(s : ℝ)^2*x)
    (cost : (L : ℝ)^8 * x ≤
        ((C : ℝ)*n^2)*B^7*((K : ℝ)*(D*s : ℝ)^96/(n : ℝ)^8)) :
    s ≤ 1024*C*K*D^104 := by
  have n0 : 0 < (n:ℝ) := by exact_mod_cast np
  have s1 : 1 ≤ (s:ℝ) := by exact_mod_cast sp
  have s0 : 0 < (s:ℝ) := by linarith
  have x0 : 0 ≤ x := by
    by_contra! h
    have t := mul_neg_of_pos_of_neg (by positivity : 0 < 4*(s:ℝ)^2) h
    linarith
  have cut' : (n:ℝ) ≤ 2*L*((D:ℝ)*s) := by exact_mod_cast cut
  have bs' : (s:ℝ)^16*B ≤ (n:ℝ)^2 := by exact_mod_cast bs
  have cost' : (L:ℝ)^8*x*(n:ℝ)^8 ≤
      ((C:ℝ)*n^2)*B^7*((K:ℝ)*(D*s:ℝ)^96) := by
    rw [← mul_div_assoc] at cost
    exact (le_div_iff₀ (by positivity)).mp cost
  have bound : (s:ℝ)^6 ≤ 1024*C*K*(D:ℝ)^104 := by
    apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ)^106*(n:ℝ)^16 by positivity)
    calc
      _ = 1 * (n:ℝ)^8 * ((s:ℝ)^112*(n:ℝ)^8) := by ring
      _ ≤ 4*(s:ℝ)^2*x * (2*L*((D:ℝ)*s))^8 * ((s:ℝ)^112*(n:ℝ)^8) := by
        gcongr
      _ = (4*(s:ℝ)^2*(2*(D:ℝ)*s)^8*(s:ℝ)^112)*((L:ℝ)^8*x*(n:ℝ)^8) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cost' (by positivity : (0:ℝ) ≤
        4*(s:ℝ)^2*(2*(D:ℝ)*s)^8*(s:ℝ)^112)
      _ = (1024*(C:ℝ)*K*(D:ℝ)^104*(s:ℝ)^106*(n:ℝ)^2)*((s:ℝ)^16*B)^7 := by ring
      _ ≤ (1024*(C:ℝ)*K*(D:ℝ)^104*(s:ℝ)^106*(n:ℝ)^2)*((n:ℝ)^2)^7 := by
        gcongr
      _ = _ := by ring
  have le : (s:ℝ) ≤ (s:ℝ)^6 := by
    simpa using pow_le_pow_right₀ s1 (by decide : 1 ≤ 6)
  exact_mod_cast le.trans bound

open Finset in
set_option maxHeartbeats 3600000 in
theorem balanced_chain_dense_route {n C K S : ℕ} (np : 0 < n)
    (start : 1000000000000 ≤ S) (limit : 1024*C*K*1000000000000^104 < S)
    (F : Finset (Finset (Fin n))) (size : F.card ≤ C*n^2)
    (μ : Finset (Fin n) → ℝ) (pos : ∀ Z, 0 ≤ μ Z) (one : 1 ≤ 2 * (∑ Z, μ Z))
    (law : ∀ s : ℕ, 0 < s →
          ∀ A : Fin 8 → Finset (Fin n), Monotone A →
          (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧
            n ≤ s*(A j).card ∧ n ≤ s*(n-(A j).card) ∧
            n^2 ≤ s^16 * (F.filter (fun B =>
              1000000000*s*((B \ A j).card + (A j \ B).card) ≤ n)).card) →
          (∀ j k, j < k → n ≤ s*((A k).card - (A j).card)) →
          (n : ℝ)^8 *
            (∑ Z ∈ univ.filter (fun Z : Finset (Fin n) =>
              ∀ j, 2*(A j ∩ Z).card = (A j).card), μ Z) ≤ (K : ℝ) * (s : ℝ)^96) :
    ∃ Z, 0 < μ Z ∧ ∀ A : Fin (n+1) → Finset (Fin n), Monotone A →
      (∀ i, A i ∈ F ∧ (A i).card = i.val ∧
        i.val ≤ 2*(A i ∩ Z).card + 1 ∧ 2*(A i ∩ Z).card ≤ i.val + 1) →
      ∀ i, ∀ s ≥ S, n^2 ≤ s^16 * (F.filter (fun B =>
        1000000000*s*((B \ A i).card + (A i \ B).card) ≤ n)).card := by
  classical
  let dist (P Q : Finset (Fin n)) := (P \ Q).card + (Q \ P).card
  let ball (s : ℕ) (P : Finset (Fin n)) := F.filter fun B => 1000000000*s*dist B P ≤ n
  let serves (Z : Finset (Fin n)) (A : Fin (n+1) → Finset (Fin n)) :=
    Monotone A ∧ ∀ i, A i ∈ F ∧ (A i).card = i.val ∧
        i.val ≤ 2*(A i ∩ Z).card + 1 ∧ 2*(A i ∩ Z).card ≤ i.val + 1
  let bad (Z : Finset (Fin n)) (s : ℕ) :=
    ∃ A, serves Z A ∧ ∃ i, s^16*(ball s (A i)).card < n^2
  have small {Z s} (h : bad Z s) : s^16 < n^2 := by
    obtain ⟨A,hA,i,lt⟩ := h
    have ai : A i ∈ ball s (A i) :=
      mem_filter.mpr ⟨(hA.2 i).1,by simp [dist]⟩
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (card_pos.mpr ⟨_,ai⟩)) lt
  by_contra! no
  let V := univ.filter (fun Z => 0 < μ Z)
  have chooseScale (Z) (hz : Z ∈ V) : ∃ s, S ≤ s ∧ bad Z s ∧ ¬bad Z (1000000000000*s) := by
    let W := (range (n^2+1)).filter (fun s => S ≤ s ∧ bad Z s)
    have incl {s} (hs : S ≤ s) (hb : bad Z s) : s ∈ W := by
      have le := Nat.pow_le_pow_right (by omega : 0 < s) (by decide : 1 ≤ 16)
      rw [pow_one] at le
      exact mem_filter.mpr ⟨mem_range.mpr (by have := small hb; omega),hs,hb⟩
    obtain ⟨A,hA,h,i,s,hs,lt⟩ := no Z (mem_filter.mp hz).2
    have nb : W.Nonempty := ⟨s,incl hs ⟨A,⟨hA,h⟩,i,lt⟩⟩
    let u := W.max' nb
    obtain ⟨us,bu⟩ := (mem_filter.mp (W.max'_mem nb)).2
    refine ⟨u,us,bu,fun h => ?_⟩
    have ux : S ≤ u := us
    have g : 1000000000000*u ≤ u := W.le_max' _ (incl (by omega) h)
    omega
  choose! pick picks using chooseScale
  have eqV : (∑ Z ∈ V, μ Z) = ∑ Z, μ Z := by
    apply sum_subset (filter_subset _ _)
    intro Z h hz
    exact le_antisymm (le_of_not_gt fun u => hz (mem_filter.mpr ⟨h,u⟩)) (pos Z)
  obtain ⟨s,ss,heavy⟩ := balanced_chain_heavy_scale V μ (fun Z _ => pos Z)
    (by rw [eqV]; exact one) S (by omega) pick (fun Z hz => (picks Z hz).1)
  let W := V.filter (fun Z => pick Z = s)
  let t := 1000000000000*s
  let L := n / t
  have sp : 1000000000000 ≤ s := le_trans start ss
  have tp : 0 < t := by unfold t; omega
  have level (Z) (hz : Z ∈ W) : bad Z s ∧ ¬bad Z t := by
    obtain ⟨v,e⟩ := mem_filter.mp hz
    simpa only [e] using (picks Z v).2
  have ne : W.Nonempty := by
    by_contra! h
    change 1 ≤ 4*(s : ℝ)^2*(∑ Z ∈ W, μ Z) at heavy
    norm_num [h] at heavy
  obtain ⟨Z₀,hz₀⟩ := ne
  have big := small (level Z₀ hz₀).1
  have cut : n ≤ 2*L*t := (balanced_chain_eight_positions sp big 0).1
  let B := n^2 / s^16
  let R (P : Finset (Fin n)) := F.filter fun X => 2000000000*s*dist X P ≤ n
  let U (P : Finset (Fin n)) := if (R P).card ≤ B then R P else ∅
  let good (A : Fin 8 → Finset (Fin n)) :=
    Monotone A ∧
      (∀ j, A j ∈ F ∧ (A j).card % 2 = 0 ∧ n ≤ t*(A j).card ∧
        n ≤ t*(n-(A j).card) ∧ n^2 ≤ t^16 * (ball t (A j)).card) ∧
      (∀ j k, j < k → n ≤ t*((A k).card - (A j).card)) ∧
      ∀ j, A j ∈ U (A 0)
  let T := univ.filter good
  have tc : T.card ≤ C*n^2 * B^7 := by
    refine le_trans (balanced_chain_tuple_count F T U B ?_ ?_) (Nat.mul_le_mul_right _ size)
    · intro X
      unfold U
      split
      · assumption
      · simp
    intro f hf
    obtain ⟨_,val,_,inc⟩ := (mem_filter.mp hf).2
    exact ⟨(val 0).1,inc⟩
  have tri (X Y Z : Finset (Fin n)) : dist X Z ≤ dist X Y + dist Y Z := by
    have h (P Q R' : Finset (Fin n)) :
        (P \ R').card ≤ (P \ Q).card + (Q \ R').card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro i hi
      simp only [mem_sdiff,mem_union] at hi ⊢
      tauto
    unfold dist
    have := h X Y Z
    have := h Z Y X
    omega
  let hit (Z : Finset (Fin n)) (A : Fin 8 → Finset (Fin n)) :=
    ∀ j, 2*(A j ∩ Z).card = (A j).card
  have many (Z) (hz : Z ∈ W) : L^8 ≤ (T.filter (hit Z)).card := by
    obtain ⟨⟨A,hA,i,thin⟩,thick⟩ := level Z hz
    have ma := hA.1
    have val := hA.2
    obtain ⟨f,inj,props⟩ := (balanced_chain_eight_positions sp big i).2
    let code (x : Fin 8 → Fin L) := A ∘ f x
    have ci : Function.Injective code := by
      intro x y eq
      apply inj
      funext j
      apply Fin.ext
      rw [← (val (f x j)).2.1,← (val (f y j)).2.1]
      exact congrArg Finset.card (congrFun eq j)
    have sub : univ.image code ⊆ T.filter (hit Z) := by
      intro g hg
      obtain ⟨x,_,rfl⟩ := mem_image.mp hg
      obtain ⟨m,room,gap⟩ := props x
      have shape (j) : (code x j).card = (f x j).val := (val _).2.1
      have close (j) : 4000000000*s*dist (code x j) (A i) ≤ n := by
        have bound := (room j).2.2.2
        have eq : dist (code x j) (A i) =
            (f x j).val-i.val + (i.val-(f x j).val) := by
          unfold dist
          rcases le_total (f x j) i with le|le
          · have ins : code x j ⊆ A i := ma le
            rw [sdiff_eq_empty_iff_subset.mpr ins,card_empty,card_sdiff_of_subset ins,
              (val i).2.1,shape j,Nat.sub_eq_zero_of_le (show (f x j).val ≤ i.val from le)]
          · have ins : A i ⊆ code x j := ma le
            rw [sdiff_eq_empty_iff_subset.mpr ins,card_empty,card_sdiff_of_subset ins,
              (val i).2.1,shape j,Nat.sub_eq_zero_of_le (show i.val ≤ (f x j).val from le)]
        rw [eq]
        exact bound
      have light : (R (code x 0)).card ≤ B := by
        have inc : R (code x 0) ⊆ ball s (A i) := by
          intro X hx
          obtain ⟨xF,d0⟩ := mem_filter.mp hx
          refine mem_filter.mpr ⟨xF,?_⟩
          have tr := tri X (code x 0) (A i)
          have e := Nat.mul_le_mul_left (1000000000*s) tr
          rw [mul_add (1000000000*s) (dist X (code x 0)) (dist (code x 0) (A i))] at e
          have c := close 0
          simp only [Nat.mul_assoc] at d0 c
          simp only [Nat.mul_assoc] at e ⊢
          omega
        apply le_trans (card_le_card inc)
        apply (Nat.le_div_iff_mul_le (by positivity : 0 < s^16)).mpr
        rw [Nat.mul_comm]
        exact thin.le
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ma.comp m,?_,?_,?_⟩,?_⟩
      · intro j
        obtain ⟨a,b,c,_⟩ := room j
        refine ⟨(val (f x j)).1,by rw [shape]; exact a,by rw [shape]; exact b,
          by rw [shape]; exact c,?_⟩
        exact le_of_not_gt fun l => thick ⟨A,hA,f x j,l⟩
      · intro j k jk
        rw [shape,shape]
        exact gap j k jk
      · intro j
        unfold U
        rw [if_pos light]
        refine mem_filter.mpr ⟨(val (f x j)).1,?_⟩
        have tr := tri (code x j) (A i) (code x 0)
        rw [show dist (A i) (code x 0) = dist (code x 0) (A i) from Nat.add_comm _ _] at tr
        have e := Nat.mul_le_mul_left (2000000000*s) tr
        rw [mul_add (2000000000*s) (dist (code x j) (A i)) (dist (code x 0) (A i))] at e
        have c := close 0
        have cj := close j
        simp only [Nat.mul_assoc] at c cj e ⊢
        omega
      · intro j
        obtain ⟨_,sz,lo,hi⟩ := val (f x j)
        have mod := (room j).1
        rw [shape]
        change 2*(A (f x j) ∩ Z).card = (f x j).val
        omega
    have bound := card_le_card sub
    rw [card_image_of_injective _ ci,card_univ,Fintype.card_fun,Fintype.card_fin,
      Fintype.card_fin] at bound
    exact bound
  have n0 : (0:ℝ) < n := by exact_mod_cast np
  have few (g) (hg : g ∈ T) : (∑ Z ∈ W.filter (fun Z => hit Z g), μ Z) ≤
      (K:ℝ)*(t:ℝ)^96/(n:ℝ)^8 := by
    obtain ⟨m,r,h,_⟩ := (mem_filter.mp hg).2
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg n0.le 8))
      (law t tp g m r h)
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun Z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
    exact fun Z _ _ => pos Z
  have raw := balanced_chain_weighted_incidence W T μ hit (L^8)
    ((K:ℝ)*(t:ℝ)^96/(n:ℝ)^8) (fun Z _ => pos Z) many few
  have card : (T.card:ℝ) ≤ (C:ℝ)*(n:ℝ)^2*(B:ℝ)^7 := by exact_mod_cast tc
  have main := raw.trans (mul_le_mul_of_nonneg_right card (by positivity))
  rw [Nat.cast_pow] at main
  have bs : s^16*B ≤ n^2 := Nat.mul_div_le _ _
  unfold t at main cut
  push_cast at main
  have le := balanced_chain_eight_cost np (by omega : 1 ≤ s) cut bs heavy main
  exact limit.not_ge (ss.trans le)
