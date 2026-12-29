import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.ExistsPermWithPrefixEqTake

/-!
# ejr_ranking_sqrt_loss

Topic: social_choice   Node: 89c4e4daddaf

Provenance: original. Related work: OP-22, IN-3380. Approximation toward arXiv:2007.01795 §7.1 Q2, for arbitrary prefixes. Compare arXiv:1612.01434 on proportional rankings, arXiv:1810.08799 on the proportionality degree and arXiv:2612.41297 p. 23. Vary the fraction of the accumulated credit paid after each approval count. Experiments 91335 and 91376 test the bound and reveal an EJR failure with two parties for this specific procedure. Only the stated bound and JR are claimed.

For any approval profile with n positive voters and m candidates there is a permutation assigning ranks to candidates so that for every natural k ≤ m, with W the candidates of rank below k, both conditions hold. Every group that is 1-cohesive at k has a voter approving at least one member of W. For every nonempty voter group G whose members all approve some one candidate outside W, write q = k|G|/n as a real number. The sum over voters in G of their approval counts in W is at least |G| times (q + 2 − √(6q+6)).
-/

namespace EJRFunding
open Finset
noncomputable section

private def u (h : ℕ) : ℝ := if h = 0 then 1 else 1 + Real.sqrt ((2*h+1)/3)

private lemma usq (h : ℕ) (hp : h ≠ 0) : (u h - 1)^2 = (2*h+1)/3 := by
  rw [u, if_neg hp, add_sub_cancel_left, Real.sq_sqrt (by positivity)]

private lemma two (h : ℕ) (hp : h ≠ 0) : 2 ≤ u h := by
  have h1 : (1:ℝ) ≤ h := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hp)
  have e := usq h hp
  have b : 1 ≤ u h := by unfold u; rw [if_neg hp]; exact le_add_of_nonneg_right (by positivity)
  nlinarith

private lemma one (h : ℕ) : 1 ≤ u h := by
  by_cases e : h = 0
  · simp [e,u]
  linarith [two h e]

private lemma pos (h : ℕ) : 0 < u h := lt_of_lt_of_le zero_lt_one (one h)

private lemma mono (h : ℕ) : u h ≤ u (h+1) := by
  by_cases e : h = 0
  · rw [e]; exact (show u 0 = 1 by simp [u]).le.trans (one 1)
  rw [u, u, if_neg e, if_neg (Nat.succ_ne_zero h)]
  exact add_le_add le_rfl (Real.sqrt_le_sqrt (by push_cast; linarith))

private lemma rates (h : ℕ) :
    2*u (h+1) ≤ (1 + (u (h+1) - u h)) * (u h*u (h+1) - (u h - 1)^2) := by
  by_cases e : h = 0
  · norm_num [e,u]
  have eq := usq h e
  have eq' := usq (h+1) (Nat.succ_ne_zero h)
  push_cast at eq'
  have nn := mul_nonneg (sub_nonneg.mpr (two h e)) (sq_nonneg (u (h+1) - u h))
  linarith only [eq,eq',nn,sq_nonneg (u (h+1) - u h)]

private def pot (h : ℕ) (z : ℝ) : ℝ := h + u h - 1 + 2*z - z^2/(2*u h)

private lemma spend (h : ℕ) (z : ℝ) :
    pot h z ≤ pot (h+1) (z - z/u h) := by
  have e : ∀ y : ℝ, pot h (u h*y) ≤ pot (h+1) ((u h-1)*y) := by
    intro y
    have a := pos h
    have b := pos (h+1)
    have c : 0 < 1 + (u (h+1) - u h) := by linarith [mono h]
    have ed : (u h*y)^2/(2*u h) = u h*y^2/2 := by field_simp
    unfold pot
    push_cast
    rw [ed]
    rw [le_sub_iff_add_le, add_comm _ (_ / _), ← le_sub_iff_add_le,
      div_le_iff₀ (by positivity : 0 < 2*u (h+1))]
    apply le_of_mul_le_mul_left _ c
    linarith only [mul_le_mul_of_nonneg_right (rates h) (sq_nonneg y),
      mul_nonneg b.le (sq_nonneg (1+(u (h+1)-u h)-y))]
  have ey : u h * (z/u h) = z := mul_div_cancel₀ _ (pos h).ne'
  simpa only [sub_mul, one_mul, ey] using e (z/u h)

private lemma tick (h : ℕ) {z d : ℝ} (_hd : 0 ≤ d) :
    pot h z + d*(2-(z+d)/u h) ≤ pot h (z+d) := by
  unfold pot
  have := pos h
  field_simp
  nlinarith [sq_nonneg d]

private lemma cap (h : ℕ) (z : ℝ) :
    pot h z ≤ h + 1 + Real.sqrt (6*h+3) + 2*(z/u h-1) := by
  have a := pos h
  have sq := sq_nonneg (z - 2*(u h - 1))
  have e : pot h z ≤ h + 3*u h - 3 + 2/u h + 2*(z/u h-1) := by
    unfold pot
    field_simp
    linarith only [sq]
  apply e.trans
  by_cases hz : h = 0
  · have v := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have w := Real.sqrt_nonneg (3:ℝ)
    norm_num [hz,u]
    nlinarith
  have low := two h hz
  have v : 3*(u h - 1) ≤ Real.sqrt (6*h+3) := by
    nlinarith only [usq h hz,Real.sq_sqrt (by positivity : (0:ℝ) ≤ 6*h+3),
      Real.sqrt_nonneg (6*(h:ℝ)+3), low]
  linarith [(div_le_one a).mpr low]

variable {n m : ℕ}
private def hit (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (i : Fin n) :=
  (A i ∩ W).card
private def supV (A : Fin n → Finset (Fin m)) (c : Fin m) :=
  univ.filter fun i => c ∈ A i
private def bid (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (x : Fin n → ℝ) (i : Fin n) :=
  x i / u (hit A W i)
private def total (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (x : Fin n → ℝ)
    (G : Finset (Fin n)) := ∑ i ∈ G, bid A W x i
private def bank (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (x : Fin n → ℝ)
    (G : Finset (Fin n)) := ∑ i ∈ G, pot (hit A W i) (G.card*x i)
private def live (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) :=
  univ.filter fun c => c ∉ W ∧ (supV A c).Nonempty

private structure OK (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) (x : Fin n → ℝ)
    (t : ℝ) : Prop where
  nn : ∀ i, 0 ≤ x i
  tn : 0 ≤ t
  cost : (W.card:ℝ) + ∑ i, x i ≤ n*t
  virgin : ∀ i, hit A W i = 0 → x i = t
  bound : ∀ c ∉ W, total A W x (supV A c) ≤ 1
  grow : ∀ c ∉ W, ∀ G ⊆ supV A c, (G.card:ℝ)^2 * t ≤ bank A W x G

private def safe (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) :=
  (live A W).Nonempty → ∃ x t, OK A W x t

private lemma smaller {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} {x : Fin n → ℝ}
    {G T : Finset (Fin n)} (nn : ∀ i, 0 ≤ x i) (sub : G ⊆ T) :
    total A W x G ≤ total A W x T :=
  sum_le_sum_of_subset_of_nonneg sub fun i _ _ => div_nonneg (nn i) (pos _).le

private lemma wait {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} {x : Fin n → ℝ}
    {t : ℝ} (ok : OK A W x t) (ne : (live A W).Nonempty) :
    ∃ c ∉ W, ∃ d : ℝ, 0 ≤ d ∧
    total A W (fun i => x i+d) (supV A c) = 1 ∧
    ∀ e ∉ W, total A W (fun i => x i+d) (supV A e) ≤ 1 := by
  classical
  let r := fun c => ∑ i ∈ supV A c, (1:ℝ)/u (hit A W i)
  let time := fun c => (1 - total A W x (supV A c))/r c
  have plus (c) (d : ℝ) :
      total A W (fun i => x i+d) (supV A c) = total A W x (supV A c) + d*r c := by
    simp only [total,bid,r,add_div,sum_add_distrib,mul_sum,← mul_div_assoc,mul_one]
  have speed (c) (h : (supV A c).Nonempty) : 0 < r c :=
    sum_pos (fun i _ => one_div_pos.mpr (pos _)) h
  obtain ⟨c,hc,minc⟩ := exists_min_image (live A W) time ne
  obtain ⟨miss,s⟩ := (mem_filter.mp hc).2
  refine ⟨c,miss,time c,div_nonneg (sub_nonneg.mpr (ok.bound c miss)) (speed c s).le,?_,?_⟩
  · rw [plus]
    unfold time
    rw [div_mul_cancel₀ _ (speed c s).ne']
    ring
  intro e me
  by_cases p : (supV A e).Nonempty
  · have small := (le_div_iff₀ (speed e p)).mp
      (minc e (mem_filter.mpr ⟨mem_univ _,me,p⟩))
    rw [plus]
    linarith only [small]
  simp [total,not_nonempty_iff_eq_empty.mp p]

private lemma accrue {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} {x : Fin n → ℝ}
    {t d : ℝ} (ok : OK A W x t) (hd : 0 ≤ d) {c} (miss : c ∉ W)
    {G : Finset (Fin n)} (sub : G ⊆ supV A c)
    (b : total A W (fun i => x i+d) (supV A c) ≤ 1) :
    (G.card:ℝ)^2 * (t+d) ≤ bank A W (fun i => x i+d) G := by
  have bound := (smaller (G:=G) (fun i => add_nonneg (ok.nn i) hd) sub).trans b
  let g := (G.card:ℝ)
  have gn : 0 ≤ g := by unfold g; positivity
  have step (i) (_ : i ∈ G) :
      pot (hit A W i) (g*x i) + g*d*(2-g*bid A W (fun j => x j+d) i) ≤
      pot (hit A W i) (g*(x i+d)) := by
    unfold bid
    simpa only [← mul_div_assoc,mul_add] using
      tick (hit A W i) (z:=g*x i) (mul_nonneg gn hd)
  have h := sum_le_sum step
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  change bank A W x G + g*d*(g*2-g*total A W (fun j => x j+d) G) ≤
      bank A W (fun i => x i+d) G at h
  refine le_trans ?_ h
  change g^2 * (t+d) ≤ _
  have gr : g^2*t ≤ bank A W x G := ok.grow c miss G sub
  linarith only [gr,mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg g) hd)]

private lemma progress {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)} {x : Fin n → ℝ}
    {t : ℝ} (ok : OK A W x t) (ne : (live A W).Nonempty) :
    ∃ c ∉ W, ∃ y s, OK A (insert c W) y s := by
  classical
  obtain ⟨c,m,d,hd,paid,avail⟩ := wait ok ne
  let z := fun i => x i+d
  let y := fun i => z i - if c ∈ A i then bid A W z i else 0
  let V := insert c W
  have yes (i) (h : c ∈ A i) : hit A V i = hit A W i + 1 := by
    unfold hit V
    rw [inter_insert_of_mem h,card_insert_of_notMem (fun e => m (mem_inter.mp e).2)]
  have no (i) (h : c ∉ A i) : hit A V i = hit A W i := by
    unfold hit V
    rw [inter_insert_of_notMem h]
  have zn (i) : 0 ≤ z i := add_nonneg (ok.nn i) hd
  have yn (i) : 0 ≤ y i := by
    unfold y
    split
    · exact sub_nonneg.mpr (div_le_self (zn i) (one _))
    · simpa using zn i
  refine ⟨c,m,y,t+d,yn,add_nonneg ok.tn hd,?_,?_,?_,?_⟩
  · have sale : (∑ i, if c ∈ A i then bid A W z i else 0) = 1 := by
      rw [← sum_filter]; exact paid
    unfold y
    rw [sum_sub_distrib,sale,card_insert_of_notMem m,Nat.cast_add,Nat.cast_one]
    unfold z
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [ok.cost]
  · intro i h
    by_cases e : c ∈ A i
    · have h' : hit A V i = 0 := h
      rw [yes i e] at h'
      omega
    have h' : hit A W i = 0 := (no i e).symm.trans h
    simp only [y,if_neg e,sub_zero,z,ok.virgin i h']
  · intro e h
    have m' : e ∉ W := fun a => h (mem_insert_of_mem a)
    refine le_trans ?_ (avail e m')
    unfold total
    apply sum_le_sum
    intro i _
    change y i / u (hit A V i) ≤ z i / u (hit A W i)
    by_cases ci : c ∈ A i
    · rw [yes i ci]
      have yz : y i ≤ z i := by
        unfold y
        rw [if_pos ci]
        exact sub_le_self _ (div_nonneg (zn i) (pos _).le)
      exact div_le_div₀ (zn i) yz (pos _) (mono _)
    rw [no i ci]
    simp [y,ci]
  · intro e h G sub
    have m' : e ∉ W := fun a => h (mem_insert_of_mem a)
    refine le_trans (accrue ok hd m' sub (avail e m')) ?_
    unfold bank
    apply sum_le_sum
    intro i _
    change pot (hit A W i) (G.card * z i) ≤ pot (hit A V i) (G.card * y i)
    by_cases ci : c ∈ A i
    · rw [yes i ci]
      unfold y
      rw [if_pos ci,bid,mul_sub,← mul_div_assoc]
      exact spend _ _
    rw [no i ci]
    simp [y,ci]

private lemma append (A : Fin n → Finset (Fin m)) (W : Finset (Fin m))
    (room : W.card < m) (ok : safe A W) :
    ∃ c ∉ W, safe A (insert c W) := by
  classical
  by_cases ne : (live A W).Nonempty
  · obtain ⟨x,t,o⟩ := ok ne
    obtain ⟨c,miss,y,s,p⟩ := progress o ne
    exact ⟨c,miss,fun _ => ⟨y,s,p⟩⟩
  obtain ⟨c,_,miss⟩ := exists_mem_notMem_of_card_lt_card
    (show W.card < (univ : Finset (Fin m)).card by simpa)
  refine ⟨c,miss,?_⟩
  rintro ⟨e,he⟩
  obtain ⟨h,g⟩ := (mem_filter.mp he).2
  exact (ne ⟨e,mem_filter.mpr ⟨mem_univ _,fun a => h (mem_insert_of_mem a),g⟩⟩).elim

private lemma ranking (A : Fin n → Finset (Fin m)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      safe A (univ.filter fun c => (σ c).val < k) := by
  classical
  suffices build : ∀ r : ℕ, r ≤ m → ∃ L : List (Fin m), L.Nodup ∧ L.length = r ∧
      ∀ k, k ≤ r → safe A (L.take k).toFinset by
    obtain ⟨L,nd,len,s⟩ := build m le_rfl
    obtain ⟨σ,eq⟩ := exists_perm_with_prefix_eq_take L nd len
    exact ⟨σ,fun k hk => by rw [eq k hk]; exact s k hk⟩
  intro r
  induction r with
  | zero =>
    intro _
    refine ⟨[],by simp,rfl,fun k _ _ => ⟨fun _ => 0,0,?_⟩⟩
    constructor <;> simp [bank,hit,pot,u,total,bid]
  | succ r ih =>
    intro rm
    obtain ⟨L,nd,len,s⟩ := ih (by omega)
    have top : safe A L.toFinset := by simpa [← len] using s r le_rfl
    obtain ⟨c,miss,p⟩ := append A L.toFinset (by rw [List.toFinset_card_of_nodup nd,len]; omega) top
    have fresh : c ∉ L := by simpa using miss
    refine ⟨L ++ [c],List.nodup_append.mpr ⟨nd,by simp,by simp; exact fun a ha h => fresh (h ▸ ha)⟩,by simp [len],?_⟩
    intro k hk
    by_cases le : k ≤ r
    · rw [List.take_append_of_le_length (by omega)]
      exact s k le
    rw [List.take_of_length_le (by simp; omega)]
    simpa using p


private lemma invert {q H : ℝ} (qn : 0 ≤ q) (hn : 0 ≤ H)
    (h : q ≤ H + 1 + Real.sqrt (6*H+3)) :
    q + 2 - Real.sqrt (6*q+6) ≤ H := by
  have eq := Real.sq_sqrt (by positivity : (0:ℝ) ≤ 6*q+6)
  by_contra! miss
  have l : 0 < q+2-H := by linarith [Real.sqrt_nonneg (6*q+6)]
  have sq : 6*q+6 < (q+2-H)^2 := by
    rw [← eq]
    exact pow_lt_pow_left₀ (by linarith only [miss]) (Real.sqrt_nonneg _) (by decide)
  have loss : 1 ≤ q - H := by
    by_contra! b
    linarith only [sq, mul_pos l (show 0 < 3-(q+2-H) by linarith), qn, hn]
  have le : (q-H-1)^2 ≤ 6*H+3 := by
    rw [← Real.sq_sqrt (by positivity : (0:ℝ) ≤ 6*H+3)]
    exact pow_le_pow_left₀ (by linarith only [loss]) (by linarith only [h]) _
  linarith only [le,sq]

private lemma estimate {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)}
    {x : Fin n → ℝ} {t : ℝ} (ok : OK A W x t) (hn : 0 < n)
    {c : Fin m} (miss : c ∉ W) {G : Finset (Fin n)} (ne : G.Nonempty) (sub : G ⊆ supV A c) :
    let q : ℝ := (W.card:ℝ)*G.card/n
    (G.card:ℝ) * (q + 2 - Real.sqrt (6*q+6)) ≤ ∑ i ∈ G, (hit A W i : ℝ) := by
  let g := (G.card:ℝ)
  let q : ℝ := (W.card:ℝ)*g/n
  let f (i : Fin n) := (hit A W i:ℝ)
  let H := (∑ i ∈ G, f i)/g
  let v (i : Fin n) := Real.sqrt (6*f i+3)
  have gp : 0 < g := by unfold g; exact_mod_cast card_pos.mpr ne
  have nt : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 ≤ H := by unfold H f; positivity
  have he : g*H = ∑ i ∈ G, f i := mul_div_cancel₀ _ gp.ne'
  have qle : q ≤ g*t := by
    apply (div_le_iff₀ nt).mpr
    have r := ok.cost
    have xn : 0 ≤ ∑ i, x i := sum_nonneg (fun i _ => ok.nn i)
    linarith only [mul_le_mul_of_nonneg_right
      (show (W.card:ℝ) ≤ n*t by linarith only [r,xn]) gp.le]
  have b : total A W x G ≤ 1 := (smaller ok.nn sub).trans (ok.bound c miss)
  have sq (i : Fin n) : v i ^ 2 = 6*f i+3 := Real.sq_sqrt (by unfold f; positivity)
  have vs : ∑ i ∈ G, v i ≤ g*Real.sqrt (6*H+3) := by
    have ss := sum_mul_sq_le_sq_mul_sq G (fun _ => (1:ℝ)) v
    simp only [one_mul,one_pow,sq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← mul_sum] at ss
    rw [← he] at ss
    have p : (∑ i ∈ G, v i)^2 ≤ (g * Real.sqrt (6*H+3))^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      change (∑ i ∈ G, v i)^2 ≤ g*(6*(g*H)+g*3) at ss
      linarith only [ss]
    exact le_of_sq_le_sq p (by positivity)
  have ab : bank A W x G ≤
      ∑ i ∈ G, (f i + 1 + v i + 2*(g*bid A W x i-1)) := by
    apply sum_le_sum
    intro i _
    unfold bid
    rw [← mul_div_assoc]
    exact cap _ _
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    ← he,← mul_sum,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at ab
  change bank A W x G ≤ g*H+g+(∑ i ∈ G, v i)+2*(g*total A W x G-g) at ab
  have grow : g^2*t ≤ bank A W x G := ok.grow c miss G sub
  have h : q ≤ H + 1 + Real.sqrt (6*H+3) := by
    apply le_of_mul_le_mul_left _ gp
    linarith only [mul_le_mul_of_nonneg_left b gp.le, grow, ab, vs,
      mul_le_mul_of_nonneg_left qle gp.le]
  have q0 : 0 ≤ q := by unfold q; positivity
  exact (mul_le_mul_of_nonneg_left (invert q0 hp h) gp.le).trans he.le

private lemma baseJR {A : Fin n → Finset (Fin m)} {W : Finset (Fin m)}
    (s : safe A W) (hn : 0 < n) {G : Finset (Fin n)}
    (co : is_ejr_cohesive_group A W.card 1 G) :
    ∃ i ∈ G, 1 ≤ hit A W i := by
  by_contra! bad
  have ng : G.Nonempty := card_pos.mp (by
    by_contra! z
    have h := co.1
    rw [show G.card = 0 by omega,zero_mul,one_mul] at h
    omega)
  obtain ⟨c,hc⟩ := card_pos.mp co.2
  have appr := (mem_filter.mp hc).2
  have sub : G ⊆ supV A c := fun i hi => mem_filter.mpr ⟨mem_univ _,appr i hi⟩
  have miss : c ∉ W := by
    obtain ⟨i,hi⟩ := ng
    exact fun mem => (bad i hi).not_ge (card_pos.mpr ⟨c,mem_inter.mpr ⟨appr i hi,mem⟩⟩)
  obtain ⟨x,t,ok⟩ := s ⟨c,mem_filter.mpr ⟨mem_univ _,miss,ng.mono sub⟩⟩
  have z (i) (hi : i ∈ G) : hit A W i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (bad i hi))
  have e : total A W x G = G.card*t := by
    unfold total
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun i hi => by simp [bid,z i hi,ok.virgin i (z i hi),u])
  have b : (G.card:ℝ)*t ≤ 1 := e.ge.trans ((smaller ok.nn sub).trans (ok.bound c miss))
  have quota : (n:ℝ) ≤ (G.card:ℝ)*W.card := by exact_mod_cast (show n ≤ G.card * W.card by simpa using co.1)
  have gt : 0 < t := by
    have p : (0:ℝ) < W.card := by
      exact_mod_cast Nat.pos_of_ne_zero (by intro a; have h := co.1; simp [a,hn.ne'] at h)
    by_contra! nt
    linarith only [p,ok.cost,sum_nonneg (s:=univ) (fun i _ => ok.nn i),
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) n) nt]
  obtain ⟨i,hi⟩ := ng
  have tp : t ≤ ∑ i, x i := (ok.virgin i (z i hi)).ge.trans
    (single_le_sum (fun i _ => ok.nn i) (mem_univ i))
  linarith only [tp,gt,ok.cost,mul_le_mul_of_nonneg_right quota gt.le,
    mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) W.card)]
end
end EJRFunding

open Finset EJRFunding

theorem ejr_ranking_sqrt_loss {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : ℕ, k ≤ m →
      let W := Finset.univ.filter fun c => (σ c).val < k
      (∀ G, is_ejr_cohesive_group A k 1 G → ∃ i ∈ G, 1 ≤ (A i ∩ W).card) ∧
      (∀ G : Finset (Fin n), G.Nonempty → (∃ c ∉ W, ∀ i ∈ G, c ∈ A i) →
        let q : ℝ := (k:ℝ)*G.card/n
        (G.card:ℝ) * (q + 2 - Real.sqrt (6*q+6)) ≤ ∑ i ∈ G, ((A i ∩ W).card : ℝ)) := by
  obtain ⟨σ,s⟩ := ranking A
  refine ⟨σ,fun k hk => ?_⟩
  let W := univ.filter fun c => (σ c).val < k
  have sw : safe A W := s k hk
  have card : W.card = k := by
    calc
      _ = (univ.filter fun j : Fin m => j.val < k).card :=
        Finset.card_equiv σ (fun c => by simp [W])
      _ = k := by rw [Fin.card_filter_val_lt,min_eq_right hk]
  constructor
  · intro G co
    exact baseJR sw hn (G:=G) (by rw [card]; exact co)
  rintro G ne ⟨c,miss,common⟩
  have sub : G ⊆ supV A c := fun i hi => mem_filter.mpr ⟨mem_univ _,common i hi⟩
  obtain ⟨x,t,ok⟩ := sw ⟨c,mem_filter.mpr ⟨mem_univ _,miss,ne.mono sub⟩⟩
  have h := estimate ok hn miss ne sub
  rw [card] at h
  exact h
