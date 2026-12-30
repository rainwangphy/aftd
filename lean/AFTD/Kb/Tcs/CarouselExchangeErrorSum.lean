import AFTD.Prelude
import AFTD.Kb.Tcs.CarouselExchangeJumpError
import AFTD.Kb.Tcs.CarouselOddRigidity
import AFTD.Kb.Tcs.CarouselSupportEquality
import AFTD.Kb.Tcs.CarouselExchangeRigidity
import AFTD.Kb.Tcs.CarouselExchangeJump
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# carousel_exchange_error_sum

Topic: combinatorics   Node: 1fe64cb15aeb

Provenance: helper lemma. Step toward odd_carousel_limit_forcing, OP-4575, arXiv:1503.04124 Conjecture 5.5. Uses the equilibrium support and carousel exchange methods of OP-3410 and OP-4571.

In a skew sign tournament in which all positive m-supports have cyclic regular shape, add the total absolute changes of outsider heavy indicators over ordered exchanges to the sum of squared signed majorities on regular m-sets. This is at most twenty times the host size times the sum, over regular m-sets, of the absolute majority errors of their regular two-smaller subsets.
-/

namespace Cr
open Finset
open scoped Classical
variable {V : Type} [DecidableEq V] [Fintype V] {S : V → V → ℤ}
  {X : Finset V} {a b u v z : V} {m : ℕ}

-- A newly heavy column with the same sign as the exchange.
def Grow (S : V → V → ℤ) (X : Finset V) (u z : V) : Prop :=
  ∃ a, Dup S X a u ∧ S a u = 1 ∧ d S X z = 1 ∧ 1 < d S (changeAt X a u) z

theorem Grow.cross (g : Grow S X u z) (hs : Skew S) (hr : Reg S X)
    (hz : Dup S X b z) : d S X u = 1 ∧ d S (changeAt X b z) u = -1 := by
  obtain ⟨a,hu,hp,l,lt⟩ := g
  have uz : u ≠ z := by
    rintro rfl
    rw [hu.reg hs hr _ hu.rev.1] at lt
    omega
  rw [d_change S hu.1 hu.2.1,l] at lt
  have az := hs.unit a z (ne_of_mem_of_not_mem hu.1 hz.2.1)
  have t := hs.unit u z uz
  have zn : S a z = -1 := by omega
  have ab : a ≠ b := by
    intro e
    subst b
    have := hz.delta hs hr
    omega
  have bu : S b u = 1 := by
    rw [hu.2.2 b hz.1 ab.symm,hs.skew b a,← hz.2.2 a hu.1 ab,zn]; decide
  rw [d_change S hz.1 hz.2.1,hu.delta hs hr,hp,hs.skew z u,bu]
  omega

theorem Almost.column_pos (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (hz : Dup S X b z) :
    (∑ u : V, if Grow S X u z then (1 : ℤ) else 0) ≤
      err S X + err S (changeAt X b z) := by
  by_cases ex : ∃ u, Grow S X u z
  · obtain ⟨u,a,hu,hp,l,lt⟩ := ex
    have fail : ¬ ∃ v, d S X v = -1 ∧ S b v = -1 ∧ S z v = 1 :=
      fun e => lt.not_ge (h.no_gain hc hr hu hp z l e hz)
    have hb := (hz.delta h.s hr).symm.trans l
    let Y := changeAt X b z
    have rg := hz.reg h.s hr
    have point (i : V) : (if Grow S X i z then (1:ℤ) else 0) ≤
        Int.sign (d S X i) - Int.sign (d S Y i) := by
      split
      · rename_i p
        obtain ⟨oi,ni⟩ := p.cross h.s hr hz
        unfold Y
        rw [oi,ni]; decide
      have eq : d S Y i = d S X i + S z i - S b i := d_change S hz.1 hz.2.1 _
      have x := sign_cases (d S X i)
      have y := sign_cases (d S Y i)
      by_cases ib : i = b
      · subst i; rw [h.s.diag,h.s.skew z b,hb,hr b hz.1] at eq
        have := hr b hz.1
        omega
      by_cases iz : i = z
      · subst i
        have nz : d S Y z = 0 := rg z hz.rev.1
        omega
      by_cases ix : i ∈ X
      · have := hr i ix
        have ny : d S Y i = 0 := rg _ (mem_insert_of_mem (mem_erase.mpr ⟨ib,ix⟩))
        omega
      have iy : i ∉ Y := by simp [Y,changeAt,iz,ix]
      have nx := hr.nonzero h.s ⟨b,hz.1⟩ ix
      have ny := rg.nonzero h.s ⟨z,hz.rev.1⟩ iy
      have := h.s.unit b i (Ne.symm ib)
      have := h.s.unit z i (Ne.symm iz)
      by_contra bad
      unfold Y at eq y bad
      exact fail ⟨i,by omega,by omega,by omega⟩
    have total := sum_le_sum (s := univ) fun i _ => point i
    rw [sum_sub_distrib] at total
    exact total.trans (by
      change H S X - H S (changeAt X b z) ≤ _
      have := abs_le.mp (h.jump hc hr hz)
      omega)
  push Not at ex
  simp only [ex,if_false,sum_const_zero]
  exact add_nonneg (err_nn _ _) (err_nn _ _)

noncomputable def toll (S : V → V → ℤ) (X : Finset V) (u z : V) : ℤ :=
  (if Grow S X u z then 1 else 0) + (if Grow (-S) X u z then 1 else 0)

theorem toll_nonneg (S : V → V → ℤ) (X : Finset V) (u z : V) :
    0 ≤ toll S X u z := by unfold toll; split_ifs <;> decide

theorem Almost.column (h : Almost S m) (hc : X.card = m) (hr : Reg S X)
    (hz : Dup S X b z) :
    (∑ u : V, toll S X u z) ≤ 2 * (err S X + err S (changeAt X b z)) := by
  have pos := h.column_pos hc hr hz
  have neg := h.opp.column_pos hc hr.opp hz.opp
  rw [err_neg,err_neg] at neg
  unfold toll
  rw [sum_add_distrib,two_mul]
  exact add_le_add pos neg


theorem Almost.rise (h : Almost S m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V)
    (hx : 1 < d S (changeAt X a u) z) (lo : d S X z ≤ 1) :
    1 ≤ toll S X u z := by
  have cz : d S X z ≠ 0 := by
    by_cases zx : z ∈ X
    · by_cases eq : z = a
      · subst z
        rw [d_change S hu.1 hu.2.1,hr _ hu.1,h.s.skew u a,hp,h.s.diag] at hx
        omega
      have := hu.reg h.s hr z (mem_insert_of_mem (mem_erase.mpr ⟨eq,zx⟩))
      omega
    exact hr.nonzero h.s ⟨a,hu.1⟩ zx
  have p : Grow S X u z := by
    refine ⟨a,hu,hp,?_,hx⟩
    rw [d_change S hu.1 hu.2.1] at hx
    have := h.s.lim u z
    have := h.s.lim a z
    omega
  unfold toll
  rw [if_pos p]
  split <;> decide

theorem Almost.cost_pos (h : Almost S m) (hr : Reg S X)
    (hu : Dup S X a u) (hp : S a u = 1) (z : V) :
    |heav (d S X z) - heav (d S (changeAt X a u) z)| ≤
      heav (d S X z) - heav (d S (changeAt X a u) z) +
        2 * (toll S X u z + toll S (changeAt X a u) a z) := by
  have i := heav_spec (d S X z)
  have j := heav_spec (d S (changeAt X a u) z)
  have g := h.rise hr hu hp z
  have g' := h.opp.rise (hu.reg h.s hr).opp hu.rev.opp
    (by change -S u a = 1; rw [h.s.skew u a,hp]; decide) z
  rw [change_back hu.1 hu.2.1,d_neg,d_neg] at g'
  have q : toll (-S) (changeAt X a u) a z = toll S (changeAt X a u) a z := by
    unfold toll
    rw [neg_neg, add_comm]
  rw [q] at g'
  have i₁ := toll_nonneg S X u z
  have i₂ := toll_nonneg S (changeAt X a u) a z
  have k := d_change S hu.1 hu.2.1 z
  have r := h.s.lim u z
  have s := h.s.lim a z
  rw [abs_le]
  by_cases r₁ : 1 < d S (changeAt X a u) z ∧ d S X z ≤ 1
  · have := g r₁.1 r₁.2
    omega
  by_cases r₂ : 1 < -d S X z ∧ -d S (changeAt X a u) z ≤ 1
  · have := g' r₂.1 r₂.2
    omega
  omega


def moved (S : V → V → ℤ) (t : Finset V × V × V) (z : V) : ℤ :=
  |heav (d S t.1 z) - heav (d S (flip t).1 z)|

theorem Almost.cost (h : Almost S m) {t : Finset V × V × V} (ht : Edge S m t) :
    (∑ z : V, moved S t z) ≤ bill S t + bill S (flip t) +
      2 * ((∑ z : V, toll S t.1 t.2.2 z) + ∑ z : V, toll S (flip t).1 (flip t).2.2 z) := by
  rcases t with ⟨X,a,u⟩
  change X.card = m ∧ Reg S X ∧ Dup S X a u at ht
  obtain ⟨hc,hr,hu⟩ := ht
  unfold bill volume moved
  simp only [flip, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rcases h.s.unit a u (ne_of_mem_of_not_mem hu.1 hu.2.1) with p|p
  · have := h.cost_pos hr hu p z
    rw [h.s.skew u a,p]; omega
  have ps : S u a = 1 := by rw [h.s.skew u a,p]; decide
  have q := h.cost_pos (hu.reg h.s hr) hu.rev ps z
  rw [change_back hu.1 hu.2.1] at q
  rw [p,ps,abs_sub_comm]
  omega


noncomputable def deck (S : V → V → ℤ) (m : ℕ) : Finset (Finset V) :=
  univ.filter fun X => X.card = m ∧ Reg S X

theorem mem_deck : X ∈ deck S m ↔ X.card = m ∧ Reg S X := by simp [deck]

noncomputable def edges (S : V → V → ℤ) (m : ℕ) : Finset (Finset V × V × V) :=
  univ.filter (Edge S m)

theorem mem_edges {t : Finset V × V × V} : t ∈ edges S m ↔ Edge S m t := by simp [edges]

theorem flip_total (hs : Skew S) (m : ℕ) (f : Finset V × V × V → ℤ) :
    (∑ t ∈ edges S m, f (flip t)) = ∑ t ∈ edges S m, f t := by
  have rev (t) (ht : t ∈ edges S m) : flip t ∈ edges S m :=
    mem_edges.mpr ((mem_edges.mp ht).rev hs)
  have back (t) (ht : t ∈ edges S m) := (mem_edges.mp ht).back
  exact sum_bij' (fun t _ => flip t) (fun t _ => flip t) rev rev back back (fun _ _ => rfl)

theorem edges_total (S : V → V → ℤ) (m : ℕ) (f : Finset V × V × V → ℤ) :
    (∑ t ∈ edges S m, f t) =
    ∑ X ∈ deck S m, ∑ u : V, ∑ a : V, if Dup S X a u then f (X,a,u) else 0 := by
  rw [edges,sum_filter,Fintype.sum_prod_type,deck,sum_filter]
  refine sum_congr rfl fun X _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  by_cases p : X.card = m ∧ Reg S X
  · simp [Edge,p.1,p.2]
  rw [if_neg p]
  exact sum_eq_zero fun u _ => sum_eq_zero fun a _ =>
    if_neg fun h' => p ⟨h'.1,h'.2.1⟩

theorem dup_sum (hs : Skew S) (hr : Reg S X) (hu : Dup S X a u) (f : V → ℤ) :
    (∑ b : V, if Dup S X b u then f b else 0) = f a := by
  rw [sum_eq_single a,if_pos hu]
  · exact fun b _ ne => if_neg fun hb => ne (hb.unique hu hs hr)
  simp

theorem Almost.total_edges (h : Almost S m) (f : Finset V → V → ℤ)
    (hf : ∀ X ∈ deck S m, ∀ u, (¬ ∃ a, Dup S X a u) → f X u = 0) :
    (∑ t ∈ edges S m, f t.1 t.2.2) = ∑ X ∈ deck S m, ∑ u : V, f X u := by
  rw [edges_total]
  refine sum_congr rfl fun X hx => sum_congr rfl fun u _ => ?_
  by_cases ex : ∃ a, Dup S X a u
  · obtain ⟨a,ha⟩ := ex
    exact dup_sum h.s (mem_deck.mp hx).2 ha (fun _ => f X u)
  simp [hf X hx u ex]

theorem Almost.sum_toll (h : Almost S m) :
    (∑ t ∈ edges S m, ∑ z : V, toll S t.1 t.2.2 z) ≤
      4 * ((Fintype.card V : ℤ) * ∑ X ∈ deck S m, err S X) := by
  let cost (X : Finset V) (u : V) := ∑ z : V, toll S X u z
  let fee' (X : Finset V) (z : V) := ∑ u : V, toll S X u z
  have row (X) (_ : X ∈ deck S m) (u : V) (no : ¬ ∃ a, Dup S X a u) : cost X u = 0 := by
    refine sum_eq_zero fun z _ => ?_
    have p : ¬ Grow S X u z := fun ⟨a,hu,_⟩ => no ⟨a,hu⟩
    have n : ¬ Grow (-S) X u z := fun ⟨a,hu,_⟩ => no ⟨a,by simpa using hu.opp⟩
    simp [toll,p,n]
  have col (X) (hx : X ∈ deck S m) (z : V) (no : ¬ ∃ b, Dup S X b z) : fee' X z = 0 := by
    obtain ⟨hc,hr⟩ := mem_deck.mp hx
    have nz : ¬ (d S X z = 1 ∨ d S X z = -1) := by
      intro l
      have t : z ∉ X := by intro t; rw [hr z t] at l; omega
      exact no (h.light hc hr t l)
    refine sum_eq_zero fun u _ => ?_
    have p : ¬ Grow S X u z := fun ⟨_,_,_,l,_⟩ => nz (.inl l)
    have n : ¬ Grow (-S) X u z := by
      rintro ⟨_,_,_,l,_⟩
      rw [d_neg] at l
      omega
    simp [toll,p,n]
  have bd : (∑ t ∈ edges S m, err S t.1) ≤
      (Fintype.card V : ℤ) * ∑ X ∈ deck S m, err S X := by
    rw [edges_total,mul_sum]
    refine sum_le_sum fun X hx => ?_
    rw [← card_univ,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun u _ => ?_
    by_cases ex : ∃ a, Dup S X a u
    · obtain ⟨a,ha⟩ := ex
      exact (dup_sum h.s (mem_deck.mp hx).2 ha (fun _ => err S X)).le
    push Not at ex
    simpa only [ex,if_false,sum_const_zero] using (show
      (∑ a : V, if Dup S X a u then err S X else 0) ≤ err S X by
      simp only [ex,if_false,sum_const_zero]; exact err_nn _ _)
  have eq : (∑ t ∈ edges S m, cost t.1 t.2.2) = ∑ t ∈ edges S m, fee' t.1 t.2.2 := by
    rw [h.total_edges cost row,h.total_edges fee' col]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [show (∑ t ∈ edges S m, ∑ z : V, toll S t.1 t.2.2 z) = _ from eq]
  have point (t) (ht : t ∈ edges S m) :
      fee' t.1 t.2.2 ≤ 2 * (err S t.1 + err S (flip t).1) :=
    h.column (mem_edges.mp ht).1 (mem_edges.mp ht).2.1 (mem_edges.mp ht).2.2
  refine (sum_le_sum point).trans ?_
  rw [← mul_sum,sum_add_distrib,flip_total h.s m (fun t => err S t.1)]
  linarith only [bd]


theorem Almost.err_total (h : Almost S m) (hc : X.card = m) (hr : Reg S X) :
    |(m:ℤ) * H S X - 2 * A S X| ≤ (m:ℤ) * err S X := by
  have pick : ∀ a, ∃ b, a ∈ X → Gap S X a b := by
    intro i
    by_cases hi : i ∈ X
    · obtain ⟨j,hj⟩ := h.next hc hr hi
      exact ⟨j,fun _ => hj⟩
    exact ⟨i,fun t => (hi t).elim⟩
  choose f hf using pick
  have p := abs_sum_le_sum_abs (fun a => H S X - 2 * ∑ z : V, fee S X a (f a) z) X
  have q := p.trans (sum_le_sum fun a ha => h.bound hc hr (hf a ha))
  rw [sum_sub_distrib,← mul_sum,h.total hc hr f hf,sum_const,sum_const,nsmul_eq_mul,
    nsmul_eq_mul,hc] at q
  exact q

theorem Almost.bill_bound (h : Almost S m) (hc : X.card = m) (hr : Reg S X) :
    H S X ^ 2 + 2 * (A S X * volume S X) ≤
    4 * ((Fintype.card V : ℤ) * err S X) := by
  have hi : |H S X| ≤ (Fintype.card V : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have q : ∀ z, |Int.sign (d S X z)| ≤ 1 := by
      intro z
      have := sign_cases (d S X z)
      rw [abs_le]
      omega
    simpa using sum_le_sum (s := univ) fun z _ => q z
  have ai : |A S X| ≤ (Fintype.card V : ℤ) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have q : ∀ z, |Cr.light (d S X z)| ≤ 1 := by
      intro z
      unfold Cr.light
      rw [abs_le]
      split <;> omega
    simpa using sum_le_sum (s := univ) fun z _ => q z
  have t := h.err_total hc hr
  have big : 5 ≤ (m : ℤ) := by exact_mod_cast h.big
  have q := abs_sub_abs_le_abs_sub ((m:ℤ)*H S X) (2 * A S X)
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg m),abs_of_pos (by decide : (0:ℤ) < 2)] at q
  have l : 5 * |H S X| ≤ 2 * |A S X| + 5 * err S X := by
    by_cases b : |H S X| ≤ err S X
    · linarith only [b,abs_nonneg (A S X)]
    linarith only [q,t,mul_nonneg (sub_nonneg.mpr big) (sub_nonneg.mpr (le_of_not_ge b))]
  have z := mul_le_mul_of_nonneg_left l (abs_nonneg (H S X))
  have w := mul_le_mul_of_nonneg_left l (abs_nonneg (A S X))
  have r := (le_abs_self (A S X * H S X)).trans_eq (abs_mul _ _)
  rw [volume_eq]
  linarith only [z,w,r,mul_le_mul_of_nonneg_right ai (err_nn S X),
    mul_le_mul_of_nonneg_right hi (err_nn S X),sq_abs (H S X),sq_abs (A S X),
    sq_nonneg (A S X),mul_nonneg (Int.natCast_nonneg (Fintype.card V)) (err_nn S X)]


theorem Almost.sum_bill (h : Almost S m) :
    (∑ t ∈ edges S m, bill S t) = ∑ X ∈ deck S m, A S X * volume S X := by
  rw [edges_total]
  refine sum_congr rfl fun X hx => ?_
  obtain ⟨hc,hr⟩ := mem_deck.mp hx
  unfold A
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  by_cases ex : ∃ a, Dup S X a u
  · obtain ⟨a,ha⟩ := ex
    have t := dup_sum h.s hr ha (fun b => S b u * volume S X)
    rw [ha.delta h.s hr,Cr.light,if_pos (h.s.unit a u (ne_of_mem_of_not_mem ha.1 ha.2.1))]
    exact t
  have l : ¬ (d S X u = 1 ∨ d S X u = -1) := by
    intro l
    have no : u ∉ X := by intro hu; rw [hr _ hu] at l; omega
    exact ex (h.light hc hr no l)
  push Not at ex
  simp [ex,Cr.light,l]

end Cr

open Cr Finset in
theorem carousel_exchange_error_sum {V : Type} [DecidableEq V] [Fintype V]
    {S : V → V → ℤ} {m : ℕ} (h : Cr.Almost S m) :
    (∑ t ∈ edges S m, ∑ z : V, moved S t z) + (∑ X ∈ deck S m, H S X ^ 2) ≤
      20 * ((Fintype.card V : ℤ) * ∑ X ∈ deck S m, err S X) := by
  classical
  have t := sum_le_sum (s := edges S m) fun _ ht => h.cost (mem_edges.mp ht)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,flip_total h.s m (bill S),
      flip_total h.s m (fun t => ∑ z : V, toll S t.1 t.2.2 z),h.sum_bill] at t
  have q := sum_le_sum (s := deck S m) fun _ hx =>
    h.bill_bound (mem_deck.mp hx).1 (mem_deck.mp hx).2
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at q
  linarith only [h.sum_toll,t,q]
