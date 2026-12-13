import AFTD.Prelude
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.Tcs.LuPairSieveError
import AFTD.Kb.Tcs.G

/-!
# lu_monic_mean_recursion

Topic: graphs   Node: 28e55dcad804

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

For the normalized sum over all degree-r monics weighted by G on exact prime powers from S, inserting a new monic irreducible gives a convolution with the successive differences of G divided by the prime-power sizes, truncated above m for r at most m.
-/

set_option maxHeartbeats 2800000

namespace LUPoly
open Polynomial Finset LUCount LUSieve
open Classical
variable {F : Type} [Field F] [Finite F] {m n r : ℕ} {p B D : F[X]}
noncomputable section


theorem card_posR (F : Type) [Field F] [Finite F] : 0 < (Nat.card F:ℝ) := by
  exact_mod_cast (Nat.card_pos (α:=F))

def mons (F : Type) [Field F] [Finite F] (r : ℕ) : Finset F[X] :=
  (small F r).image fun Y => X^r+Y

theorem small_card (F : Type) [Field F] [Finite F] (r : ℕ) : (small F r).card = Nat.card F ^ r := by
  letI := Fintype.ofFinite F
  letI := Fintype.ofEquiv (Fin r → F) (degreeLTEquiv F r).symm.toEquiv
  unfold small
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,
    Fintype.card_congr (degreeLTEquiv F r).toEquiv,Fintype.card_fun,Fintype.card_fin,
    Nat.card_eq_fintype_card]

theorem mons_card (F : Type) [Field F] [Finite F] (r : ℕ) : (mons F r).card = Nat.card F ^ r := by
  rw [mons,card_image_of_injective _ (add_right_injective _),small_card]

theorem mem_mons : D ∈ mons F r ↔ D.Monic ∧ D.natDegree=r := by
  rw [mons,mem_image]
  constructor
  · rintro ⟨Y,hY,rfl⟩
    have hd := mem_small.mp hY
    exact ⟨monic_X_pow_add hd, natDegree_eq_of_degree_eq_some (by
      rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]),degree_X_pow])⟩
  · rintro ⟨h,hh⟩
    have e : D.degree = r := (degree_eq_natDegree h.ne_zero).trans (by rw [hh])
    exact ⟨D-X^r,mem_small.mpr ((degree_sub_lt_left (e.trans (degree_X_pow r).symm)
      h.ne_zero (h.leadingCoeff.trans (monic_X_pow _).leadingCoeff.symm)).trans_eq e),add_sub_cancel _ _⟩

def pref (G : F[X] → ℝ) (S : Finset F[X]) (D : F[X]) :=
  ∏ p ∈ S, G (p^multiplicity p D)

def avg (G : F[X] → ℝ) (S : Finset F[X]) (r : ℕ) :=
  (∑ D ∈ mons F r, pref G S D) / (Nat.card F : ℝ)^r

def primeSet (S : Finset F[X]) := ∀ p ∈ S, p.Monic ∧ Irreducible p

omit [Finite F] in
theorem sep {p q : F[X]} (hp : p.Monic ∧ Irreducible p) (hq : q.Monic ∧ Irreducible q)
    (h : p ≠ q) : ¬p ∣ q := fun hd =>
  h (eq_of_monic_of_associated hp.1 hq.1 (hp.2.associated_of_dvd hq.2 hd))

omit [Finite F] in
theorem fm (hp : p.Monic ∧ Irreducible p) (hd : D.Monic) : FiniteMultiplicity p D :=
  finiteMultiplicity_of_degree_pos_of_monic (degree_pos_of_irreducible hp.2) hp.1 hd.ne_zero

omit [Finite F] in
theorem pref_inv (G : F[X] → ℝ) (S : Finset F[X]) (hs : primeSet S)
    (hp : p.Monic ∧ Irreducible p) (hi : p ∉ S) (l : ℕ) (hd : D.Monic) :
    pref G S (p^l * D) = pref G S D := by
  apply prod_congr rfl
  intro q hq
  have g := hs q hq
  have ne : q ≠ p := by rintro rfl;contradiction
  have h : multiplicity q (p^l) = 0 := by
    apply multiplicity_eq_of_dvd_of_not_dvd (by simp)
    rw [zero_add,pow_one]
    exact fun h => sep g hp ne (g.2.prime.dvd_of_dvd_pow h)
  rw [multiplicity_mul g.2.prime (fm g ((hp.1.pow l).mul hd)),h,zero_add]

theorem div_sum (G : F[X] → ℝ) (S : Finset F[X]) (hs : primeSet S)
    (hp : p.Monic ∧ Irreducible p) (hi : p ∉ S) (l r : ℕ) :
    (∑ D ∈ mons F r, if p^l ∣ D then pref G S D else 0) =
      if l*p.natDegree ≤ r then ∑ D ∈ mons F (r-l*p.natDegree), pref G S D else 0 := by
  rw [←sum_filter]
  have eq (D : F[X]) (h : D.Monic) :
      (p^l * D).natDegree = l*p.natDegree + D.natDegree := by
    rw [natDegree_mul (hp.1.pow _).ne_zero h.ne_zero,natDegree_pow]
  split
  next he =>
    symm
    refine sum_bij' (fun D _ => p^l*D) (fun B _ => B/(p^l)) ?_ ?_ ?_ ?_ ?_
    · intro D hD
      obtain ⟨h,hr⟩ := mem_mons.mp hD
      exact mem_filter.mpr ⟨mem_mons.mpr ⟨(hp.1.pow _).mul h,by rw [eq D h,hr];omega⟩,dvd_mul_right _ _⟩
    · intro B hB
      obtain ⟨hm,hd⟩ := mem_filter.mp hB
      obtain ⟨h,hr⟩ := mem_mons.mp hm
      have h1 : p^l*(B/p^l)=B := EuclideanDomain.mul_div_cancel' (hp.1.pow _).ne_zero (by exact hd)
      have h2 : (B/p^l).Monic := Monic.of_mul_monic_left (hp.1.pow l) (by rwa [h1])
      have E := eq _ h2
      rw [h1,hr] at E
      exact mem_mons.mpr ⟨h2,by omega⟩
    · intro D hD
      exact mul_div_cancel_left₀ _ (hp.1.pow _).ne_zero
    · intro B hB
      exact EuclideanDomain.mul_div_cancel' (hp.1.pow _).ne_zero (mem_filter.mp hB).2
    · intro D hD
      exact (pref_inv G S hs hp hi _ (mem_mons.mp hD).1).symm
  next he =>
    apply sum_eq_zero
    intro B hB
    obtain ⟨hm,hd⟩ := mem_filter.mp hB
    obtain ⟨h,hr⟩ := mem_mons.mp hm
    have hle := natDegree_le_of_dvd hd h.ne_zero
    rw [natDegree_pow,hr] at hle
    contradiction


def level (p : F[X]) : ℝ := (Nat.card F : ℝ)^p.natDegree
def jump (G : F[X] → ℝ) (p : F[X]) (l : ℕ) :=
  (G (p^(l+1)) - G (p^l)) / level p ^ (l+1)

theorem avg_add (G : F[X] → ℝ) (g1 : G 1 = 1) (S : Finset F[X]) (hs : primeSet S)
    (hp : p.Monic ∧ Irreducible p) (hi : p ∉ S) (hr : r ≤ m) :
    avg G (insert p S) r = avg G S r +
      ∑ l ∈ range (m+1), jump G p l * cut (avg G S) ((l+1)*p.natDegree) r := by
  have pref1 (D : F[X]) (hD : D ∈ mons F r) :
      pref G (insert p S) D = pref G S D + ∑ l ∈ range (m+1),
        (G (p^(l+1))-G (p^l)) * (if p^(l+1) ∣ D then pref G S D else 0) := by
    obtain ⟨h,he⟩ := mem_mons.mp hD
    let e := multiplicity p D
    have hd : e ≤ m+1 := by
      have T := natDegree_le_of_dvd (pow_multiplicity_dvd p D) h.ne_zero
      rw [natDegree_pow,he] at T
      have ht : 0 < p.natDegree := hp.2.natDegree_pos
      exact (Nat.le_mul_of_pos_right _ ht).trans (T.trans (by omega))
    have row (l) : (G (p^(l+1))-G (p^l)) * (if p^(l+1) ∣ D then pref G S D else 0) =
        if l < e then (G (p^(l+1))-G (p^l))*pref G S D else 0 := by
      rw [(fm hp h).pow_dvd_iff_le_multiplicity, mul_ite,mul_zero]
      dsimp [e]
      split_ifs <;> first | rfl | omega
    have H : ((range (m+1)).filter (fun l => l<e)) = range e := by ext i;simp;omega
    simp_rw [row]
    rw [←sum_filter,H,←sum_mul,sum_range_sub (fun l => G (p^l)),pow_zero,g1]
    unfold pref
    rw [prod_insert hi]
    dsimp [e]
    ring
  have gen (l : ℕ) :
      (∑ D ∈ mons F r, (G (p^(l+1))-G (p^l)) * (if p^(l+1) ∣ D then pref G S D else 0)) /
      (Nat.card F:ℝ)^r = jump G p l * cut (avg G S) ((l+1)*p.natDegree) r := by
    rw [←mul_sum,div_sum G S hs hp hi,cut]
    split
    next he =>
      unfold jump avg level
      rw [←pow_mul,mul_comm p.natDegree]
      have hq : (Nat.card F:ℝ) ≠ 0 := (card_posR F).ne'
      conv_lhs =>
        arg 2
        rw [← Nat.add_sub_of_le he,pow_add]
      field_simp
    next => simp
  rw [avg,sum_congr rfl pref1,sum_add_distrib,sum_comm (s:=mons F r) (t:=range (m+1)),add_div]
  change avg G S r + _ = _
  rw [sum_div]
  simp_rw [gen]

theorem step (G : F[X] → ℝ) (g1 : G 1 = 1) (S : Finset F[X]) (hs : primeSet S)
    (hp : p.Monic ∧ Irreducible p) (hi : p ∉ S) (t : F[X] → ℝ)
    (ht : ∑ l ∈ range m, |jump G p (l+1)| ≤ t p) :
    Step m natDegree (fun p => jump G p 0) t (avg G) S p := by
  intro B hB hz r hr
  rw [avg_add G g1 S hs hp hi hr,add_sub_cancel_left,sum_range_succ',zero_add,one_mul,
    add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hB)
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (cut_bound hB hz _ _ hr) (abs_nonneg _)


omit [Finite F] in
theorem full_pref (G : F[X] → ℝ) (g1 : G 1 = 1)
    (gm : ∀ A B : F[X], A.Monic → B.Monic → IsCoprime A B → G (A*B) = G A*G B)
    (S : Finset F[X]) (hs : primeSet S) (hd : D.Monic)
    (hS : ∀ p : F[X], p.Monic → Irreducible p → p ∣ D → p ∈ S) :
    pref G S D = G D := by
  induction S using Finset.induction_on generalizing D with
  | empty =>
    have h : IsUnit D := by
      by_contra hn
      obtain ⟨p,hp,hi,h⟩ := exists_monic_irreducible_factor D hn
      exact notMem_empty p (hS p hp hi h)
    simp [pref,hd.eq_one_of_isUnit h,g1]
  | @insert p S h ih =>
    have hp := hs p (mem_insert_self _ _)
    have h' : primeSet S := fun q hq => hs q (mem_insert_of_mem hq)
    obtain ⟨E,he,hn⟩ := (fm hp hd).exists_eq_pow_mul_and_not_dvd
    have hm := (hp.1.pow (multiplicity p D)).of_mul_monic_left (show (p^multiplicity p D*E).Monic by rwa [←he])
    have e := ih h' hm (by
      intro q hq hq' hdq
      have hd' : E ∣ D := ⟨p^multiplicity p D, he.trans (mul_comm _ _)⟩
      have hv := hS q hq hq' (hdq.trans hd')
      exact (mem_insert.mp hv).resolve_left (by rintro rfl;contradiction))
    have f : pref G S D = pref G S E := by
      conv_lhs => rw [he]
      apply pref_inv G S h' hp h _ hm
    have g : G D = G (p^multiplicity p D) * G E := by
      conv_lhs => rw [he]
      exact gm _ _ (hp.1.pow _) hm (hp.2.coprime_iff_not_dvd.mpr hn).pow_left
    rw [g,←e,←f,pref,pref,prod_insert h]

def allP (F : Type) [Field F] [Finite F] (m : ℕ) : Finset F[X] :=
  (small F (m+1)).filter fun p => p.Monic ∧ Irreducible p

theorem mem_allP : p ∈ allP F m ↔ (p.Monic ∧ Irreducible p) ∧ p.natDegree ≤ m := by
  rw [allP,mem_filter,mem_small,and_comm]
  refine and_congr_right fun hp => ?_
  rw [degree_eq_natDegree hp.1.ne_zero]
  exact_mod_cast (Nat.lt_succ_iff)

theorem allP_set (F : Type) [Field F] [Finite F] (m : ℕ) : primeSet (allP F m) :=
  fun _ h => (mem_allP.mp h).1

theorem all_avg (G : F[X] → ℝ) (g1 : G 1 = 1)
    (gm : ∀ A B : F[X], A.Monic → B.Monic → IsCoprime A B → G (A*B) = G A*G B)
    (hr : r ≤ m) : avg G (allP F m) r = (∑ D ∈ mons F r, G D) / (Nat.card F:ℝ)^r := by
  unfold avg
  congr 1
  apply sum_congr rfl
  intro D hD
  obtain ⟨hd,h⟩ := mem_mons.mp hD
  exact full_pref G g1 gm _ (allP_set _ _) hd fun _ hp hi hv =>
    mem_allP.mpr ⟨⟨hp,hi⟩,(natDegree_le_of_dvd hv hd.ne_zero).trans (h ▸ hr)⟩

theorem at_zero (G : F[X] → ℝ) (g1 : G 1 = 1) (S : Finset F[X]) (hs : primeSet S) :
    avg G S 0 = 1 := by
  have H : mons F 0 = {1} := by
    ext D
    rw [mem_singleton,mem_mons]
    exact ⟨fun hh => hh.1.natDegree_eq_zero.mp hh.2,
      by rintro rfl;exact ⟨monic_one,natDegree_one⟩⟩
  simp only [avg,H,sum_singleton,pow_zero,div_one,pref]
  apply prod_eq_one
  intro p hp
  have he : multiplicity p 1 = 0 := by
    apply multiplicity_eq_of_dvd_of_not_dvd (by simp)
    rw [zero_add,pow_one]
    exact fun h => (hs p hp).2.not_isUnit (isUnit_of_dvd_unit h isUnit_one)
  rw [he,pow_zero,g1]

theorem data (G : F[X] → ℝ) (g1 : G 1 = 1) (t : F[X] → ℝ)
    (bd : ∀ p ∈ allP F m, |jump G p 0| ≤ 1 ∧ jump G p 0 ^ 2 ≤ t p ∧ t p ≤ 20)
    (opp : ∀ p ∈ allP F m, ∀ q ∈ allP F m, p.natDegree = q.natDegree →
      jump G p 0 * jump G q 0 < 0 → jump G p 0 + jump G q 0 = 0)
    (ht : ∀ p ∈ allP F m, ∑ l ∈ range m, |jump G p (l+1)| ≤ t p) :
    Data m natDegree (fun p => jump G p 0) t (avg G) (allP F m) := by
  refine ⟨?_,fun U hU => at_zero G g1 U (fun p hp => allP_set _ _ p (hU hp)),
    fun p hp => ⟨(allP_set _ _ p hp).2.natDegree_pos,(mem_allP.mp hp).2⟩,bd,opp,?_⟩
  · intro r _
    have hq : (Nat.card F:ℝ)^r ≠ 0 := pow_ne_zero _ (card_posR F).ne'
    simp [avg,pref,mons_card,hq]
  · intro U p hp hU hi
    exact step G g1 U (fun q hq => allP_set _ _ q (hU hq)) (allP_set _ _ _ hp) hi t (ht p hp)


end
end LUPoly

open Classical in
theorem lu_monic_mean_recursion {F : Type} [Field F] [Finite F] {m r : ℕ}
    (G : Polynomial F → ℝ) (g1 : G 1 = 1) (S : Finset (Polynomial F)) (hs : LUPoly.primeSet S)
    {p : Polynomial F} (hp : p.Monic ∧ Irreducible p) (hi : p ∉ S) (hr : r ≤ m) :
    LUPoly.avg G (insert p S) r = LUPoly.avg G S r +
      ∑ l ∈ Finset.range (m+1), LUPoly.jump G p l *
        LUSieve.cut (LUPoly.avg G S) ((l+1)*p.natDegree) r := by
  exact LUPoly.avg_add G g1 S hs hp hi hr
