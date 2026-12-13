import AFTD.Prelude
import AFTD.Kb.Tcs.LuLayerGrowth
import AFTD.Kb.Tcs.LuMonicMeanRecursion
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.LuManyIrreducibles
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# lu_quadratic_sieve_data

Topic: graphs   Node: f284ee04e3ed

Provenance: helper lemma. OP-3535. Counting extension of the transfer, polynomial divisor, character variance and shift methods used for OP-3475 in lu_girth_linear_coprime and its dependencies.

For K nonzero the modular root counts of the compressed quadratic satisfy the paired sieve hypotheses. At degrees through m at most n, the sum of all local error allowances is at most 16n/q for n positive, without a separability restriction.
-/

set_option maxHeartbeats 2800000

namespace LUPoly
open Polynomial Finset LUCount LUSieve
open Classical
variable {F : Type} [Field F] [Finite F] {m n r : ℕ} {p B D : F[X]}
noncomputable section


variable {K : F} {P Q : F[X]}

def solutions (n : ℕ) (K : F) (D : F[X]) : Finset F[X] :=
  (small F D.natDegree).filter fun P => D ∣ H n K P

def rho (n : ℕ) (K : F) (D : F[X]) : ℝ := (solutions n K D).card

theorem mem_sol (h : D ≠ 0) : P ∈ solutions n K D ↔ P.degree < D.degree ∧ D ∣ H n K P := by
  rw [solutions,mem_filter,mem_small,degree_eq_natDegree h]

theorem rho_one (n : ℕ) (K : F) : rho n K 1 = 1 := by
  simp [rho,solutions,small_card]

omit [Finite F] in
theorem rem (P D : F[X]) : D ∣ P-P%D :=
  ⟨_,(eq_sub_iff_add_eq.mpr (EuclideanDomain.div_add_mod P D)).symm⟩

omit [Finite F] in
theorem eq_rem (hd : D ≠ 0) (h : P.degree < D.degree) (hv : D ∣ P-Q) : Q%D = P :=
  short_eq hd (EuclideanDomain.mod_lt _ hd) h (dvd_sub_comm.mp (by simpa using dvd_add hv (rem Q D)))

omit [Finite F] in
theorem rem_same (h : P%D = Q%D) : D ∣ P-Q := by
  have hh := dvd_sub (rem P D) (rem Q D)
  rwa [h,sub_sub_sub_cancel_right] at hh

omit [Finite F] in
theorem crt (hd : D ≠ 0) (hb : B ≠ 0) (hc : IsCoprime D B)
    (h : D ∣ H n K P) (h' : B ∣ H n K Q) :
    ∃ W : F[X], W.degree < (D*B).degree ∧ D*B ∣ H n K W ∧ D ∣ P-W ∧ B ∣ Q-W := by
  obtain ⟨a,b,he⟩ := hc.symm
  let T := a*B*P+b*D*Q
  let W := T%(D*B)
  have hv : D*B ∣ T-W := rem _ _
  have h1 : D ∣ P-W := by
    have hh : D ∣ P-T := by
      refine ⟨b*(P-Q),?_⟩
      unfold T
      linear_combination -P*he
    simpa using dvd_add hh ((dvd_mul_right _ B).trans hv)
  have h2 : B ∣ Q-W := by
    have hh : B ∣ Q-T := by
      refine ⟨a*(Q-P),?_⟩
      unfold T
      linear_combination -Q*he
    simpa using dvd_add hh ((dvd_mul_left _ D).trans hv)
  exact ⟨W,EuclideanDomain.mod_lt _ (mul_ne_zero hd hb),hc.mul_dvd
    (H_dvd h (dvd_sub_comm.mp h1)) (H_dvd h' (dvd_sub_comm.mp h2)),h1,h2⟩

theorem rho_mul (n : ℕ) (K : F) (D B : F[X]) (hd : D.Monic) (hb : B.Monic)
    (hc : IsCoprime D B) : rho n K (D*B) = rho n K D * rho n K B := by
  unfold rho
  rw [←Nat.cast_mul,←card_product]
  congr 1
  have hn := (hd.mul hb).ne_zero
  refine card_bij (fun P _ => (P%D,P%B)) ?_ ?_ ?_
  · intro P hP
    have h := ((mem_sol hn).mp hP).2
    exact mem_product.mpr ⟨(mem_sol hd.ne_zero).mpr ⟨EuclideanDomain.mod_lt _ hd.ne_zero,
      H_dvd ((dvd_mul_right D B).trans h) (dvd_sub_comm.mp (rem P D))⟩,
      (mem_sol hb.ne_zero).mpr ⟨EuclideanDomain.mod_lt _ hb.ne_zero,
      H_dvd ((dvd_mul_left B D).trans h) (dvd_sub_comm.mp (rem P B))⟩⟩
  · intro P hP Q hQ he
    obtain ⟨e,e'⟩ := Prod.mk.inj he
    exact short_eq hn ((mem_sol hn).mp hP).1 ((mem_sol hn).mp hQ).1 (hc.mul_dvd (rem_same e) (rem_same e'))
  · rintro ⟨P,Q⟩ hPQ
    obtain ⟨hP,hQ⟩ := mem_product.mp hPQ
    obtain ⟨h1,h2⟩ := (mem_sol hd.ne_zero).mp hP
    obtain ⟨h3,h4⟩ := (mem_sol hb.ne_zero).mp hQ
    obtain ⟨W,hw,hw',hw1,hw2⟩ := crt hd.ne_zero hb.ne_zero hc h2 h4
    exact ⟨W,(mem_sol hn).mpr ⟨hw,hw'⟩,Prod.ext (eq_rem hd.ne_zero h1 hw1) (eq_rem hb.ne_zero h3 hw2)⟩


omit [Finite F] in
theorem split_pow (hp : Prime p) (a b : ℕ) (hd : p^(a+b+1) ∣ P*Q) :
    p^(a+1) ∣ P ∨ p^(b+1) ∣ Q := by
  induction a generalizing P with
  | zero =>
    rw [zero_add] at hd
    rw [zero_add,pow_one]
    by_cases h : p ∣ P
    · exact Or.inl h
    · exact Or.inr ((hp.irreducible.coprime_iff_not_dvd.mpr h).pow_left.dvd_of_dvd_mul_left hd)
  | succ a ih =>
    by_cases h : p ∣ P
    · obtain ⟨T,rfl⟩ := h
      rw [show a.succ+b+1=a+b+1+1 by omega,pow_succ',mul_assoc,mul_dvd_mul_iff_left hp.ne_zero] at hd
      rw [pow_succ',mul_dvd_mul_iff_left hp.ne_zero]
      exact ih hd
    · right
      exact (pow_dvd_pow p (by omega : b+1 ≤ a.succ+b+1)).trans
        ((hp.irreducible.coprime_iff_not_dvd.mpr h).pow_left.dvd_of_dvd_mul_left hd : p^(a.succ+b+1) ∣ Q)

omit [Finite F] in
theorem roots_pair {l : ℕ} (hi : Irreducible p) (hk : K ≠ 0) (hl : 0 < l)
    (hd : p^l ∣ H n K P) (he : p^l ∣ H n K Q) :
    p^l ∣ (P-Q)*(X^(n/2)-P-Q) := by
  have hb : ¬ p ∣ X^(n%2) := by
    intro hg
    have hc : p ∣ C K :=
      (dvd_sub_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hg P) (X^(n/2)-P))).mp
        ((dvd_pow_self _ hl.ne').trans hd)
    exact hi.not_isUnit (isUnit_of_dvd_unit hc ((isUnit_iff_ne_zero.mpr hk).map C))
  have h := dvd_sub hd he
  rw [H_sub,mul_assoc] at h
  exact (hi.coprime_iff_not_dvd.mpr hb).pow_left.dvd_of_dvd_mul_left h

omit [Finite F] in
theorem discr (hd : p ∣ H n K P) (h : p ∣ X^(n/2)-P-P) : p ∣ X^n-C (4*K) := by
  have he : X^n - C (4*K) = 4 * H n K P + X^(n%2)*(X^(n/2)-P-P)^2 := by
    have hv : (X:F[X])^n=X^(n%2)*(X^(n/2))^2 := by
      rw [← pow_mul,← pow_add,mul_comm (n/2),add_comm,Nat.div_add_mod]
    rw [hv,H,map_mul,map_ofNat];ring
  rw [he]
  exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right (dvd_pow h (by decide)) _)

omit [Finite F] in
theorem do_split {l b : ℕ} (hi : Irreducible p) (hk : K ≠ 0) (hl : 0 < l)
    (hd : p^l ∣ H n K P) (he : p^l ∣ H n K Q)
    (hb : (2*b ≤ l+1) ∨ (b ≤ l ∧ ¬p ∣ X^n-C (4*K))) :
    p^b ∣ P-Q ∨ p^b ∣ X^(n/2)-P-Q := by
  have h := roots_pair hi hk hl hd he
  rcases hb with hb|⟨hb,hh⟩
  · cases b with
    | zero => simp
    | succ b => exact split_pow hi.prime b b ((pow_dvd_pow p (by omega : b+b+1 ≤ l)).trans h)
  have h0 := (pow_dvd_pow p hb).trans h
  by_cases hp : p ∣ P-Q
  · have hw : ¬p ∣ X^(n/2)-P-Q := by
      intro hv
      apply hh (discr ((dvd_pow_self p hl.ne').trans hd) _)
      convert dvd_sub hv hp using 1
      ring
    exact Or.inl ((hi.coprime_iff_not_dvd.mpr hw).pow_left.dvd_of_dvd_mul_right h0)
  exact Or.inr ((hi.coprime_iff_not_dvd.mpr hp).pow_left.dvd_of_dvd_mul_left h0)

theorem residue_card {b l : ℕ} (hp : p.Monic) (hb : b ≤ l) (S : Finset F[X]) (T : F[X])
    (hs : ∀ Q ∈ S, Q.degree < (p^l).degree ∧ p^b ∣ T-Q) :
    S.card ≤ Nat.card F ^ (p.natDegree*(l-b)) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨A,ha⟩
  · simp
  have dif (Q : F[X]) (hQ : Q ∈ S) : p^b * ((Q-A)/p^b) = Q-A := by
    apply EuclideanDomain.mul_div_cancel' (hp.pow b).ne_zero
    simpa using dvd_sub (hs A ha).2 (hs Q hQ).2
  rw [←small_card]
  apply card_le_card_of_injOn (fun Q => (Q-A)/p^b)
  · intro Q hQ
    apply mem_small.mpr
    change ((Q-A)/p^b).degree < ↑(p.natDegree*(l-b))
    by_cases he : (Q-A)/p^b = 0
    · rw [he,degree_zero];exact WithBot.bot_lt_coe _
    rw [←natDegree_lt_iff_degree_lt he]
    have h := (degree_sub_le Q A).trans_lt (max_lt (hs Q hQ).1 (hs A ha).1)
    rw [←dif Q hQ,degree_eq_natDegree (hp.pow l).ne_zero,←natDegree_lt_iff_degree_lt
      (mul_ne_zero (hp.pow b).ne_zero he),natDegree_mul (hp.pow b).ne_zero he,
      natDegree_pow,natDegree_pow] at h
    rw [mul_comm p.natDegree,Nat.sub_mul]
    omega
  · intro Q hQ R hR he
    have hh := congrArg (fun W => p^b * W) he
    change p^b*((Q-A)/p^b)=p^b*((R-A)/p^b) at hh
    rw [dif _ hQ,dif _ hR] at hh
    exact sub_left_inj.mp hh

theorem rho_bound {l b : ℕ} (hp : p.Monic ∧ Irreducible p) (hk : K ≠ 0)
    (hl : 0 < l) (hb : b ≤ l) (hc : (2*b ≤ l+1) ∨ ¬p ∣ X^n-C (4*K)) :
    rho n K (p^l) ≤ 2*level p ^ (l-b) := by
  let S := solutions n K (p^l)
  have h (P) (hP : P ∈ S) := (mem_sol (hp.1.pow l).ne_zero).mp hP
  let U (T : F[X]) := S.filter fun Q => p^b ∣ T-Q
  have u (T) : (U T).card ≤ Nat.card F ^ (p.natDegree*(l-b)) := by
    apply residue_card hp.1 hb _ T
    intro Q hQ
    exact ⟨(h Q (mem_filter.mp hQ).1).1,(mem_filter.mp hQ).2⟩
  change (S.card:ℝ) ≤ _
  rcases S.eq_empty_or_nonempty with H0|⟨P,hP⟩
  · rw [H0,card_empty,Nat.cast_zero]
    unfold level
    positivity
  have hsub : S ⊆ U P ∪ U (X^(n/2)-P) := by
    intro Q hQ
    rcases do_split hp.2 hk hl (h P hP).2 (h Q hQ).2
        (hc.imp_right fun e => ⟨hb,e⟩) with hv|hv
    · exact mem_union_left _ (mem_filter.mpr ⟨hQ,hv⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hQ,hv⟩)
  have he := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (u P) (u (X^(n/2)-P))))
  rw [←two_mul] at he
  rw [level,←pow_mul]
  exact_mod_cast he


theorem q2 (F : Type) [Field F] [Finite F] : 2 ≤ (Nat.card F:ℝ) := by
  exact_mod_cast (show 2 ≤ Nat.card F from Finite.one_lt_card)

theorem level_ge (hp : Irreducible p) : (Nat.card F:ℝ) ≤ level p := by
  have hq := q2 F
  exact le_self_pow₀ (by linarith) hp.natDegree_pos.ne'

theorem geometric (m : ℕ) {x : ℝ} (hx : 2 ≤ x) :
    ∑ l ∈ range m, 1/x^(l/2) ≤ 4 := by
  have hx' : 0 < x := by linarith
  let f (l : ℕ) := (if l%2 = 0 then (4:ℝ) else 3)/x^(l/2)
  have h (l : ℕ) : 1/x^(l/2) ≤ f l - f (l+1) := by
    dsimp [f]
    by_cases he : l%2 = 0
    · rw [if_pos he,if_neg (by omega),show (l+1)/2=l/2 by omega]
      exact le_of_eq (by ring)
    rw [if_neg he,if_pos (by omega),show (l+1)/2=l/2+1 by omega,pow_succ]
    field_simp
    linarith
  have hh := sum_le_sum (s:=range m) (fun l _ => h l)
  rw [sum_range_sub' f] at hh
  have h0 : f 0 = 4 := by simp [f]
  have hn : 0 ≤ f m := by unfold f;split <;> positivity
  linarith

def cost (n : ℕ) (K : F) (p : F[X]) :=
  8/level p^2 + if p ∣ X^n-C (4*K) then 8/level p else 0

theorem cost_lo (n : ℕ) (K : F) (p : F[X]) : 8/level p^2 ≤ cost n K p := by
  unfold cost level
  apply le_add_of_nonneg_right
  split <;> positivity

theorem rho_pos (n : ℕ) (K : F) (D : F[X]) : 0 ≤ rho n K D := by unfold rho;positivity

theorem jump_bound (hp : p.Monic ∧ Irreducible p) (hk : K ≠ 0) (l a : ℕ)
    (ha : a ≤ l+2)
    (he : p ∣ X^n-C (4*K) → a = (l+2)/2)
    (he' : ¬p ∣ X^n-C (4*K) → a = 0) :
    |jump (rho n K) p (l+1)| ≤ 2/level p^(l+2-a) := by
  have hq := (q2 F).trans (level_ge hp.2)
  have h1 : 1 ≤ level p := by linarith
  have h0 : 0 < level p := by linarith
  have B (j) (hj : l+1 ≤ j) (hj' : j ≤ l+2) : rho n K (p^j) ≤ 2*level p^a := by
    have g : a ≤ j := by
      by_cases h : p ∣ X^n-C (4*K)
      · have := he h;omega
      · rw [he' h];omega
    have h : 2*(j-a) ≤ j+1 ∨ ¬p ∣ X^n-C (4*K) := by
      by_cases h : p ∣ X^n-C (4*K)
      · left;have := he h;omega
      exact Or.inr h
    have e := rho_bound hp hk (show 0 < j by omega) (Nat.sub_le j a) h
    rwa [show j-(j-a)=a by omega] at e
  rw [jump,abs_div,abs_of_pos (pow_pos h0 _)]
  apply (div_le_div_of_nonneg_right (show |rho n K (p^(l+1+1))-rho n K (p^(l+1))| ≤
    2*level p^a by
      rw [abs_le]
      constructor <;> linarith [B (l+1) (by omega) (by omega),B (l+2) (by omega) (by omega),
        rho_pos n K (p^(l+1)),rho_pos n K (p^(l+2))]) (pow_pos h0 (l+1+1)).le).trans
  rw [show level p^(l+1+1) = level p^a * level p^(l+2-a) by rw [←pow_add,Nat.add_sub_of_le ha]]
  exact le_of_eq (by field_simp)

theorem tail (hp : p.Monic ∧ Irreducible p) (hk : K ≠ 0) (n m : ℕ) :
    ∑ l ∈ range m, |jump (rho n K) p (l+1)| ≤ cost n K p := by
  have hq := (q2 F).trans (level_ge hp.2)
  have h1 : 1 ≤ level p := by linarith
  have h0 : 0 < level p := by linarith
  let b := if p ∣ X^n-C (4*K) then 1 else 2
  have B (l : ℕ) : |jump (rho n K) p (l+1)| ≤ 2/level p^b * (1/level p^(l/2)) := by
    let a := if p ∣ X^n-C (4*K) then (l+2)/2 else 0
    have h : b+l/2 ≤ l+2-a := by dsimp [b,a];split <;> omega
    apply (jump_bound hp hk l a (by dsimp [a];split <;> omega)
      (fun hh => if_pos hh) (fun hh => if_neg hh)).trans
    rw [div_mul_div_comm,mul_one,←pow_add]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ h1 h)
  apply (sum_le_sum (s:=range m) (fun l _ => B l)).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (geometric m hq) (by positivity : 0 ≤ 2/level p^b)).trans
  unfold cost
  dsimp [b]
  split
  · rw [pow_one]
    rw [show 2/level p*4=8/level p by ring]
    exact le_add_of_nonneg_left (by positivity)
  · exact le_of_eq (by ring)


theorem first (hp : p.Monic ∧ Irreducible p) (hk : K ≠ 0) (n : ℕ) :
    |jump (rho n K) p 0| ≤ 1/level p ∧
    (jump (rho n K) p 0 = - (1/level p) ∨ jump (rho n K) p 0 = 0 ∨
      jump (rho n K) p 0 = 1/level p) := by
  have e := rho_bound (n:=n) hp hk (l:=1) (b:=1) (by decide) le_rfl (Or.inl (by decide))
  rw [pow_one,tsub_self,pow_zero,mul_one] at e
  have hn : (solutions n K p).card ≤ 2 := by unfold rho at e;exact_mod_cast e
  have hq := (q2 F).trans (level_ge hp.2)
  have h0 : 0 < level p := by linarith
  simp only [jump,pow_zero,pow_one,zero_add,rho_one]
  unfold rho
  interval_cases h : (solutions n K p).card <;>
    norm_num [h,neg_div,abs_div,abs_of_pos h0,le_of_lt h0]

theorem all_data (hk : K ≠ 0) (n m : ℕ) : Data m natDegree
    (fun p => jump (rho n K) p 0) (cost n K) (avg (rho n K)) (allP F m) := by
  apply data _ (rho_one n K) _ _ _ (fun p hp => tail (allP_set _ _ _ hp) hk n m)
  · intro p hp
    have h := allP_set _ _ _ hp
    have hq := (q2 F).trans (level_ge h.2)
    have h0 : 0 < level p := by linarith
    have he := (first h hk n).1
    have hd : 8/level p ≤ 8 := by rw [div_le_iff₀ h0];linarith
    have hd' : 8/level p^2 ≤ 8 := by rw [div_le_iff₀ (by positivity)];nlinarith
    refine ⟨he.trans (by rw [div_le_iff₀ h0];linarith),?_,?_⟩
    · apply le_trans _ (cost_lo n K p)
      have hv := pow_le_pow_left₀ (abs_nonneg _) he 2
      rw [sq_abs,div_pow,one_pow] at hv
      exact hv.trans (by gcongr <;> norm_num)
    · unfold cost
      split <;> linarith
  · intro p hp q hq hd
    obtain h1|h1|h1 := (first (allP_set _ _ _ hp) hk n).2 <;>
      obtain h2|h2|h2 := (first (allP_set _ _ _ hq) hk n).2 <;>
      simp only [h1,h2,show level p=level q from by rw [level,level,hd]] <;>
      intro he <;> nlinarith [sq_nonneg (1/level q)]

theorem group (F : Type) [Field F] [Finite F] (m j : ℕ) (hj : j ≤ m) :
    ((allP F m).filter fun p => p.natDegree=j) = primes F j := by
  ext p
  simp only [mem_filter,mem_allP,mem_primes]
  grind

theorem sum_sq (F : Type) [Field F] [Finite F] (m : ℕ) :
    ∑ p ∈ allP F m, 8/level p^2 ≤ m*(8/(Nat.card F:ℝ)) := by
  let q : ℝ := Nat.card F
  have qn : 2 ≤ q := q2 F
  have q0 : 0 < q := by linarith
  have rewrite (p) (hp : p ∈ allP F m) :
      8/level p^2 = ∑ j ∈ range m, if p.natDegree=j+1 then 8/level p^2 else 0 := by
    have h := (mem_allP.mp hp).2
    have h0 := (allP_set F m p hp).2.natDegree_pos
    rw [sum_eq_single_of_mem (p.natDegree-1) (mem_range.mpr (by omega)) (by
      intro j _ hj;rw [if_neg (by omega)]),if_pos (by omega)]
  rw [sum_congr rfl rewrite,sum_comm]
  have row (j) (hj : j ∈ range m) :
      (∑ p ∈ allP F m, if p.natDegree=j+1 then 8/level p^2 else 0) ≤ 8/q := by
    rw [←sum_filter,group F m _ (mem_range.mp hj)]
    have H : ((primes F (j+1)).card:ℝ) ≤ q^(j+1) := by
      have h := (Nat.le_mul_of_pos_left _ (Nat.succ_pos j)).trans (upper F _ (Nat.succ_pos j))
      dsimp [q]
      exact_mod_cast h
    have e (p) (hp : p ∈ primes F (j+1)) : 8/level p^2 = 8/(q^(j+1))^2 := by
      rw [level,(mem_primes.mp hp).2.2]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ 8/(q^(j+1))^2)).trans
    rw [show q^(j+1)*(8/(q^(j+1))^2)=8/q^(j+1) by field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) q0 (le_self_pow₀ (by linarith) (by omega))
  exact (sum_le_sum row).trans (by simp [q])

theorem factors (S : Finset F[X]) (hs : primeSet S) (h : B ≠ 0) (hv : ∀ p ∈ S, p ∣ B) :
    S.card ≤ B.natDegree := by
  have hd : (∏ p ∈ S, p) ∣ B := by
    apply prod_dvd_of_coprime
    · exact fun p hp q hq he => (hs p hp).2.coprime_iff_not_dvd.mpr (sep (hs p hp) (hs q hq) he)
    · exact hv
  have he := natDegree_le_of_dvd hd h
  rw [natDegree_prod_of_monic _ _ (fun p hp => (hs p hp).1)] at he
  have hh := sum_le_sum (s:=S) (f:=fun _ => (1:ℕ)) (g:=natDegree)
    (fun p hp => (hs p hp).2.natDegree_pos)
  exact le_trans (by simpa using hh) he

theorem sum_cost (hn : 0 < n) (K : F) (hm : m ≤ n) :
    ∑ p ∈ allP F m, cost n K p ≤ 16*(n:ℝ)/(Nat.card F:ℝ) := by
  let T := (allP F m).filter fun p => p ∣ X^n-C (4*K)
  have hd : (X^n-C (4*K)).natDegree=n := natDegree_X_pow_sub_C ..
  have hx : X^n-C (4*K) ≠ 0 := by intro hh;rw [hh,natDegree_zero] at hd;omega
  have hu := factors T (fun p hp => allP_set F m p (mem_filter.mp hp).1) hx
    (fun p hp => (mem_filter.mp hp).2)
  rw [hd] at hu
  have hu' : (T.card:ℝ) ≤ n := by exact_mod_cast hu
  have h1 : ∑ p ∈ T, 8/level p ≤ (n:ℝ)*(8/(Nat.card F:ℝ)) := by
    have hh := sum_le_sum (s:=T) (f:=fun p => 8/level p) (g:=fun p => 8/(Nat.card F:ℝ))
      (fun p hp => div_le_div_of_nonneg_left (by norm_num) (card_posR F)
        (level_ge (allP_set F m p (mem_filter.mp hp).1).2))
    rw [sum_const,nsmul_eq_mul] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hu' (by positivity))
  unfold cost
  rw [sum_add_distrib,←sum_filter]
  have hh := (sum_sq F m).trans (mul_le_mul_of_nonneg_right
    (show (m:ℝ) ≤ n by exact_mod_cast hm) (by positivity))
  apply (add_le_add hh h1).trans
  exact le_of_eq (by ring)


end
end LUPoly

open Classical in
theorem lu_quadratic_sieve_data {F : Type} [Field F] [Finite F] {K : F}
    (hk : K ≠ 0) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) :
    LUSieve.Data m Polynomial.natDegree (fun p => LUPoly.jump (LUPoly.rho n K) p 0)
      (LUPoly.cost n K) (LUPoly.avg (LUPoly.rho n K)) (LUPoly.allP F m) ∧
      (∑ p ∈ LUPoly.allP F m, LUPoly.cost n K p) ≤ 16*(n:ℝ)/(Nat.card F:ℝ) := by
  exact ⟨LUPoly.all_data hk n m,LUPoly.sum_cost hn K hm⟩
