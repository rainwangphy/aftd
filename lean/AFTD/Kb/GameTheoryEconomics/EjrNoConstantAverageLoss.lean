import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_no_constant_average_loss

Topic: social_choice   Node: 4bb1f07c04d8

Provenance: original. Related work: OP-22, IN-3380. Toward arXiv:2007.01795 §7.1 Q2, with average representation in place of a single witness at one cutoff. Inspired by the two classes of candidates in arXiv:2612.35194 Theorem 3 on weak Pareto efficiency. Independent finite digits, a clipped count of distinct labels and repeated intervals at different scales remove the efficiency hypothesis and address a different guarantee. See also arXiv:1810.08799 on proportionality degree. Experiments 91383 and 91396.

For every natural c there exist n, m, K and an approval profile with n positive voters, m candidates and K ≤ m such that for every permutation assigning ranks to candidates the following happens. At some size k ≤ K there is a positive level ℓ and an ℓ-cohesive voter group G at size k such that, with W the candidates of rank below k, the sum of their approval counts in W plus c times the size of G is strictly less than ℓ times the size of G. Moreover either k = K or every voter in this same group has approval count in W plus c strictly less than ℓ.
-/

namespace EJRFall
open Finset
open scoped BigOperators
noncomputable section

variable {n r N m s K : ℕ} [NeZero r] [NeZero n]

-- Each coordinate independently chooses a value from a common finite alphabet.
private structure Digits (n r N : ℕ) [NeZero r] where
  a : Fin n → Fin N → Fin r
  swap : ∀ (j : Fin N) (d : Fin r), ∃ e : Equiv.Perm (Fin n),
    (∀ i, a (e i) j = Equiv.swap 0 d (a i j)) ∧
    ∀ i k, k ≠ j → a (e i) k = a i k

private lemma digits (r N s : ℕ) [NeZero r] :
    Nonempty (Digits (s*r^N) r N) := by
  let e : Fin (s*r^N) ≃ Fin s × (Fin N → Fin r) :=
    Fintype.equivOfCardEq (by simp)
  let a := fun i => (e i).2
  refine ⟨a,fun j d => ?_⟩
  let g (k : Fin N) := if k = j then Equiv.swap (0:Fin r) d else Equiv.refl _
  let f := Equiv.prodCongr (Equiv.refl (Fin s)) (Equiv.piCongrRight g)
  refine ⟨e.trans (f.trans e.symm),?_,?_⟩
  · intro i
    simp [a,f,g]
  intro i k hk
  simp [a,f,g,hk]

variable (D : Digits n r N)
private def X (j : Fin N) (i : Fin n) : ℝ := if D.a i j = 0 then 1 else 0
private def Y (J : Finset (Fin N)) (i : Fin n) : ℝ := ∑ j ∈ J, X D j i
private def Z (J : Finset (Fin N)) (i : Fin n) := Y D J i - (J.card:ℝ)/r

omit [NeZero n] in
private lemma fact (J : Finset (Fin N)) (j) (hj : j ∈ J) (F : ℝ → ℝ) :
    (r:ℝ) * (𝔼 i, X D j i * F (Z D J i)) =
      𝔼 i, F (Z D J i + (1-X D j i)) := by
  let v := fun i => F (Z D J i + (1-X D j i))
  have eq (d : Fin r) :
      (𝔼 i, X D j i * F (Z D J i)) = 𝔼 i, if D.a i j = d then v i else 0 := by
    obtain ⟨e,ej,ek⟩ := D.swap j d
    symm
    apply Fintype.expect_equiv e
    intro i
    by_cases h : D.a i j = d
    · have hh : X D j (e i) = 1 := by simp [X,ej,h]
      have yt : Y D J (e i) = Y D J i + (1-X D j i) := by
        have rest : ∑ k ∈ J.erase j, X D k (e i) = ∑ k ∈ J.erase j, X D k i :=
          sum_congr rfl fun k hk => by rw [X,ek i k (mem_erase.mp hk).1,X]
        unfold Y
        rw [← add_sum_erase _ _ hj, ← add_sum_erase J (fun k => X D k i) hj,rest,hh]
        ring
      rw [if_pos h,hh,one_mul]
      unfold v Z
      rw [yt]
      congr 1
      ring
    · have miss : D.a (e i) j ≠ 0 := by
        rw [ej]
        have h' := (Equiv.swap (0:Fin r) d).injective.ne h
        simpa only [Equiv.swap_apply_right] using h'
      simp [X,miss,h]
  have step : (∑ _ : Fin r, 𝔼 i, X D j i * F (Z D J i)) = 𝔼 i, v i := by
    calc
      _ = ∑ d : Fin r, 𝔼 i, if D.a i j = d then v i else 0 :=
        sum_congr rfl fun d _ => eq d
      _ = _ := by rw [← expect_sum_comm]; simp
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using step

private lemma mean (j : Fin N) : (𝔼 i, X D j i) = 1/(r:ℝ) := by
  have h := fact D {j} j (mem_singleton_self j) (fun _ => 1)
  simp only [mul_one, Fintype.expect_const] at h
  exact (eq_div_iff (by exact_mod_cast NeZero.ne r : (r:ℝ) ≠ 0)).mpr (by rwa [mul_comm])

private lemma centered (J : Finset (Fin N)) : (𝔼 i, Z D J i) = 0 := by
  simp only [Z,Y,expect_sub_distrib,expect_sum_comm,Fintype.expect_const,
    mean,sum_const,nsmul_eq_mul]
  ring

private lemma variance (J : Finset (Fin N)) :
    (𝔼 i, (Z D J i)^2) ≤ (J.card:ℝ)/r := by
  have each (j) (hj : j ∈ J) : (𝔼 i, X D j i * Z D J i) ≤ 1/(r:ℝ) := by
    have eq := fact D J j hj id
    simp only [id_eq,expect_add_distrib,centered,expect_sub_distrib,
      Fintype.expect_const,mean,zero_add] at eq
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos r : (0:ℝ) < r),mul_comm]
    linarith only [eq,show (0:ℝ) ≤ 1/r by positivity]
  calc
    _ = 𝔼 i, ((∑ j ∈ J, X D j i * Z D J i) - ((J.card:ℝ)/r)*Z D J i) := by
      apply expect_congr rfl
      intro i _
      rw [← sum_mul]
      unfold Z Y
      ring
    _ ≤ _ := by
      rw [expect_sub_distrib,← mul_expect,centered,mul_zero,sub_zero,expect_sum_comm]
      apply (sum_le_sum each).trans
      rw [sum_const,nsmul_eq_mul]
      exact le_of_eq (by ring)

private def clamp (a z : ℝ) := min 1 (max 0 ((z+a)/(2*a)))

private lemma clamp_bds (a z) : 0 ≤ clamp a z ∧ clamp a z ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩

private lemma tangent {a : ℝ} (ap : 1 < a) (z w : ℝ) (hw : w = 0 ∨ w = 1) :
    (1-w) - z^2/(a-1)^2 ≤ 2*a*(clamp a (z+(1-w)) - clamp a z) := by
  have atp : 0 < 2*a := by linarith
  have nn : 0 ≤ z^2/(a-1)^2 := by positivity
  rcases hw with rfl|rfl
  · rw [sub_zero]
    by_cases small : z^2 ≤ (a-1)^2
    · have lo : 1-a ≤ z := by nlinarith
      have hi : z ≤ a-1 := by nlinarith
      have idc (u : ℝ) (h : -a ≤ u) (k : u ≤ a) : clamp a u = (u+a)/(2*a) := by
        unfold clamp
        rw [max_eq_right (div_nonneg (by linarith) atp.le),
          min_eq_right ((div_le_one atp).mpr (by linarith))]
      rw [idc _ (by linarith) (by linarith),idc _ (by linarith) (by linarith),mul_sub,
        mul_div_cancel₀ _ atp.ne',mul_div_cancel₀ _ atp.ne']
      linarith
    · have ge : 1 ≤ z^2/(a-1)^2 := (one_le_div (sq_pos_of_pos (by linarith))).mpr (le_of_not_ge small)
      apply le_trans (sub_nonpos.mpr ge)
      apply mul_nonneg atp.le
      apply sub_nonneg.mpr
      unfold clamp
      exact min_le_min le_rfl (max_le_max le_rfl (div_le_div_of_nonneg_right (by linarith) atp.le))
  · simpa using nn

private lemma boost {J : Finset (Fin N)} {a : ℝ} (ap : 1 < a)
    (rp : (4:ℝ) ≤ r) (small : 2*((J.card:ℝ)/r) ≤ (a-1)^2)
    (j : Fin N) (hj : j ∈ J) :
    (𝔼 i, clamp a (Z D J i)) + 1/(8*a) ≤
      (r:ℝ)*(𝔼 i, X D j i * clamp a (Z D J i)) := by
  have v : (𝔼 i, (Z D J i)^2) / (a-1)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]
    linarith only [variance D J,small]
  have h := expect_le_expect (s:=univ) (fun i _ =>
    tangent ap (Z D J i) (X D j i) (by unfold X; split <;> simp))
  rw [expect_sub_distrib,expect_sub_distrib,Fintype.expect_const,mean,← expect_div,
    ← mul_expect,expect_sub_distrib,← fact D J j hj (clamp a)] at h
  have b : (1:ℝ)/r ≤ 1/4 := one_div_le_one_div_of_le (by norm_num) rp
  have p : 0 < 8*a := by linarith
  rw [← le_sub_iff_add_le',div_le_iff₀ p]
  linarith only [v,b,h]


private def ind (G : Finset (Fin n)) (i : Fin n) : ℝ := if i ∈ G then 1 else 0

omit [NeZero n] in
private lemma indSum (G : Finset (Fin n)) (f : Fin n → ℝ) :
    (∑ i, ind G i * f i) = ∑ i ∈ G, f i := by
  simp only [ind,ite_mul,one_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter]

omit [NeZero n] in
private lemma weight (G : Finset (Fin n)) : (𝔼 i, ind G i) = (G.card:ℝ)/n := by
  simpa [Fintype.expect_eq_sum_div_card] using
    congrArg (fun u : ℝ => u/n) (indSum G (fun _ => 1))

private def side (j : Fin N) := univ.filter fun i => D.a i j = 0

omit [NeZero n] in
private lemma label (j : Fin N) : ind (side D j) = X D j := by
  ext i
  simp [ind, side, X]

private lemma size (j : Fin N) : (side D j).card*r = n := by
  have h := weight (side D j)
  rw [label,mean] at h
  have a := (div_eq_div_iff (by exact_mod_cast NeZero.ne r : (r:ℝ) ≠ 0) (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)).mp h
  rw [one_mul] at a
  exact_mod_cast a.symm

private def util (P : Fin m → Finset (Fin n)) (W : Finset (Fin m)) (i : Fin n) : ℝ :=
  ∑ c ∈ W, ind (P c) i

private def fair (K c : ℕ) (P : Fin m → Finset (Fin n)) (W : Finset (Fin m)) :=
  ∀ (l : ℕ), 1 ≤ l → ∀ G : Finset (Fin n), l*n ≤ G.card*W.card →
    l ≤ (univ.filter fun a => G ⊆ P a).card →
    (G.card:ℝ)*(l-(c:ℝ)) ≤ (∑ i ∈ G, util P W i) ∨
      (W.card < K ∧ ∃ i ∈ G, (l:ℝ) - c ≤ util P W i)

private structure Layout (D : Digits n r N) (s K : ℕ) (P : Fin m → Finset (Fin n))
    (L : Fin m → Fin N) (F : Finset (Fin m)) : Prop where
  sr : s = r+1
  rn : 4 ≤ r
  pool : ∃ v : ℕ, n = s*v
  little : ∀ a ∈ F, (P a).card*s = n
  large : ∀ a ∉ F, P a = side D (L a)
  copies : ∀ G : Finset (Fin n), G.card*s = n → K ≤ (univ.filter fun a => G ⊆ P a).card
  labels : ∀ j, K ≤ (univ.filter fun a => side D j ⊆ P a).card

variable {D} {P : Fin m → Finset (Fin n)} {L : Fin m → Fin N} {F W : Finset (Fin m)}
  {c t : ℕ}

omit [NeZero n] in
private lemma un (P : Fin m → Finset (Fin n)) (W : Finset (Fin m)) (i : Fin n) :
    0 ≤ util P W i := sum_nonneg (fun _ _ => by unfold ind; split <;> norm_num)

omit [NeZero n] in
private lemma up (P : Fin m → Finset (Fin n)) (W : Finset (Fin m)) (i : Fin n) :
    util P W i ≤ W.card := by
  simpa [util] using (sum_le_sum (s:=W) (f:=fun a => ind (P a) i)
    (g:=fun _ => (1:ℝ)) (fun _ _ => by unfold ind; split <;> norm_num))

private lemma value (o : Layout D s K P L F) (W : Finset (Fin m)) :
    (r:ℝ)*(𝔼 i, util P W i) + ((W ∩ F).card:ℝ)/s = W.card := by
  have sp : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  have sn : 0 < (s:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have each (a : Fin m) :
      (r:ℝ)*(𝔼 i, ind (P a) i) + (if a ∈ F then 1 else 0)/(s:ℝ) = 1 := by
    by_cases h : a ∈ F
    · rw [if_pos h,weight]
      have e : ((P a).card:ℝ)*s = n := by exact_mod_cast o.little a h
      have nt : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
      field_simp
      linarith only [congrArg (fun z : ℝ => (r:ℝ)*z) e,congrArg (fun z : ℝ => (n:ℝ)*z) sp]
    rw [if_neg h,o.large a h,label,mean,zero_div,add_zero,mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne r)]
  have p := sum_congr (s₁:=W) rfl (fun a _ => each a)
  rw [sum_add_distrib,← mul_sum,← sum_div,← sum_filter,filter_mem_eq_inter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,mul_one,mul_one] at p
  unfold util
  rw [expect_sum_comm]
  exact p

private lemma short (o : Layout D s K P L F) (h : fair K c P W)
    (hw : W.card = s*t) (tk : t ≤ K) :
    (𝔼 i, max ((t:ℝ)-util P W i) 0) ≤ c + (t:ℝ)/s := by
  have sp : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  have sn : 0 < (s:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) r]
  have nt : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  obtain ⟨v,hv⟩ := o.pool
  let B := univ.filter fun i => util P W i < (t:ℝ)-c
  have sm : B.card ≤ v := by
    by_cases tz : t = 0
    · have be : B = ∅ := by
        apply eq_empty_of_forall_notMem
        intro i hi
        have := (mem_filter.mp hi).2
        rw [tz,Nat.cast_zero] at this
        linarith [un P W i,Nat.cast_nonneg (α:=ℝ) c]
      simp [be]
    by_contra! big
    obtain ⟨G,gb,gc⟩ := exists_subset_card_eq big.le
    have gp : 0 < v := by
      by_contra! bad
      have : n = 0 := by rw [hv,show v = 0 by omega,mul_zero]
      exact NeZero.ne n this
    have gs : G.card*s = n := by rw [gc,hv,mul_comm]
    have f := h t (Nat.one_le_iff_ne_zero.mpr tz) G
      (by rw [hw,← mul_assoc,gs,mul_comm]) (tk.trans (o.copies G gs))
    have b := sum_lt_sum_of_nonempty (card_pos.mp (show 0 < G.card by omega))
      (fun i hi => (mem_filter.mp (gb hi)).2)
    rw [sum_const,nsmul_eq_mul] at b
    rcases f with f|⟨_,i,hi,ge⟩
    · exact b.not_ge f
    · exact ge.not_gt (mem_filter.mp (gb hi)).2
  have test (i : Fin n) (_ : i ∈ univ) :
      max ((t:ℝ)-util P W i) 0 ≤ (c:ℝ)+(t:ℝ)*ind B i := by
    by_cases p : i ∈ B
    · rw [ind,if_pos p,mul_one]
      exact max_le (by linarith [un P W i,Nat.cast_nonneg (α:=ℝ) c]) (by positivity)
    have le : (t:ℝ)-c ≤ util P W i := le_of_not_gt fun a => p (mem_filter.mpr ⟨mem_univ _,a⟩)
    rw [ind,if_neg p,mul_zero,add_zero]
    exact max_le (by linarith) (by positivity)
  have a := expect_le_expect test
  rw [expect_add_distrib,Fintype.expect_const,← mul_expect,weight] at a
  have q : (B.card:ℝ)/n ≤ 1/(s:ℝ) := by
    rw [div_le_div_iff₀ nt sn,one_mul]
    exact_mod_cast (show B.card*s ≤ n from (Nat.mul_le_mul_right _ sm).trans_eq ((mul_comm v s).trans hv.symm))
  have frac := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) t)
  rw [← mul_div_assoc (t:ℝ) 1, mul_one] at frac
  exact a.trans (add_le_add le_rfl frac)

private lemma excess (o : Layout D s K P L F) (h : fair K c P W)
    (hw : W.card = s*t) (tk : t ≤ K) :
    (𝔼 i, max (util P W i - (t:ℝ)) 0) ≤ (t:ℝ)/r + (c + (t:ℝ)/s) := by
  have a := value o W
  rw [hw,Nat.cast_mul] at a
  have sp : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  rw [sp] at a
  have b : (𝔼 i, util P W i) - (t:ℝ) ≤ (t:ℝ)/r := by
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos r : (0:ℝ) < r)]
    linarith only [a,show (0:ℝ) ≤ ((W ∩ F).card:ℝ)/((r:ℝ)+1) by positivity]
  have eq : (𝔼 i, max (util P W i - (t:ℝ)) 0) =
      𝔼 i, ((util P W i - (t:ℝ)) + max ((t:ℝ)-util P W i) 0) := by
    apply expect_congr rfl
    intro i _
    grind
  rw [eq,expect_add_distrib,expect_sub_distrib,Fintype.expect_const]
  exact add_le_add b (short o h hw tk)

private lemma many {y : ℕ} {l : ℕ} (o : Layout D s K P L F)
    (hz : 0 < y) (hl : l = 1048576*y^2) {R : Finset (Fin m)}
    (rr : R.card + s*y ≥ s*l) (rr' : R.card ≤ s*l) (fr : ∀ a ∈ R, a ∉ F) :
    ∃ z : Fin n → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 1) ∧
      l*(𝔼 i, z i) + 14*y ≤ 𝔼 i, util P R i * z i := by
  have sr : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  have rp : (4:ℝ) ≤ r := by exact_mod_cast o.rn
  have hp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have yp : (1:ℝ) ≤ y := by exact_mod_cast hz
  have lp : (l:ℝ) = 1048576*(y:ℝ)^2 := by exact_mod_cast hl
  have low : (l:ℝ)-2*y ≤ (R.card:ℝ)/r := by
    rw [le_div_iff₀ hp]
    have r0 : (s:ℝ)*l ≤ R.card + (s:ℝ)*y := by exact_mod_cast rr
    rw [sr] at r0
    linarith only [r0,Nat.cast_nonneg (α:=ℝ) l,
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ r by linarith) (Nat.cast_nonneg (α:=ℝ) y)]
  have high : (R.card:ℝ)/r ≤ 2*l := by
    rw [div_le_iff₀ hp]
    have r0 : (R.card:ℝ) ≤ (s:ℝ)*l := by exact_mod_cast rr'
    rw [sr] at r0
    linarith only [r0,mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ r by linarith)
      (Nat.cast_nonneg (α:=ℝ) l)]
  let a : ℝ := 4096*y
  let J := R.image L
  let z := fun i => clamp a (Z D J i)
  have ap : 1 < a := by unfold a; linarith
  have tiny : 2*((J.card:ℝ)/r) ≤ (a-1)^2 := by
    have jle : (J.card:ℝ)/r ≤ (R.card:ℝ)/r :=
      div_le_div_of_nonneg_right (by exact_mod_cast (card_image_le (f:=L) (s:=R))) hp.le
    unfold a
    nlinarith only [jle, high, lp, yp, mul_le_mul_of_nonneg_left yp (by positivity : (0:ℝ) ≤ y)]
  have zb (i : Fin n) : 0 ≤ z i ∧ z i ≤ 1 := clamp_bds _ _
  refine ⟨z,zb,?_⟩
  have h := sum_le_sum (s:=R) fun b hb =>
    boost D ap rp tiny (L b) (mem_image_of_mem L hb)
  have each (b) (hb : b ∈ R) :
      (r:ℝ)*(𝔼 i, X D (L b) i * z i) = (r:ℝ)*(𝔼 i, ind (P b) i * z i) := by
    rw [o.large b (fr b hb),label]
  refine le_trans ?_ (show (R.card:ℝ)/r*((𝔼 i, z i) + 1/(8*a)) ≤ 𝔼 i, util P R i * z i from ?_)
  · have ze : (𝔼 i, z i) ≤ 1 := expect_le univ_nonempty fun i _ => (zb i).2
    have zn : 0 ≤ 𝔼 i, z i := expect_nonneg fun i _ => (zb i).1
    have pay : 16*(y:ℝ) ≤ (R.card:ℝ)/r*(1/(8*a)) := by
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (by linarith : 0 < 8*a)]
      unfold a
      nlinarith only [low,lp,yp,mul_le_mul_of_nonneg_left yp (by positivity : (0:ℝ) ≤ y)]
    linarith only [pay,mul_le_mul_of_nonneg_right low zn,
      mul_le_mul_of_nonneg_left ze (Nat.cast_nonneg (α:=ℝ) y)]
  · rw [sum_const,nsmul_eq_mul] at h
    rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm _ (r:ℝ)]
    refine le_trans h ?_
    rw [sum_congr rfl each,← mul_sum,← expect_sum_comm]
    simp only [util,sum_mul,le_refl]

private lemma block {y l : ℕ} {U : Finset (Fin m)}
    (o : Layout D s K P L F) (cy : c+1 ≤ y) (hl : l = 1048576*y^2)
    (w : W.card = s*t) (u : U.card = s*(t+l)) (sub : W ⊆ U)
    (endK : t+l ≤ K) (endR : t+l ≤ 2*r*y)
    (hw : fair K c P W) (hu : fair K c P U) :
    (W ∩ F).card + s*y ≤ (U ∩ F).card := by
  by_contra! gap
  have cyc : (c:ℝ)+1 ≤ y := by exact_mod_cast cy
  have rp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have sp : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  have tr : (t:ℝ)+l ≤ 2*r*(y:ℝ) := by exact_mod_cast endR
  have tdiv : ((t:ℝ)+l)/r ≤ 2*y := by rw [div_le_iff₀ rp]; linarith
  have ts : ((t:ℝ)+l)/s ≤ 2*y :=
    (div_le_div_of_nonneg_left (by positivity) rp (by linarith)).trans tdiv
  have sh : (𝔼 i, max ((t:ℝ)-util P W i) 0) ≤ 3*y := by
    refine (short o hw w (by omega)).trans ?_
    linarith only [cyc,ts,div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) l) (a:=(t:ℝ)))
      (Nat.cast_nonneg (α:=ℝ) s)]
  have ex : (𝔼 i, max (util P U i - ((t:ℝ)+l)) 0) ≤ 5*y := by
    have hh := excess o hu u endK
    rw [Nat.cast_add] at hh
    linarith only [hh,ts,tdiv,cyc]
  let R := (U \ W) \ F
  have sz : (U \ W).card = s*l := by
    have e := card_sdiff_add_card_eq_card sub
    rw [w,u,mul_add] at e
    omega
  have e : R.card + (U ∩ F).card = s*l + (W ∩ F).card := by
    have eq : (U \ W) ∩ F = (U ∩ F) \ (W ∩ F) := by ext; simp; tauto
    have eq' := card_sdiff_add_card_eq_card (inter_subset_inter_right (u:=F) sub)
    have de := card_sdiff_add_card_inter (U \ W) F
    rw [eq,sz] at de
    unfold R
    omega
  obtain ⟨z,bd,large⟩ := many (R:=R) o (by omega) hl (by omega)
    ((card_le_card sdiff_subset).trans sz.le) (fun a ha => (mem_sdiff.mp ha).2)
  have eq (i) : util P (U \ W) i + util P W i = util P U i := sum_sdiff sub
  have step (i : Fin n) (_ : i ∈ univ) :
      util P R i * z i ≤ (l:ℝ)*z i +
        max ((t:ℝ)-util P W i) 0 + max (util P U i - ((t:ℝ)+l)) 0 := by
    have le : util P R i ≤ util P (U \ W) i :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by unfold ind; split <;> norm_num
    obtain ⟨a,b⟩ := bd i
    have one := le_max_left ((t:ℝ)-util P W i) 0
    have two := le_max_left (util P U i - ((t:ℝ)+l)) 0
    by_cases p : (l:ℝ) ≤ util P R i
    · linarith only [mul_le_mul_of_nonneg_left b (sub_nonneg.mpr p),one,two,eq i,le]
    linarith only [mul_le_mul_of_nonneg_right (le_of_not_ge p) a,
      le_max_right ((t:ℝ)-util P W i) 0,le_max_right (util P U i - ((t:ℝ)+l)) 0]
  have eh := expect_le_expect step
  rw [expect_add_distrib,expect_add_distrib,← mul_expect] at eh
  linarith only [large,eh,sh,ex,cyc,Nat.cast_nonneg (α:=ℝ) c]

private lemma dyadic (c B r s : ℕ) (hr : r = 1048576 * ((c+1)*2^B)) (f : ℕ → ℕ)
    (localStep : ∀ t y : ℕ, c+1 ≤ y → t + 1048576*y^2 ≤ 2*r*y →
      t + 1048576*y^2 ≤ r*((c+1)*2^B) → f t + s*y ≤ f (t + 1048576*y^2)) :
    B*s*((c+1)*2^B) ≤ f (r*((c+1)*2^B)) := by
  let Y := (c+1)*2^B
  have grow (j : ℕ) : j ≤ B → j*s*Y ≤ f (r*((c+1)*2^j)) := by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      let y := (c+1)*2^j
      let q : ℕ := 2^(B-j)
      let d := 1048576*y^2
      have hj' := Nat.le_of_succ_le hj
      have low : c+1 ≤ y := by
        simpa [y] using Nat.mul_le_mul_left (c+1)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le j))
      have prod : y*q = Y := by
        unfold y q Y
        rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hj']
      have span : q*d = r*y := by
        have eq : r = 1048576 * (y*q) := by rw [prod]; exact hr
        rw [eq]
        unfold d
        ring
      have finish : r*y + q*d = 2*r*y := by rw [span]; ring
      have doubling : 2*r*y = r*((c+1)*2^(j+1)) := by
        unfold y
        rw [pow_succ]
        ring
      have top : 2*r*y ≤ r*Y := by
        rw [doubling]
        exact Nat.mul_le_mul_left r (Nat.mul_le_mul_left (c+1)
          (Nat.pow_le_pow_right (by decide) hj))
      have blocks (i : ℕ) : i ≤ q → j*s*Y + i*(s*y) ≤ f (r*y + i*d) := by
        induction i with
        | zero =>
          intro _
          simpa [y] using ih hj'
        | succ i prev =>
          intro hi
          have bound : r*y + i*d + d ≤ 2*r*y := by
            rw [← finish, add_assoc, ← Nat.succ_mul]
            exact Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ hi)
          rw [Nat.succ_mul i (s*y), Nat.succ_mul i d,
            ← add_assoc (j*s*Y), ← add_assoc (r*y)]
          exact (Nat.add_le_add (prev (Nat.le_of_succ_le hi)) (le_refl (s*y))).trans
            (localStep (r*y + i*d) y low bound (bound.trans top))
      have h := blocks q le_rfl
      rw [finish, doubling] at h
      have gain : j*s*Y + q*(s*y) = (j+1)*s*Y := by rw [← prod]; ring
      rw [gain] at h
      exact h
  exact grow B le_rfl

private lemma last {q : ℕ} (o : Layout D s K P L F) (sz : W.card = K)
    (enough : (K:ℝ)^2 * r < N) (h : fair K c P W)
    (qr : q*r = K) (qp : 1 ≤ q) :
    (q:ℝ) - c - 1 ≤ 𝔼 i, util P W i := by
  let J : Finset (Fin N) := univ
  have jn : J.card = N := by simp [J]
  have rp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have a : (K:ℝ)^2 < (N:ℝ)/r := (lt_div_iff₀ rp).mpr enough
  have b : 0 < (N:ℝ)/r := lt_of_le_of_lt (sq_nonneg _) a
  have qk : q ≤ K := qr ▸ Nat.le_mul_of_pos_right q (NeZero.pos r)
  have test (j) (_ : j ∈ J) : (q:ℝ)-c ≤ (r:ℝ)*(𝔼 i, X D j i * util P W i) := by
    have num := size D j
    have co := h q qp (side D j) (by rw [sz,← qr,mul_left_comm (side D j).card q r,num])
      (qk.trans (o.labels j))
    have co := co.resolve_right (fun e => e.1.ne sz)
    rw [← label, Fintype.expect_eq_sum_div_card, Fintype.card_fin,indSum,
      ← mul_div_assoc,le_div_iff₀ (by exact_mod_cast NeZero.pos n : (0:ℝ) < n)]
    have e : ((side D j).card:ℝ)*r = n := by exact_mod_cast num
    linarith only [mul_le_mul_of_nonneg_left co rp.le,
      congrArg (fun z : ℝ => ((q:ℝ)-c)*z) e]
  have low := sum_le_sum test
  rw [sum_const,nsmul_eq_mul,← mul_sum,← expect_sum_comm,jn] at low
  have big : (N:ℝ)/r*((q:ℝ)-c) ≤ (𝔼 i, Y D J i * util P W i) := by
    simp only [Y,sum_mul]
    rw [div_mul_eq_mul_div,div_le_iff₀ rp,mul_comm _ (r:ℝ)]
    exact low
  have v : (𝔼 i, (Z D J i)^2) ≤ (N:ℝ)/r := by simpa only [jn] using variance D J
  have t : (𝔼 i, (util P W i)^2) ≤ (N:ℝ)/r :=
    expect_le univ_nonempty fun i _ =>
      (pow_le_pow_left₀ (un P W i) (show util P W i ≤ (K:ℝ) by simpa only [sz] using up P W i) _).trans a.le
  have cov : 2*(𝔼 i, Z D J i * util P W i) ≤
      (𝔼 i, (Z D J i)^2) + (𝔼 i, (util P W i)^2) := by
    rw [mul_expect,← expect_add_distrib]
    exact expect_le_expect fun i _ => by nlinarith [sq_nonneg (Z D J i - util P W i)]
  have e : (𝔼 i, Y D J i * util P W i) =
      (𝔼 i, Z D J i * util P W i) + (N:ℝ)/r * (𝔼 i, util P W i) := by
    rw [mul_expect,← expect_add_distrib]
    apply expect_congr rfl
    intro i _
    rw [Z,jn]
    ring
  apply le_of_mul_le_mul_left _ b
  linarith only [v,t,cov,big,e]

private lemma crash {B Y0 : ℕ} (o : Layout D s K P L F)
    (hc : B = 1048576*(c+2)) (hy : Y0 = (c+1)*2^B)
    (hr : r = 1048576*Y0) (hK : K = s*(r*Y0))
    (enough : (K:ℝ)^2 * r < N)
    (W : ℕ → Finset (Fin m)) (mono : Monotone W)
    (card : ∀ t, t ≤ r*Y0 → (W t).card = s*t)
    (all : ∀ t, t ≤ r*Y0 → fair K c P (W t)) : False := by
  have sr : (s:ℝ) = r+1 := by exact_mod_cast o.sr
  have rp : (0:ℝ) < r := by exact_mod_cast NeZero.pos r
  have sp : (0:ℝ) < s := by linarith
  have y : 0 < Y0 := by rw [hy]; positivity
  have st : 0 < s := by rw [o.sr]; positivity
  let f := fun t => (W t ∩ F).card
  have le : ∀ t, t ≤ r*Y0 → t ≤ K := by
    intro t h
    rw [hK]
    exact h.trans (Nat.le_mul_of_pos_left _ st)
  have high : B*s*Y0 ≤ f (r*Y0) := by
    rw [hy]
    apply dyadic c B r s (by rw [← hy]; exact hr) f
    intro t a h ar tk
    rw [← hy] at tk
    have b : t ≤ r*Y0 := by omega
    exact block o h rfl (card t b) (card _ tk) (mono (Nat.le_add_right ..))
      (le _ tk) ar (all t b) (all _ tk)
  let V := W (r*Y0)
  have cardV : V.card = K := (card _ le_rfl).trans hK.symm
  have low := last (q:=s*Y0) o cardV enough (all _ le_rfl) (by rw [hK]; ring) (Nat.mul_pos st y)
  have val := value o V
  rw [cardV,hK] at val
  push_cast at low val
  have bound : (s:ℝ)*(r:ℝ)*(c+2) ≤ ((V ∩ F).card:ℝ) := by
    exact_mod_cast (show s*r*(c+2) ≤ (V ∩ F).card from
      le_trans (le_of_eq (show s*r*(c+2) = B*s*Y0 by rw [hr,hc]; ring)) high)
  have b : (r:ℝ)*(c+2) ≤ ((V ∩ F).card:ℝ)/s := by
    rw [le_div_iff₀ sp]
    linarith only [bound]
  linarith only [b,val,mul_le_mul_of_nonneg_left low rp.le,rp]

private abbrev Choices (n s N K : ℕ) :=
  (Fin N ⊕ {G : Finset (Fin n) // G.card*s = n}) × Fin K

omit [NeZero n] in
private lemma create (D : Digits n r N) [NeZero N] (hr : 4 ≤ r) (sr : s = r+1)
    (pool : ∃ v : ℕ, n = s*v) (K : ℕ) :
    ∃ (m : ℕ) (P : Fin m → Finset (Fin n)) (L : Fin m → Fin N) (F : Finset (Fin m)),
      K ≤ m ∧ Layout D s K P L F := by
  classical
  obtain ⟨m,e⟩ : ∃ m : ℕ, Nonempty (Fin m ≃ Choices n s N K) :=
    ⟨_,⟨(Fintype.equivFin _).symm⟩⟩
  obtain ⟨e⟩ := e
  let P := fun a => Sum.elim (side D) (fun G => G.val) (e a).1
  let L := fun a => Sum.elim id (fun _ => (0:Fin N)) (e a).1
  let F := univ.filter fun a => (e a).1.isRight
  have cop (b : Fin N ⊕ {G : Finset (Fin n) // G.card*s = n})
      (G : Finset (Fin n)) (eq : Sum.elim (side D) (fun g => g.val) b = G) :
      K ≤ (univ.filter fun a => G ⊆ P a).card := by
    let box := fun i => e.symm (b, i)
    have inj : Function.Injective box := fun i j h => (Prod.mk.inj (e.symm.injective h)).2
    have sub : univ.image box ⊆ univ.filter fun a => G ⊆ P a := by
      intro a h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      apply mem_filter.mpr
      exact ⟨mem_univ _,by simp only [P,box,Equiv.apply_symm_apply,eq,Subset.rfl]⟩
    simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card sub
  have z := cop (.inl 0) (side D 0) rfl
  refine ⟨m,P,L,F,z.trans (by simpa using (card_le_univ (univ.filter fun a => side D 0 ⊆ P a))),
    sr,hr,pool,?_,?_,fun G h => cop (.inr ⟨G,h⟩) G rfl,fun j => cop (.inl j) (side D j) rfl⟩
  · intro a ha
    cases hj : (e a).1 with
    | inl j => simp [F,hj] at ha
    | inr g => simpa [P,hj] using g.property
  intro a ha
  cases hj : (e a).1 with
  | inl j => simp [P,L,hj]
  | inr g => simp [F,hj] at ha

private def ballot (P : Fin m → Finset (Fin n)) (i : Fin n) :=
  univ.filter fun a => i ∈ P a

omit [NeZero n] in
private lemma count (P : Fin m → Finset (Fin n)) (W : Finset (Fin m)) (i : Fin n) :
    util P W i = ((ballot P i ∩ W).card:ℝ) := by
  have eq : ballot P i ∩ W = W.filter fun a => i ∈ P a := by ext; simp [ballot,and_comm]
  rw [eq]
  simp only [util,ind,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

omit [NeZero n] in
private lemma common (P : Fin m → Finset (Fin n)) (G : Finset (Fin n)) :
    (univ.filter fun a => ∀ i ∈ G, a ∈ ballot P i) =
    (univ.filter fun a => G ⊆ P a) := by
  ext a
  simp [ballot,subset_iff]

private lemma fail {B T : ℕ} (o : Layout D s K P L F)
    (hc : B = 1048576*(c+2)) (hy : T = (c+1)*2^B)
    (hr : r = 1048576*T) (hK : K = s*(r*T))
    (enough : (K:ℝ)^2 * r < N) (km : K ≤ m) (σ : Equiv.Perm (Fin m)) :
    ∃ k ≤ K, ∃ l, 1 ≤ l ∧ ∃ G : Finset (Fin n),
      is_ejr_cohesive_group (ballot P) k l G ∧
      let W := univ.filter fun a => (σ a).val < k
      (∑ i ∈ G, (ballot P i ∩ W).card) + c*G.card < l*G.card ∧
      (k = K ∨ ∀ i ∈ G, (ballot P i ∩ W).card + c < l) := by
  let W := fun t : ℕ => univ.filter fun a => (σ a).val < s*t
  have mono : Monotone W := by
    intro a b h i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 (Nat.mul_le_mul_left s h)⟩
  have bound (t) (ht : t ≤ r*T) : s*t ≤ K := by rw [hK]; exact Nat.mul_le_mul_left _ ht
  have card (t) (ht : t ≤ r*T) : (W t).card = s*t := by
    calc
      _ = (univ.filter fun i : Fin m => i.val < s*t).card :=
        card_equiv σ fun _ => by simp [W]
      _ = s*t := by rw [Fin.card_filter_val_lt,min_eq_right ((bound t ht).trans km)]
  by_contra bad
  apply crash o hc hy hr hK enough W mono card
  intro t ht l lp G hqs hco
  have ct := card t ht
  have co : is_ejr_cohesive_group (ballot P) (s*t) l G := by
    rw [is_ejr_cohesive_group,common,← ct]
    exact ⟨hqs,hco⟩
  by_cases low : (∑ i ∈ G, (ballot P i ∩ W t).card) + c*G.card < l*G.card
  · right
    have no : ¬ (s*t = K ∨ ∀ i ∈ G, (ballot P i ∩ W t).card + c < l) :=
      fun p => bad ⟨s*t,bound t ht,l,lp,G,co,low,p⟩
    push Not at no
    obtain ⟨neq,i,hi,le⟩ := no
    refine ⟨ct.trans_lt (lt_of_le_of_ne (bound t ht) neq),i,hi,?_⟩
    rw [count,sub_le_iff_le_add]
    exact_mod_cast le
  left
  simp only [count]
  have s0 : (l:ℝ)*G.card ≤ (∑ i ∈ G, ((ballot P i ∩ W t).card:ℝ)) + (c:ℝ)*G.card := by
    exact_mod_cast le_of_not_gt low
  linarith only [s0]

private lemma construct (c B T r s K N : ℕ) (hc : B = 1048576*(c+2)) (hy : T = (c+1)*2^B)
    (hr : r = 1048576*T) (hs : s = r+1) (hK : K = s*(r*T)) (hN : N = K^2*r+1) :
    ∃ (n m : ℕ) (A : Fin n → Finset (Fin m)), 0 < n ∧ K ≤ m ∧
      ∀ σ : Equiv.Perm (Fin m), ∃ k ≤ K, ∃ l, 1 ≤ l ∧ ∃ G : Finset (Fin n),
        is_ejr_cohesive_group A k l G ∧
        let W := univ.filter fun a => (σ a).val < k
        (∑ i ∈ G, (A i ∩ W).card) + c*G.card < l*G.card ∧
        (k = K ∨ ∀ i ∈ G, (A i ∩ W).card + c < l) := by
  have tp : 0 < T := by rw [hy]; positivity
  have rp : 4 ≤ r := by omega
  have sp : 0 < s := by omega
  have np : 0 < s*r^N := by positivity
  have : NeZero r := ⟨by omega⟩
  have : NeZero N := ⟨by omega⟩
  have : NeZero (s*r^N) := ⟨np.ne'⟩
  obtain ⟨D⟩ := digits r N s
  obtain ⟨m,P,L,F,km,o⟩ := create D rp hs ⟨r^N,rfl⟩ K
  refine ⟨s*r^N,m,ballot P,np,km,fail o hc hy hr hK ?_ km⟩
  exact_mod_cast (show K^2*r < N by omega)

end
end EJRFall

theorem ejr_no_constant_average_loss (c : ℕ) :
    ∃ (n m K : ℕ) (A : Fin n → Finset (Fin m)), 0 < n ∧ K ≤ m ∧
      ∀ σ : Equiv.Perm (Fin m), ∃ k ≤ K, ∃ l, 1 ≤ l ∧ ∃ G : Finset (Fin n),
        is_ejr_cohesive_group A k l G ∧
        let W := Finset.univ.filter fun a => (σ a).val < k
        (∑ i ∈ G, (A i ∩ W).card) + c*G.card < l*G.card ∧
        (k = K ∨ ∀ i ∈ G, (A i ∩ W).card + c < l) := by
  obtain ⟨n,m,A,hn,km,bad⟩ := EJRFall.construct c _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
  exact ⟨n,m,_,A,hn,km,bad⟩
