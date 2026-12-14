import AFTD.Prelude
import AFTD.Kb.Physics.IsOddGapSymmetricSpringChain
import AFTD.Kb.Physics.SpringChainStiffness
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.V
import AFTD.Kb.Tcs.G

/-!
# spring_chain_from_spectral_cuts

Topic: classical_mechanics   Node: 80b2a137500f

Provenance: helper lemma. Helper for the arbitrary-length upper direction of AFTD OP-3551. The inverse construction for free chains is in arXiv:2008.01685, Sections III–V. Related inverse spectral weights for persymmetric Jacobi matrices are in arXiv:1110.6474 and arXiv:1605.00708. Here the discrete orthogonal-polynomial sums are written directly as reciprocals of products across subsets, for a reduction to scalar inequalities.

Given natural n,D, let ω on Fin (n+1) start at zero and have successive gaps equal to odd natural numbers at most D. For any subset S of the indices let Z(S,s) sum, over s-element subsets I of S, the reciprocal of the product of |ω_i²−ω_j²| over i in I and j in S outside I. Put U_s=Z(all,s) and V_s=Z(all except zero,s). Then m_i=V_i²/(U_i U_{i+1}) for 0≤i≤n and k_i=V_i V_{i+1}/U_{i+1}² for 0≤i<n satisfy is_odd_gap_symmetric_spring_chain n D m k.
-/

namespace CradleCuts

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]
noncomputable def factors (x : α → ℝ) (I : Finset α) (j : α) := ∏ i ∈ I, (x i - x j)
noncomputable def dd (x : α → ℝ) (J : Finset α) (f : α → ℝ) :=
  ∑ j ∈ J, f j / factors x (J.erase j) j

variable {x : α → ℝ}

omit [Fintype α] [DecidableEq α] in
theorem nz (hx : Function.Injective x) {I : Finset α} {j : α} (h : j ∉ I) :
    factors x I j ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact sub_ne_zero.mpr (hx.ne (show i ≠ j from fun e => h (e ▸ hi)))

theorem step (hx : Function.Injective x) (J : Finset α) (f : α → ℝ)
    (c : ℝ) (p : α) (hp : p ∈ J) :
    dd x J (fun i => (c-x i)*f i) = dd x (J.erase p) f + (c-x p)*dd x J f := by
  unfold dd
  rw [Finset.mul_sum,← sub_eq_iff_eq_add,← Finset.sum_sub_distrib,
    ← Finset.sum_erase_add _ _ hp]
  simp only [mul_div_assoc',sub_self,add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨e,ih⟩ := Finset.mem_erase.mp hi
  have q : p ∈ J.erase i := Finset.mem_erase.mpr ⟨Ne.symm e,hp⟩
  have eq : factors x (J.erase i) i = (x p-x i)*factors x ((J.erase p).erase i) i := by
    unfold factors
    rw [Finset.erase_right_comm (s:=J) (a:=p) (b:=i),Finset.mul_prod_erase _ (fun t => x t - x i) q]
  have a := nz hx (Finset.notMem_erase i (J.erase p))
  have b := sub_ne_zero.mpr (hx.ne e.symm)
  rw [eq]
  field_simp
  ring

theorem unit_dd (hx : Function.Injective x) (J : Finset α) (pos : 0 < J.card) :
    dd x J (fun _ => 1) = if J.card = 1 then 1 else 0 := by
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    by_cases h : J.card = 1
    · obtain ⟨p,rfl⟩ := Finset.card_eq_one.mp h
      simp [dd,factors]
    obtain ⟨p,hp,q,hq,e⟩ := Finset.one_lt_card.mp (show 1 < J.card by omega)
    have a := step hx J (fun _ => 1) 0 p hp
    have b := step hx J (fun _ => 1) 0 q hq
    have c := ih (J.erase p) (Finset.erase_ssubset hp) (by rw [Finset.card_erase_of_mem hp]; omega)
    have d := ih (J.erase q) (Finset.erase_ssubset hq) (by rw [Finset.card_erase_of_mem hq]; omega)
    rw [Finset.card_erase_of_mem hp] at c
    rw [Finset.card_erase_of_mem hq] at d
    rw [c] at a
    rw [d] at b
    rw [if_neg h]
    exact (mul_eq_zero.mp (show (x p-x q)*dd x J (fun _ => 1) = 0 by linarith only [a,b])).resolve_left
      (sub_ne_zero.mpr (hx.ne e))

theorem dd_factors (hx : Function.Injective x) (I J : Finset α) (h : I.card < J.card) :
    dd x J (factors x I) = if I.card+1 = J.card then 1 else 0 := by
  induction I using Finset.induction_on generalizing J with
  | empty =>
    have a := unit_dd hx J (by simpa using h)
    simpa [dd,factors,eq_comm] using a
  | @insert l I hl ih =>
    rw [Finset.card_insert_of_notMem hl] at h ⊢
    obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    have e : factors x (insert l I) = fun j => (x l-x j)*factors x I j := by
      funext j; exact Finset.prod_insert hl
    rw [e,step hx J _ _ p hp,ih _ (by rw [Finset.card_erase_of_mem hp]; omega),
      ih J (by omega),if_neg (show I.card+1 ≠ J.card by omega),mul_zero,add_zero,
      Finset.card_erase_of_mem hp]
    split_ifs <;> first | rfl | omega

theorem dd_times (hx : Function.Injective x) (I J : Finset α) (h : I.card+1 < J.card) :
    dd x J (fun i => x i * factors x I i) = if I.card+2 = J.card then -1 else 0 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  have e := step hx J (factors x I) 0 p hp
  rw [dd_factors hx I _ (by rw [Finset.card_erase_of_mem hp]; omega),
    dd_factors hx I J (by omega), if_neg (show I.card+1 ≠ J.card by omega),
    mul_zero,add_zero,Finset.card_erase_of_mem hp] at e
  simp only [dd,zero_sub,neg_mul,neg_div,Finset.sum_neg_distrib] at e
  unfold dd
  split_ifs at e ⊢ <;> first | omega | linarith

end CradleCuts

namespace CradleCuts

open Finset

variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def crossW (x : α → ℝ) (I B : Finset α) :=
  (∏ i ∈ I, ∏ b ∈ B, |x i - x b|)⁻¹

noncomputable def W (x : α → ℝ) (S I : Finset α) := crossW x I (S \ I)

noncomputable def Z (x : α → ℝ) (S : Finset α) (s : ℕ) :=
  ∑ I ∈ S.powersetCard s, W x S I

noncomputable def P (x : α → ℝ) (s : ℕ) (j : α) :=
  ∑ I ∈ (Finset.univ : Finset α).powersetCard s, W x univ I * factors x I j

noncomputable def massWt (x : α → ℝ) (i : α) := W x univ {i}

variable {x : α → ℝ}

omit [Fintype α] [DecidableEq α] in
theorem symmC (x : α → ℝ) (I B : Finset α) : crossW x I B = crossW x B I := by
  unfold crossW
  rw [Finset.prod_comm]
  congr 1
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => abs_sub_comm _ _

omit [Fintype α] in
theorem Wpos (hx : Function.Injective x) (S I : Finset α) : 0 < W x S I := by
  apply inv_pos.mpr
  refine Finset.prod_pos fun i hi => Finset.prod_pos fun j hj => ?_
  exact abs_pos.mpr (sub_ne_zero.mpr (hx.ne (show i ≠ j from
    fun e => (Finset.mem_sdiff.mp hj).2 (e ▸ hi))))

theorem Zpos (hx : Function.Injective x) (S : Finset α) (s : ℕ) (hs : s ≤ S.card) :
    0 < Z x S s :=
  Finset.sum_pos (fun _ _ => Wpos hx _ _) (Finset.powersetCard_nonempty.mpr hs)

theorem Zrev (x : α → ℝ) (S : Finset α) (s : ℕ) (hs : s ≤ S.card) :
    Z x S (S.card-s) = Z x S s := by
  symm
  unfold Z
  refine Finset.sum_bij' (fun I _ => S \ I) (fun I _ => S \ I) ?_ ?_ ?_ ?_ ?_
  · intro I h
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h1,h2]⟩
  · intro I h
    obtain ⟨h1,h2⟩ := Finset.mem_powersetCard.mp h
    exact Finset.mem_powersetCard.mpr ⟨sdiff_subset,by rw [card_sdiff_of_subset h1,h2]; omega⟩
  · exact fun I h => Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp h).1
  · exact fun I h => Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp h).1
  · intro I h
    unfold W
    rw [Finset.sdiff_sdiff_eq_self (Finset.mem_powersetCard.mp h).1,symmC]

theorem Wzero (x : α → ℝ) (p : α) (h : ∀ i, x p ≤ x i) (hx : Function.Injective x)
    (I : Finset α) (hp : p ∉ I) :
    W x univ I * factors x I p = W x (univ.erase p) I := by
  have e : (univ : Finset α) \ I = insert p (univ.erase p \ I) := by
    ext i
    simp only [mem_sdiff,mem_insert,mem_erase,mem_univ,true_and,and_true]
    by_cases eq : i = p
    · subst i; simp [hp]
    · simp [eq]
  have a : p ∉ univ.erase p \ I := by simp
  have b (i : α) : |x i-x p| = x i-x p := abs_of_nonneg (sub_nonneg.mpr (h _))
  have z := nz hx hp
  unfold W crossW
  rw [e]
  simp_rw [prod_insert a,b,prod_mul_distrib]
  unfold factors at z ⊢
  rw [mul_inv, mul_right_comm, inv_mul_cancel₀ z, one_mul]

theorem Pzero (x : α → ℝ) (p : α) (h : ∀ i, x p ≤ x i) (hx : Function.Injective x)
    (s : ℕ) : P x s p = Z x (univ.erase p) s := by
  have sub : (univ.erase p).powersetCard s ⊆ (univ : Finset α).powersetCard s := by
    intro I hI
    exact mem_powersetCard.mpr ⟨subset_univ _, (mem_powersetCard.mp hI).2⟩
  unfold P Z
  rw [← Finset.sum_subset sub (f := fun I => W x univ I * factors x I p)]
  · refine sum_congr rfl fun I hI => Wzero x p h hx I ?_
    exact fun e => (notMem_erase _ _) ((mem_powersetCard.mp hI).1 e)
  · intro I hi hi'
    have e : p ∈ I := by
      by_contra ep
      apply hi'
      exact mem_powersetCard.mpr ⟨fun i he => mem_erase.mpr
        ⟨fun eq => ep (eq ▸ he),mem_univ _⟩,(mem_powersetCard.mp hi).2⟩
    unfold factors
    rw [prod_eq_zero e (by simp),mul_zero]

end CradleCuts

namespace CradleCuts

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {x : α → ℝ}

theorem merge (hx : Function.Injective x) (I : Finset α) (j : α) (h : j ∉ I) :
    massWt x j * W x univ I * factors x I j =
      W x univ (insert j I) / factors x I j := by
  let B := (univ : Finset α) \ insert j I
  have b : j ∉ B := by simp [B]
  have nb := nz hx b
  have ni := nz hx h
  have e : (univ : Finset α) \ I = insert j B := by
    ext i
    by_cases hj : i = j
    · subst i; simp [h]
    · simp [B,hj]
  have w1 : W x univ I = |factors x I j|⁻¹ * crossW x I B := by
    unfold W
    rw [e]
    unfold factors crossW
    simp_rw [prod_insert b,prod_mul_distrib,Finset.abs_prod,mul_inv]
  have w2 : W x univ (insert j I) = |factors x B j|⁻¹ * crossW x I B := by
    change crossW x (insert j I) B = _
    unfold crossW factors
    rw [prod_insert h,Finset.abs_prod,mul_inv]
    congr 2
    exact prod_congr rfl fun _ _ => abs_sub_comm _ _
  have w3 : massWt x j = (|factors x I j| * |factors x B j|)⁻¹ := by
    have u : (univ : Finset α) \ {j} = I ∪ B := by
      ext i
      by_cases hj : i = j
      · subst i; simp [h,b]
      · by_cases hi : i ∈ I <;> simp [hi,hj,B]
    have d : Disjoint I B := disjoint_left.mpr fun i hi hi' =>
      (mem_sdiff.mp hi').2 (mem_insert_of_mem hi)
    unfold massWt W
    rw [u,symmC]
    unfold crossW factors
    simp only [prod_singleton,prod_union d,Finset.abs_prod]
  rw [w1,w2,w3]
  field_simp
  rw [sq_abs, mul_comm]

theorem regroup (hx : Function.Injective x) (s : ℕ) (f : α → ℝ) :
    ∑ j, massWt x j * P x s j * f j =
      ∑ J ∈ (univ : Finset α).powersetCard (s+1), W x univ J * dd x J f := by
  let U := (univ : Finset α).powersetCard s
  let V := (univ : Finset α).powersetCard (s+1)
  let g := fun j I => massWt x j * (W x univ I * factors x I j) * f j
  let q := fun j J => W x univ J * (f j / factors x (J.erase j) j)
  have aux (j : α) : ∑ I ∈ U, g j I = ∑ J ∈ V, if j ∈ J then q j J else 0 := by
    have h : (∑ I ∈ U, g j I) = ∑ I ∈ U with j ∉ I, g j I := by
      symm
      apply Finset.sum_subset (filter_subset _ _)
      intro I hI hn
      have u : j ∈ I := by simpa [hI] using hn
      unfold g factors
      rw [prod_eq_zero u (by simp)]
      ring
    rw [h,←sum_filter]
    refine Finset.sum_bij' (fun I _ => insert j I) (fun J _ => J.erase j) ?_ ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨a,b⟩ := mem_filter.mp hI
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_insert_of_notMem b,(mem_powersetCard.mp a).2]⟩, mem_insert_self _ _⟩
    · intro J hJ
      obtain ⟨a,b⟩ := mem_filter.mp hJ
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,by
        rw [card_erase_of_mem b,(mem_powersetCard.mp a).2]; omega⟩,notMem_erase _ _⟩
    · exact fun I hI => erase_insert (mem_filter.mp hI).2
    · exact fun J hJ => insert_erase (mem_filter.mp hJ).2
    · intro I hI
      have b := (mem_filter.mp hI).2
      unfold g q
      rw [erase_insert b,←mul_assoc,merge hx I j b]
      ring
  unfold P
  simp only [Finset.mul_sum,Finset.sum_mul]
  change (∑ j, ∑ I ∈ U, g j I) = _
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [←sum_filter]
  have e : univ.filter (fun j => j ∈ J) = J := by ext; simp
  rw [e,dd,Finset.mul_sum]

end CradleCuts

namespace CradleCuts

open Finset

variable {α : Type} [Fintype α] [DecidableEq α] {x : α → ℝ}

theorem basic (hx : Function.Injective x) (s t : ℕ) (h : t ≤ s) :
    ∑ j, massWt x j * P x s j * P x t j =
      if t=s then Z x univ t * Z x univ (s+1) else 0 := by
  have eq (J : Finset α) (hj : J ∈ (univ : Finset α).powersetCard (s+1)) :
      dd x J (P x t) = if t=s then Z x univ t else 0 := by
    have jc := (mem_powersetCard.mp hj).2
    unfold dd P
    simp only [Finset.sum_div]
    rw [Finset.sum_comm]
    let U := (univ : Finset α).powersetCard t
    have aux (I : Finset α) (hi : I ∈ U) :
        ∑ j ∈ J, W x univ I * factors x I j / factors x (J.erase j) j =
        W x univ I * (if t=s then 1 else 0) := by
      have ic := (mem_powersetCard.mp hi).2
      simp_rw [mul_div_assoc, ← Finset.mul_sum]
      rw [show (∑ j ∈ J, factors x I j / factors x (J.erase j) j) = _ from
        dd_factors hx I J (by omega),ic,jc]
      simp
    rw [Finset.sum_congr rfl aux,←Finset.sum_mul]
    split <;> simp [Z,U]
  rw [regroup hx s (P x t)]
  rw [Finset.sum_congr rfl (fun J hJ => congrArg (W x univ J * ·) (eq J hJ)),
    ← Finset.sum_mul]
  split <;> simp [Z,mul_comm]

theorem off (hx : Function.Injective x) (s t : ℕ) (h : t < s) :
    ∑ j, massWt x j * P x s j * (x j * P x t j) =
      if t+1=s then -(Z x univ t * Z x univ (s+1)) else 0 := by
  have eq (J : Finset α) (hj : J ∈ (univ : Finset α).powersetCard (s+1)) :
      dd x J (fun j => x j * P x t j) = if t+1=s then -Z x univ t else 0 := by
    have jc := (mem_powersetCard.mp hj).2
    unfold dd P
    simp only [Finset.mul_sum,Finset.sum_div]
    rw [Finset.sum_comm]
    let U := (univ : Finset α).powersetCard t
    have aux (I : Finset α) (hi : I ∈ U) :
        ∑ j ∈ J, x j * (W x univ I * factors x I j) / factors x (J.erase j) j =
        W x univ I * (if t+1=s then -1 else 0) := by
      have ic := (mem_powersetCard.mp hi).2
      have e := dd_times hx I J (by omega)
      rw [ic,jc,show t+2 = (t+1)+1 by omega] at e
      simp only [Nat.add_right_cancel_iff] at e
      rw [←e,dd, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [Finset.sum_congr rfl aux,←Finset.sum_mul]
    split <;> simp [Z,U]
  rw [regroup hx s (fun j => x j * P x t j)]
  rw [Finset.sum_congr rfl (fun J hJ => congrArg (W x univ J * ·) (eq J hJ)),
    ← Finset.sum_mul]
  split <;> simp [Z,mul_comm]

end CradleCuts

namespace CradleCuts

open Finset

variable {n : ℕ}

theorem entries (k : Fin n → ℝ) (i j : Fin (n+1)) (h : j < i) :
    spring_chain_stiffness k i j =
      if j.val+1 = i.val then -k ⟨j.val,by omega⟩ else 0 := by
  let a : Fin n := ⟨j.val,by omega⟩
  have e : a.castSucc = j := Fin.ext rfl
  have u : i ≠ a.castSucc := e ▸ h.ne'
  have w : j ≠ a.succ := by apply Fin.ne_of_val_ne; simp [a]
  rw [spring_chain_stiffness,Matrix.of_apply,Finset.sum_eq_single a]
  · by_cases r : j.val+1 = i.val
    · have p : i = a.succ := Fin.ext r.symm
      rw [if_pos p,if_neg u,if_neg w,if_pos e.symm,if_pos r]
      simp [a]
    · have p : i ≠ a.succ := fun he => r (congrArg Fin.val he.symm)
      simp [p,u,r]
  · intro b hb hba
    have q : j ≠ b.castSucc := fun he => hba (Fin.ext (congrArg (fun z : Fin (n+1) => z.val) he.symm))
    by_cases h1 : j = b.succ
    · have h2 : i ≠ b.succ := fun v => h.ne' (v.trans h1.symm)
      have h3 : i ≠ b.castSucc := by
        have eq : j.val = b.val+1 := congrArg Fin.val h1
        apply Fin.ne_of_val_ne
        rw [Fin.val_castSucc]
        omega
      simp [h2,h3]
    · simp [q,h1]
  · simp

theorem rows (k : Fin n → ℝ) (i : Fin (n+1)) :
    ∑ j, spring_chain_stiffness k i j = 0 := by
  simp only [spring_chain_stiffness,Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum]
  simp [Finset.sum_sub_distrib]

theorem mirror (k : Fin n → ℝ) (i j : Fin (n+1)) :
    spring_chain_stiffness k i j = spring_chain_stiffness k j i := by
  simp only [spring_chain_stiffness,Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem eigen_of_rows (k : Fin n → ℝ) (m x : Fin (n+1) → ℝ) (x0 : x 0 = 0)
    (w : Fin (n+1) → ℝ) (X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hc : ∀ i, X i 0 = 1) (hr : ∀ j, X 0 j ≠ 0)
    (h1 : ∀ i j, ∑ l, X i l * (w l * X j l * m j) = if i=j then 1 else 0)
    (h2 : ∀ i j, j < i →
      (∑ l, (x l * (m i*X i l)) * (w l * X j l * m j)) = spring_chain_stiffness k i j) :
    ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 := by
  let Y : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun l j => w l * X j l * m j
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i l => x l * (m i*X i l)
  have hxy : X*Y = 1 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.one_apply]
    exact h1 i j
  have hyx : Y*X = 1 := mul_eq_one_comm.mp hxy
  have cb : B*Y*X = B := by rw [Matrix.mul_assoc,hyx,Matrix.mul_one]
  have eq (i j) (hne : i ≠ j) : (B*Y) i j = spring_chain_stiffness k i j := by
    rcases lt_or_gt_of_ne hne with h|h
    · rw [mirror,←h2 j i h,Matrix.mul_apply]
      simp only [B,Y,Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · exact h2 i j h
  have all : spring_chain_stiffness k = B*Y := by
    ext i j
    by_cases e : i = j
    · subst j
      have t : ∑ j, (B*Y) i j = 0 := by
        have hh := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℝ => M i 0) cb
        simpa only [Matrix.mul_apply, hc, mul_one, B, Matrix.of_apply, x0, zero_mul] using hh
      have z := rows k i
      have e : ∑ j ∈ univ.erase i, spring_chain_stiffness k i j =
          ∑ j ∈ univ.erase i, (B*Y) i j :=
        sum_congr rfl fun j hj => (eq i j (mem_erase.mp hj).1.symm).symm
      rw [←sum_erase_add _ _ (mem_univ i), e] at z
      rw [←sum_erase_add _ _ (mem_univ i)] at t
      linarith
    · exact (eq _ _ e).symm
  intro j
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨fun i => X i j, fun he => hr j (congrFun he 0), ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, Matrix.smul_mulVec]
  funext i
  rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec_diagonal]
  change (spring_chain_stiffness k * X) i j = _
  rw [all,cb]
  rfl

end CradleCuts

namespace CradleCuts

open Finset

theorem spectrum {n : ℕ} (x : Fin (n+1) → ℝ) (x0 : x 0 = 0) (hx : StrictMono x) :
    let U := Z x univ
    let V := Z x (univ.erase 0)
    let m := fun i : Fin (n+1) => V i.val ^ 2 / (U i.val * U (i.val+1))
    let k := fun i : Fin n => V i.val * V (i.val+1) / U (i.val+1)^2
    (∀ i, 0 < m i) ∧ (∀ i, 0 < k i) ∧ (∀ i, m i.rev = m i) ∧
    (∀ i, k i.rev = k i) ∧ ∀ j, (spring_chain_stiffness k - x j • Matrix.diagonal m).det = 0 := by
  intro U V m k
  have uc : (univ : Finset (Fin (n+1))).card = n+1 := by simp
  have vc : ((univ : Finset (Fin (n+1))).erase 0).card = n := by
    rw [card_erase_of_mem (mem_univ _),uc]; omega
  have pu (i : ℕ) (hi : i ≤ n+1) : 0 < U i := Zpos hx.injective _ _ (by omega)
  have pv (i : ℕ) (hi : i ≤ n) : 0 < V i := Zpos hx.injective _ _ (by omega)
  have ru (i : ℕ) (hi : i ≤ n+1) : U (n+1-i) = U i := by
    simpa only [uc] using Zrev x univ i (by omega)
  have rv (i : ℕ) (hi : i ≤ n) : V (n-i) = V i := by
    simpa only [vc] using Zrev x (univ.erase 0) i (by omega)
  let X : Matrix (Fin (n+1)) (Fin (n+1)) ℝ := Matrix.of fun i j => P x i.val j / V i.val
  refine ⟨fun i => div_pos (pow_pos (pv _ (by omega)) 2)
      (mul_pos (pu _ (by omega)) (pu _ (by omega))),
    fun i => div_pos (mul_pos (pv _ (by omega)) (pv _ (by omega))) (pow_pos (pu _ (by omega)) 2),
    ?_,?_,eigen_of_rows k m x x0 (massWt x) X ?_ ?_ ?_ ?_⟩
  · intro i
    unfold m
    rw [Fin.val_rev,show n+1-(i.val+1) = n-i.val by omega, rv _ (by omega),
      show n-i.val+1 = n+1-i.val by omega,ru _ (by omega),
      show n-i.val = n+1-(i.val+1) by omega,ru _ (by omega),mul_comm]
  · intro i
    unfold k
    rw [Fin.val_rev,rv _ (by omega),show n-(i.val+1)+1 = n-i.val by omega,rv _ (by omega),
      show n-i.val = n+1-(i.val+1) by omega,ru _ (by omega),mul_comm]
  · intro i
    have e : P x i.val 0 = V i.val :=
      Pzero x 0 (fun j => hx.monotone (Fin.zero_le j)) hx.injective _
    exact div_eq_one_iff_eq (pv _ (by omega)).ne' |>.mpr e
  · intro j
    have e : P x 0 j = 1 := by simp [P,factors,W,crossW]
    change P x 0 j / V 0 ≠ 0
    rw [e]
    exact div_ne_zero one_ne_zero (pv _ (by omega)).ne'
  · intro i j
    have base : ∑ l, massWt x l * P x i.val l * P x j.val l =
        if i=j then U i.val*U (i.val+1) else 0 := by
      by_cases eq : i=j
      · subst j; simpa [U] using basic hx.injective i.val i.val le_rfl
      rw [if_neg eq]
      rcases lt_or_gt_of_ne eq with h|h
      · have a := basic hx.injective j.val i.val (by omega)
        rw [if_neg (by omega : i.val ≠ j.val)] at a
        rw [←a]
        exact sum_congr rfl fun _ _ => by ring
      · have a := basic hx.injective i.val j.val (by omega)
        rwa [if_neg (by omega : j.val ≠ i.val)] at a
    calc
      _ = (∑ l, massWt x l * P x i.val l * P x j.val l) * m j / (V i.val * V j.val) := by
        rw [Finset.sum_mul,Finset.sum_div]
        simp only [X,Matrix.of_apply]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [base]
        split
        · rename_i eq; subst j
          have v := pv i.val (by omega)
          have u := pu i.val (by omega)
          have w := pu (i.val+1) (by omega)
          unfold m
          field_simp
        · simp
  · intro i j h
    calc
      _ = (∑ l, massWt x l * P x i.val l * (x l * P x j.val l)) *
          (m i * m j) / (V i.val * V j.val) := by
        rw [Finset.sum_mul,Finset.sum_div]
        simp only [X,Matrix.of_apply]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by
        rw [off hx.injective i.val j.val h, entries k i j h]
        change (if j.val+1=i.val then -(U j.val * U (i.val+1)) else 0) *
          (m i*m j)/(V i.val*V j.val) = _
        split
        · rename_i e
          have vi := pv i.val (by omega)
          have vj := pv j.val (by omega)
          have ui := pu i.val (by omega)
          have uj := pu j.val (by omega)
          have u1 := pu (i.val+1) (by omega)
          unfold m k
          simp only [e]
          field_simp
        · simp

end CradleCuts

theorem spring_chain_from_spectral_cuts {n D : ℕ} (ω : Fin (n+1) → ℝ)
    (h0 : ω 0 = 0) (hg : ∀ i : Fin n, ∃ t : ℕ, Odd t ∧ t ≤ D ∧
      ω i.succ - ω i.castSucc = (t : ℝ)) :
    let Z := fun (S : Finset (Fin (n+1))) (s : ℕ) =>
      ∑ I ∈ S.powersetCard s, (∏ i ∈ I, ∏ j ∈ S \ I, |(ω i)^2 - (ω j)^2|)⁻¹
    let U := Z Finset.univ
    let V := Z (Finset.univ.erase 0)
    let m := fun i : Fin (n+1) => V i.val ^ 2 / (U i.val * U (i.val+1))
    let k := fun i : Fin n => V i.val * V (i.val+1) / U (i.val+1)^2
    is_odd_gap_symmetric_spring_chain n D m k := by
  have hw : StrictMono ω := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    obtain ⟨t,p,_,e⟩ := hg i
    apply sub_pos.mp
    rw [e]
    exact_mod_cast p.pos
  have nn (i : Fin (n+1)) : 0 ≤ ω i := h0 ▸ hw.monotone (Fin.zero_le i)
  have hx : StrictMono (fun i => (ω i)^2) := fun i j e =>
    (sq_lt_sq₀ (nn i) (nn j)).mpr (hw e)
  obtain ⟨a,b,c,d,e⟩ := CradleCuts.spectrum (fun i => (ω i)^2) (by simp [h0]) hx
  exact ⟨a,b,c,d,ω,h0,e,hg⟩
