import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingMode
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower
import AFTD.Kb.Tcs.SkiBiddingDisjointBandBudget
import AFTD.Kb.Tcs.G

/-!
# ski_bidding_complex_envelope

Topic: online_algorithms   Node: 42e179f8433c

Provenance: helper lemma. Related work for OP-3623, arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. Reduction directly from arbitrary eigenvectors for the two spectral formulas.

For any ski or bidding complex mode at length m+1 and real t with 1<r≤‖z‖ where r=3−t² for ski or 4−t² for bidding, there exist SharpSki.Rows with m transitions, parameter r and coefficients (1+1/r,1/r) for ski or (1,1) for bidding.
-/

namespace SharpSki
open Finset
noncomputable section
set_option maxHeartbeats 1700000

lemma history (p : ℕ → ℕ) (D : ℕ → ℝ) (a b : ℝ) (m : ℕ)
    (back : ∀ i, i < m → p (i+1) ≤ i) :
    ∃ A : ℕ → ℝ, A 0 = 0 ∧ ∀ i, i < m → A (i+1)=a*A (p (i+1))+b*D i := by
  induction m with
  | zero => exact ⟨fun _ => 0,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨A,az,u⟩ := ih (fun i h => back i (by omega))
    let B := fun j => if j ≤ m then A j else a*A (p (m+1))+b*D m
    refine ⟨B,by simp [B,az],?_⟩
    intro i h
    have pp := back i h
    by_cases e : i=m
    · subst i
      simp [B,pp]
    have w : p (i+1) ≤ m := by omega
    simp [B,w,show i+1 ≤ m by omega,u i (by omega)]

lemma maxima (d : ℕ → ℂ) :
    ∃ R : ℕ → ℝ, Monotone R ∧ (∀ i, ‖d (i+1)‖ ≤ R i) ∧
      ∀ i, ∃ j ≤ i, R i=‖d (j+1)‖ := by
  have e (i : ℕ) : ∃ j ≤ i, ∀ k ≤ i, ‖d (k+1)‖ ≤ ‖d (j+1)‖ := by
    obtain ⟨j,hj,v⟩ := exists_max_image (range (i+1)) (fun j => ‖d (j+1)‖)
      ⟨0,mem_range.mpr (by omega)⟩
    exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),fun k hk => v k (mem_range.mpr (by omega))⟩
  choose j hj g using e
  exact ⟨fun i => ‖d (j i+1)‖,fun i l h => g l _ ((hj i).trans h),
    fun i => g i i le_rfl,fun i => ⟨j i,hj i,rfl⟩⟩

end
end SharpSki

open SharpSki Finset in
theorem ski_bidding_complex_envelope {ski : Bool} {m : ℕ} {p q : ℕ → ℕ} {z : ℂ} {d h A : ℕ → ℂ}
    (mode : ski_bidding_mode ski (m+1) p q z d h A)
    {t : ℝ} (pr : 1 < radius ski t) (le : radius ski t ≤ ‖z‖) :
    ∃ a : Rows, a.n = m ∧ a.r = radius ski t ∧ a.α = α ski t ∧ a.β = β ski t := by
  let r := SharpSki.radius ski t
  have rp : 0 < r := by unfold r;linarith
  have rz : 0 < ‖z‖ := rp.trans_le le
  have pa : 0 < SharpSki.α ski t := by unfold SharpSki.α;split <;> have := rp <;> unfold r at this <;> positivity
  have pb : 0 < SharpSki.β ski t := by unfold SharpSki.β;split <;> have := rp <;> unfold r at this <;> positivity
  obtain ⟨_,_,pn,back,mono,qq,az,ac,dd,hh,nn⟩ := mode
  let T := fun i => q i-1
  have tc (i) (hi : i ≤ m) : T i+1 = q i ∧ T i ≤ m ∧ i ≤ T i ∧ (i < m → i < T i) := by
    obtain ⟨a,b,c,_⟩ := qq i (Nat.lt_succ_of_le hi)
    unfold T
    by_cases k : q i = m+1
    · omega
    have := back _ a (by omega)
    omega
  have dual (i j : ℕ) (hi : i ≤ m) (hj : j < m) :
      i < p (j+1) ↔ T i ≤ j := by
    have v := qq i (Nat.lt_succ_of_le hi)
    have x := (tc i hi).1
    constructor
    · intro e
      by_contra! g
      have y := v.2.2.2 (j+1) (by omega) (by omega)
      omega
    intro e
    exact v.2.2.1.trans_le (mono _ _ (by omega) (by omega))
  have mt (i j : ℕ) (ij : i ≤ j) (hj : j ≤ m) : T i ≤ T j := by
    by_contra! e
    have y := (tc i (by omega)).2.1
    have g := (dual j (T j) hj (by omega)).mpr le_rfl
    exact e.not_ge ((dual i (T j) (by omega) (by omega)).mp (by omega))
  have bk (i) (hi : i < m) : p (i+1) ≤ i := Nat.le_of_lt_succ (back _ (by omega) (by omega))
  obtain ⟨R,rm,ub,hit⟩ := SharpSki.maxima d
  have pm : 0 < R m := by
    by_contra! g
    have zd (i) (hi : 1 ≤ i) (im : i ≤ m+1) : d i = 0 := by
      have z0 := (ub (i-1)).trans ((rm (show i-1 ≤ m by omega)).trans g)
      rw [Nat.sub_add_cancel hi] at z0
      exact norm_le_zero_iff.mp z0
    have zn : z ≠ 0 := norm_pos_iff.mp rz
    rcases nn with ⟨j,l,u,v⟩|⟨s,j,l,u,v⟩
    · exact v (zd _ l u)
    have za (i) (hi : i ≤ m) : A i = 0 := by
      induction i using Nat.strong_induction_on with
      | h i ih =>
        cases i with
        | zero => exact az
        | succ i =>
          have b := bk i hi
          have x := ih (p (i+1)) (by omega) (by omega)
          have y := hh s (i+1) (by omega) (by omega)
          rw [x,zd _ (by omega) (by omega),add_zero] at y
          rw [ac _ (by omega) (by omega),x,if_pos s,(mul_eq_zero.mp y).resolve_left zn,add_zero]
    have y := hh s j l u
    have := back j l u
    rw [za _ (by omega),zd _ l u.le,add_zero] at y
    exact v ((mul_eq_zero.mp y).resolve_left zn)
  let pad := fun i : ℕ => R m*r^i/r^m
  have pp (i) : 0 < pad i := by unfold pad;positivity
  have ps (i) : r*pad i = pad (i+1) := by unfold pad;rw [pow_succ];ring
  have mp : Monotone pad := monotone_nat_of_le_succ (fun i => by
    rw [← ps]; exact le_mul_of_one_le_left (pp i).le pr.le)
  let D := fun i => max (R i) (pad i)
  have pd (i) : 0 < D i := (pp i).trans_le (le_max_right ..)
  have md : Monotone D := fun _ _ e => max_le_max (rm e) (mp e)
  obtain ⟨B,bz,bc⟩ := SharpSki.history p D (SharpSki.α ski t) (SharpSki.β ski t) m bk
  have dom (i) (hi : i ≤ m) : ‖A i‖ ≤ B i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      cases i with
      | zero => simp [az,bz]
      | succ i =>
        have u := ih _ (Nat.lt_succ_of_le (bk i hi)) ((bk i hi).trans (by omega))
        have y : ‖d (i+1)‖ ≤ D i := (ub i).trans (le_max_left ..)
        rw [ac _ (by omega) (by omega),bc i hi]
        apply (norm_add_le ..).trans
        unfold SharpSki.α SharpSki.β
        split_ifs with s
        · have j := congrArg norm (hh s (i+1) (by omega) (by omega))
          rw [norm_mul] at j
          have w : r*‖h (i+1)‖ ≤ B (p (i+1))+D i :=
            (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
              (j.le.trans ((norm_add_le ..).trans (add_le_add u y)))
          have z1 := (le_div_iff₀ rp).mpr (show ‖h (i+1)‖*r ≤ B (p (i+1))+D i by linarith)
          apply (add_le_add u z1).trans_eq
          unfold r
          ring
        · simpa using add_le_add u y
  have mon (i j : ℕ) (e : i ≤ j) (hj : j ≤ m) : B i ≤ B j := by
    induction i using Nat.strong_induction_on generalizing j with
    | h i ih =>
      cases i with
      | zero => rw [bz];exact (norm_nonneg _).trans (dom _ hj)
      | succ i =>
        cases j with
        | zero => omega
        | succ j =>
          have v := ih _ (Nat.lt_succ_of_le (bk i (by omega))) _
            (mono _ _ e (by omega)) ((bk j hj).trans (by omega))
          rw [bc i (by omega),bc j hj]
          exact add_le_add (mul_le_mul_of_nonneg_left v pa.le)
            (mul_le_mul_of_nonneg_left (md (by omega)) pb.le)
  have right (i) (hi : i ≤ m) : r*D i ≤ B i + D (T i) := by
    obtain ⟨j,ji,ej⟩ := hit i
    have g : r*R i ≤ B i + D (T i) := by
      have v := congrArg norm (dd j (by omega))
      rw [norm_mul,← (tc j (by omega)).1] at v
      rw [ej]
      exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans
        (v.le.trans ((norm_add_le ..).trans (add_le_add
          ((dom j (by omega)).trans (mon j i ji hi))
          (((ub _).trans (le_max_left _ (pad (T j)))).trans (md (mt _ _ ji hi))))))
    unfold D at *
    rw [mul_max_of_nonneg _ _ rp.le]
    refine max_le g ?_
    rcases hi.eq_or_lt with e|e
    · subst i
      have e : pad m = R m := by unfold pad; field_simp
      rwa [e]
    rw [ps]
    exact le_add_of_nonneg_of_le ((norm_nonneg _).trans (dom _ hi))
      ((mp ((tc i hi).2.2.2 e)).trans (le_max_right ..))
  have last : T m=m := le_antisymm (tc m le_rfl).2.1 (tc m le_rfl).2.2.1
  exact ⟨⟨m,p,T,B,D,r,SharpSki.α ski t,SharpSki.β ski t,bz,fun _ _ => pd _,fun _ _ => md (Nat.le_succ _),bk,
    fun i hi => (tc i hi).2.1,dual,last,bc,fun i hi => mon _ _ (Nat.le_succ i) hi,right⟩,
    rfl,rfl,rfl,rfl⟩
