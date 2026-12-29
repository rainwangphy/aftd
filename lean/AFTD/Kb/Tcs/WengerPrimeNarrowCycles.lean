import AFTD.Prelude
import AFTD.Kb.Tcs.WengerPrimeOneShort
import AFTD.Kb.Tcs.WengerOneShortFromShift
import AFTD.Kb.Tcs.WengerShiftProjection
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.FiniteTranslateForestOrbits
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.ParallelDoubleSwitchOrbit
import AFTD.Kb.Tcs.MomentCurveTwoCrossings
import AFTD.Kb.Tcs.MomentCurveFreshPair
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wenger_prime_narrow_cycles

Topic: graphs   Node: 951293ec008b

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Direction control for extending from prime cells to arbitrary extension fields.

For every field of prime order p at least five, in dimension p−1 there are both full and one-pair-short alternating cycles presented by cyclically indexed labels and points. The labels are distinct, the points are distinct and both incidences hold at every step. The initial coordinates of consecutive points differ by one of 1, −1, 2, −2.
-/

open WGEmbed WGForest
namespace WGNarrow
variable {F : Type*} [Field F]

def Narrow (n k : ℕ) (F : Type*) [Field F] : Prop :=
    ∃ (x y : ℕ → Fin (n+1) → F), x k = x 0 ∧ y k = y 0 ∧
      Set.InjOn x (Set.Iio k) ∧ Set.InjOn y (Set.Iio k) ∧
      (∀ i < k, ∀ j : Fin n,
        y i j.succ + x i j.succ = y i 0 * x i j.castSucc ∧
        y i j.succ + x (i+1) j.succ = y i 0 * x (i+1) j.castSucc) ∧
      (∀ i < k, let a := y (i+1) 0 - y i 0
                a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2)

lemma projection (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p)
    (hp5 : 5 ≤ p) (d : ℕ) (hd : d + 2 = p) (B : Finset (Fin d → F))
    (hB : B.card * (p - 1) + 1 = p ^ d + (p - 1))
    (hbase : ∀ b : Fin d → F, b ⟨0, by omega⟩ = 0 → b ∈ B) :
    let S : ((Fin d → F) × F) → ((Fin d → F) × F) := fun x =>
      if x.1 + WGEmbed.moment x.2 ∈ B then
        (x.1 + WGEmbed.moment x.2 - WGEmbed.moment (x.2 + 1), x.2 + 2)
      else (x.1, x.2 + 1)
    (∀ x y, ∃ k : ℕ, S^[k] x = y) →
    ∀ (r : Fin d → F) (_hr : r ⟨0, by omega⟩ = 0)
      (_hfree : ∀ t : F, (r + WGEmbed.moment t ∈ B ↔ t = 0) ∧
       (r - WGEmbed.moment 1 + WGEmbed.moment t ∈ B ↔ t = 1)),
    let m := p ^ (d + 1)
    ∃ Y : ℕ → Fin (d + 1) → F,
      Y m = Y 0 ∧ Set.InjOn Y (Set.Iio m) ∧
      (∀ i < m, ∀ j : Fin (d + 1),
        Y (i + 1) j = Y i j + (Y (i + 1) 0 - Y i 0) * Y i 0 ^ j.val) ∧
      (∑ i ∈ Finset.range m, (Y (i + 1) 0 - Y i 0) * Y i 0 ^ (d + 1) = -2) ∧
      Y 0 0 = 1 ∧
      (∀ i < 2 * p - 1, Y (i + 1) 0 - Y i 0 = if i = p - 1 then 2 else 1) ∧
      (∀ i < m, Y (i+1) 0 - Y i 0 = 1 ∨ Y (i+1) 0 - Y i 0 = 2) := by
  intro S hS r hr hfree m
  change ∀ x y, ∃ k : ℕ, (WGShift.step B)^[k] x = y at hS
  have hc : Fintype.card ((Fin d → F) × F) = m := by
    simp [m, Fintype.card_prod, hf, pow_succ]
  obtain ⟨cl,hi,cover⟩ := WGShift.orbit (WGShift.step B) hS (r, 1) m hc
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F := F) p d (by omega)
  let Z (i : ℕ) := (WGShift.step B)^[i] (r, (1 : F))
  let X (x : (Fin d → F) × F) : Fin (d + 1) → F :=
    Fin.cons (α := fun _ => F) x.2 (fun j => x.1 j + P x.2 j)
  have nextZ (i : ℕ) : Z (i + 1) = WGShift.step B (Z i) :=
    Function.iterate_succ_apply' (WGShift.step B) i (r, (1 : F))
  have x0 (x : (Fin d → F) × F) : X x 0 = x.2 := by simp [X]
  have xs (x : (Fin d → F) × F) (j : Fin d) : X x j.succ = x.1 j + P x.2 j := by simp [X]
  have injX : Function.Injective X := by
    rintro ⟨a,t⟩ ⟨b,s⟩ eq
    have e := congrFun eq 0
    rw [x0, x0] at e
    change t = s at e
    subst s
    suffices a = b by rw [this]
    funext j
    have h := congrFun eq j.succ
    rw [xs, xs] at h
    exact add_right_cancel h
  refine ⟨fun i => X (Z i), congrArg X cl, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · intro i h j k eq
    exact hi h k (injX eq)
  · intro i _ j
    dsimp only
    rw [nextZ, x0, x0]
    cases j using Fin.cases with
    | zero =>
      rw [x0, x0, Fin.val_zero, pow_zero]
      ring
    | succ j =>
      rw [xs, xs, Fin.val_succ]
      unfold WGShift.step
      split
      · dsimp only
        rw [show (Z i).2 + 2 = (Z i).2 + 1 + 1 by ring, hP, hP]
        simp only [Pi.sub_apply, Pi.add_apply, WGEmbed.moment]
        ring
      · dsimp only
        rw [hP]
        ring
  · simp only [x0]
    refine Eq.trans ?_ (WGShift.total p hf hp5 hd B hB)
    refine Finset.sum_bij (fun i _ => Z i) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro i h j k eq
      exact hi (Finset.mem_range.mp h) (Finset.mem_range.mp k) eq
    · intro x _
      obtain ⟨i,h,e⟩ := cover x
      exact ⟨i,Finset.mem_range.mpr h,e⟩
    · intro i _
      rw [nextZ]
  · simp only [x0]
    exact WGShift.initial p hp5 B r hfree
  · intro i _
    dsimp only
    rw [nextZ,x0,x0]
    unfold WGShift.step
    split <;> simp

set_option maxHeartbeats 1800000 in
lemma delete {n N b c : ℕ} (X : ℕ → Fin (n+1) → F)
    (hclose : X N = X 0) (hinj : Set.InjOn X (Set.Iio N))
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hbc : b+1 < c) (hN : c+2 < N)
    (h1 : ∀ j : Fin (n+1), X 0 j = X b j + 1 * X b 0 ^ j.val)
    (h2 : ∀ j : Fin (n+1), X c j = X 0 j + (-1) * X 0 0 ^ j.val)
    (h3 : ∀ j : Fin (n+1), X (b+1) j = X (c+1) j + 1 * X (c+1) 0 ^ j.val)
    (hprev : X c 0 - X (c-1) 0 = 1)
    (jump : ∀ i, X (i+1) 0 - X i 0 = 1 ∨ X (i+1) 0 - X i 0 = 2)
    (k : ℕ) (hk : k=N ∨ k=N-1) : Narrow n k F := by
  let y (i : ℕ) : Fin (n+1) → F :=
    Fin.cons (α := fun _ => F) (X i 0) (fun j => X i 0 * X i j.castSucc - X i j.succ)
  have y0 (i : ℕ) : y i 0 = X i 0 := by simp [y]
  have ys (i : ℕ) (j : Fin n) : y i j.succ = X i 0 * X i j.castSucc - X i j.succ := by
    simp [y]
  have hy : Set.InjOn y (Set.Iio N) := by
    intro i hi k hk he
    have h0 : X i 0 = X k 0 := (y0 i).symm.trans ((congrFun he 0).trans (y0 k))
    apply hinj hi hk
    funext j
    induction j using Fin.induction with
    | zero => exact h0
    | succ j ih =>
      have h := congrFun he j.succ
      rw [ys,ys,h0] at h
      linear_combination X k 0 * ih - h
  have link (i k : ℕ) (a : F) (h : ∀ j : Fin (n+1), X k j = X i j + a * X i 0 ^ j.val) :
      (wengerGraph n F).Adj (Sum.inl (y i)) (Sum.inr (X k)) := by
    intro j
    rw [ys,y0,h j.succ,h j.castSucc,Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring
  have reach (i j : ℕ) (e : j=i ∨ j=i+1 ∨ (i=b ∧ j=0) ∨ (i=0 ∧ j=c) ∨ (i=c+1 ∧ j=b+1)) :
      (wengerGraph n F).Adj (Sum.inl (y i)) (Sum.inr (X j)) := by
    rcases e with e|e|⟨e,h⟩|⟨e,h⟩|⟨e,h⟩
    · rw [e]; exact link i i 0 (by simp)
    · rw [e]; exact link i (i+1) _ (hs _)
    · rw [e,h]; exact link b 0 1 h1
    · rw [e,h]; exact link 0 c (-1) h2
    · rw [e,h]; exact link (c+1) (b+1) 1 h3
  rcases hk with rfl|rfl
  · refine ⟨X,y,hclose,by simp [y,hclose],hinj,hy,?_,?_⟩
    · intro i _ j
      exact ⟨reach i i (by omega) j,reach i (i+1) (by omega) j⟩
    · intro i _
      simp only [y0]
      exact (jump i).imp_right (fun h => Or.inr (Or.inl h))
  let L (i : ℕ) := if i=0 then 0 else if i≤b then b+1-i else if i≤c then b+c+1-i else i+1
  let P (i : ℕ) := if i≤b then b-i else if i<c then b+c-i else i+1
  let Q (i : ℕ) := if i<N-1 then P i else b
  have ltL (i : ℕ) (hi : i<N-1) : L i < N := by unfold L; split_ifs <;> omega
  have ltQ (i : ℕ) (hi : i<N-1) : Q i < N := by unfold Q P; split_ifs <;> omega
  refine ⟨fun i => X (L i),fun i => y (Q i),?_,?_,?_,?_,?_,?_⟩
  · show X (L (N-1)) = X (L 0)
    rw [show L (N-1) = N by unfold L; split_ifs <;> omega,
        show L 0 = 0 from if_pos rfl,hclose]
  · show y (Q (N-1)) = y (Q 0)
    congr 1
    unfold Q P
    split_ifs <;> omega
  · intro i hi j hj eq
    change i < N-1 at hi
    change j < N-1 at hj
    have e := hinj (Set.mem_Iio.mpr (ltL i hi)) (Set.mem_Iio.mpr (ltL j hj)) eq
    unfold L at e
    split_ifs at e <;> omega
  · intro i hi j hj eq
    change i < N-1 at hi
    change j < N-1 at hj
    have e := hy (Set.mem_Iio.mpr (ltQ i hi)) (Set.mem_Iio.mpr (ltQ j hj)) eq
    unfold Q P at e
    split_ifs at e <;> omega
  · intro i hi j
    exact ⟨reach (Q i) (L i) (by unfold L Q P; split_ifs <;> omega) j,
      reach (Q i) (L (i+1)) (by
        rcases lt_trichotomy i b with h|h|h
        · left; unfold L Q P; split_ifs <;> first | contradiction | omega
        · right; right; right; left; unfold L Q P; split_ifs <;> first | contradiction | omega
        · rcases lt_trichotomy i c with h2|h2|h2
          · left; unfold L Q P; split_ifs <;> first | contradiction | omega
          · right; left; unfold L Q P; split_ifs <;> first | contradiction | omega
          · right; left; unfold L Q P; split_ifs <;> first | contradiction | omega) j⟩
  · intro i hi
    simp only [y0]
    have e : Q (i+1) = Q i+1 ∨ Q i = Q (i+1)+1 ∨
        (Q i=0 ∧ Q (i+1)=c-1) ∨ (Q i=b+1 ∧ Q (i+1)=c+1) ∨
        (Q i=N-1 ∧ Q (i+1)=b) := by
      unfold Q P
      split_ifs <;> omega
    rcases e with e|e|⟨e,e'⟩|⟨e,e'⟩|⟨e,e'⟩
    · rw [e]
      exact (jump (Q i)).imp_right (fun h => Or.inr (Or.inl h))
    · rw [e,← neg_sub (X (Q (i+1)+1) 0)]
      rcases jump (Q (i+1)) with h|h
      · exact Or.inr (Or.inl (congrArg Neg.neg h))
      · exact Or.inr (Or.inr (Or.inr (congrArg Neg.neg h)))
    · rw [e,e']
      right; right; right
      have h := h2 0
      rw [Fin.val_zero,pow_zero] at h
      linear_combination h - hprev
    · rw [e,e']
      right; left
      have h := h3 0
      rw [Fin.val_zero,pow_zero] at h
      linear_combination -h
    · rw [e,e']
      have last : N-1+1=N := by omega
      have h := h1 0
      rw [Fin.val_zero,pow_zero] at h
      rcases jump (N-1) with e0|e0
      · exfalso
        have hi : X (N-1) = X b := by
          funext j
          have eq := hs (N-1) j
          rw [e0,last,hclose] at eq
          rw [last,hclose] at e0
          rw [show X (N-1) 0 = X b 0 by linear_combination h - e0] at eq
          exact add_right_cancel (eq.symm.trans (h1 j))
        have := hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hi
        omega
      · left
        rw [last,hclose] at e0
        linear_combination e0 - h

lemma construct (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d m : ℕ) (hd : d+2=p) (hm : m=p^(d+1))
    (Y : ℕ → Fin (d+1) → F) (hc : Y m=Y 0) (hi : Set.InjOn Y (Set.Iio m))
    (hs : ∀ i < m, ∀ j : Fin (d+1), Y (i+1) j=Y i j+(Y (i+1) 0 - Y i 0)*Y i 0 ^ j.val)
    (hv : ∑ i ∈ Finset.range m, (Y (i+1) 0 - Y i 0)*Y i 0 ^ (d+1) = -2)
    (h0 : Y 0 0=1) (hstep : ∀ i < 2*p-1, Y (i+1) 0 - Y i 0 = if i=p-1 then 2 else 1)
    (jump : ∀ i < m, Y (i+1) 0-Y i 0=1 ∨ Y (i+1) 0-Y i 0=2)
    (k : ℕ) (hk : k=p^p ∨ k=p^p-1) : Narrow (d+1) k F := by
  have hm2 : 2*p < m := by
    rw [hm]
    exact lt_of_lt_of_le (show 2*p < p^2 by nlinarith)
      (Nat.pow_le_pow_right hp.pos (by omega))
  obtain ⟨X,hcX,hiX,hsX,h0X,hvX⟩ := WGTop.lift hf hd hp5 (by omega) Y hc hi hs hv
  have hx (r : ℕ) (hr : r ≤ m) : X r 0 = Y r 0 := by simpa using h0X 0 r hr
  have he (t r : ℕ) (hr : r ≤ m) : X (t*m+r) 0 = X r 0 := by rw [h0X t r hr,hx r hr]
  have hu (i : ℕ) (hi : i < 2*p-1) : X (i+1) 0 - X i 0 = if i=p-1 then 2 else 1 := by
    rw [hx _ (by omega),hx _ (by omega),hstep i hi]
  obtain ⟨h1,h2,h3⟩ := WGTop.chord_values hp hp5 hm2 X hsX
    ((hx 0 (by omega)).trans h0) hu hvX he
  have heq : p^p = p*m := by
    calc
      p^p = p^((d+1)+1) := congrArg (fun k : ℕ => p^k) hd.symm
      _ = p*m := by rw [pow_succ,hm,Nat.mul_comm]
  rw [heq] at hk
  refine delete X hcX hiX hsX ?_ ?_ h1 h2 h3 ?_ ?_ k hk
  · have := Nat.mul_le_mul_right m (show (p-1)/2 ≤ p-1 by omega)
    omega
  · have e : (p-1)*m+m = p*m := by
      rw [← Nat.succ_mul,show (p-1).succ = p by omega]
    omega
  · rw [show (p-1)*m+(2*p-2)-1=(p-1)*m+(2*p-3) by omega,
        he _ _ (by omega),he _ _ (by omega),show 2*p-2=2*p-3+1 by omega,
        hu _ (by omega), if_neg (by omega)]
  · intro i
    let t := i / m
    let r := i % m
    have hr : r < m := Nat.mod_lt i (by omega)
    have e : i = t*m+r := (Nat.div_add_mod' i m).symm
    have e' : i+1 = t*m+(r+1) := by omega
    rw [e',e,h0X _ _ hr,h0X _ _ hr.le]
    exact jump r hr

end WGNarrow

theorem wenger_prime_narrow_cycles (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d : ℕ) (hd : d+2=p) (k : ℕ) (hk : k = p^p ∨ k = p^p-1) :
    ∃ (x y : ℕ → Fin (d+2) → F), x k = x 0 ∧ y k = y 0 ∧
      Set.InjOn x (Set.Iio k) ∧ Set.InjOn y (Set.Iio k) ∧
      (∀ i < k, ∀ j : Fin (d+1),
        y i j.succ + x i j.succ = y i 0 * x i j.castSucc ∧
        y i j.succ + x (i+1) j.succ = y i 0 * x (i+1) j.castSucc) ∧
      (∀ i < k, let a := y (i+1) 0 - y i 0
                a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) := by
  classical
  let c : F → Fin d → F := moment
  obtain ⟨B,u,v,π,hc,hbase,hl,hconn,hu,hv⟩ :=
    moment_curve_two_crossings (F:=F) d (by omega) (by rw [ringChar.eq F p]; omega)
  change ∀ b ∈ B, ∀ s t, π (b-c s) = π (b-c t) at hl
  change ∀ s, π (u-c s) = s at hu
  change ∀ s, π (v-c s) = s+1 at hv
  have nu : u ∉ B := by
    intro h
    have e := hl u h 0 1
    rw [hu,hu] at e
    exact zero_ne_one e
  have nv : v ∉ B := by
    intro h
    have e := hl v h 0 1
    rw [hv,hv] at e
    exact zero_ne_one (add_right_cancel e)
  have ne : u ≠ v := by
    intro e
    have hz := hu 0
    rw [e,hv,zero_add] at hz
    exact one_ne_zero hz
  let D := insert u (insert v B)
  have hc' : B.card*(Fintype.card F-1)+Fintype.card F = Fintype.card (Fin d → F) :=
    by simpa using hc
  obtain ⟨σ,hσ,hπ,horb⟩ :=
    finite_translate_forest_orbits p hf c B π (fun i => ⟨u-c i,hu i⟩) hc' hl hconn
  let X := fun i => (u-c i,i)
  let Y := fun i => (v-c i,i)
  have dis (i j : F) : X i ≠ Y j := by
    intro e
    have h : i=j := congrArg Prod.snd e
    subst j
    exact ne (sub_left_inj.mp (show u-c i = v-c i from congrArg Prod.fst e))
  have step (b : Fin d → F) (hb : b ∉ B) (hb' : b ∈ D) (s : F) :
      nextRow c D (b-c s,s) = σ (b-c (s+1),s+1) := by
    rw [hσ]
    simp [nextRow,hb,hb',show s+1+1=s+2 by ring]
  have rest (x : (Fin d → F) × F) (hx : ∀ i, x ≠ X i) (hy : ∀ i, x ≠ Y i) :
      nextRow c D x = σ x := by
    rcases x with ⟨r,t⟩
    have a : r+c t ≠ u := fun e => hx t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    have b : r+c t ≠ v := fun e => hy t (Prod.ext (eq_sub_iff_add_eq.mpr e) rfl)
    rw [hσ]
    simp [nextRow,D,a,b]
  have hτ := parallel_double_switch_orbit p hp (hp.odd_of_ne_two (by omega)) hf σ
    (fun x => π x.1) hπ horb X Y hu hv dis (nextRow c D)
    (step u nu (by simp [D])) (step v nv (by simp [D])) rest
  have hD : D.card*(p-1)+1=p^d+(p-1) := by
    rw [hf] at hc
    have e : u ∉ insert v B := by simp [ne,nu]
    unfold D
    rw [Finset.card_insert_of_notMem e, Finset.card_insert_of_notMem nv, Nat.succ_mul,Nat.succ_mul]
    omega
  have base : ∀ b : Fin d → F, b ⟨0, by omega⟩=0 → b ∈ D :=
    fun b h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hbase b h))
  obtain ⟨r,hr,hfree⟩ := moment_curve_fresh_pair F p hp hf hp5 d hd D hD base
  obtain ⟨Z,hz,hzi,hzs,hv',hz0,hstep,hjump⟩ :=
    WGNarrow.projection F p hp hf hp5 d hd D hD base hτ r hr hfree
  exact WGNarrow.construct F p hp hf hp5 d _ hd rfl Z hz hzi hzs hv' hz0 hstep hjump k hk
