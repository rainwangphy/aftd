import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.SimpleGraphThreeStripDeletion
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wenger_one_short_from_shift

Topic: graphs   Node: b21388e72f91

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Lifting and deleting an individual pair.

Over a field of prime order p at least five take d+2=p and m=p^(d+1). An injective closed sequence of m projected labels in matched directions with total shift −2, starting at level one with the specified unit and double increments on its first two rows, gives a simple cycle of length 2(p^p−1) in dimension d+1.
-/

namespace WGTop
open Finset
variable {F : Type*} [Field F] {p d m : ℕ}

lemma sum_fields [Fintype F] [CharP F p] (hf : Fintype.card F = p)
    (j : ℕ) : (∑ i ∈ range p, (i : F)^j) = ∑ x : F, x^j := by
  classical
  have inj : Set.InjOn (fun i : ℕ => (i : F)) ↑(range p) := by
    intro i hi k hk he
    exact CharP.natCast_injOn_Iio F p (mem_range.mp hi) (mem_range.mp hk) he
  have h : (range p).image (fun i : ℕ => (i : F)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,card_range,card_univ,hf]
  rw [← h,sum_image inj]

lemma top_sum [Fintype F] [CharP F p] (hf : Fintype.card F = p) (hd : d+2 = p) :
    (∑ i ∈ range p, (i : F)^(d+1)) = -1 := by
  classical
  rw [sum_fields hf, ← sum_sdiff (({(0 : F)} : Finset F).subset_univ), sum_singleton,
    zero_pow (by omega : d+1 ≠ 0),add_zero]
  have hpow (x : F) (hx : x ∈ univ \ {(0 : F)}) : x^(d+1) = (1 : F) := by
    have e : d+1 = Fintype.card F - 1 := by omega
    rw [e]
    exact FiniteField.pow_card_sub_one_eq_one x (by simpa using hx)
  rw [sum_congr rfl hpow, sum_const, nsmul_one, card_sdiff_of_subset
    (({(0 : F)} : Finset F).subset_univ),card_singleton,card_univ,hf,Nat.cast_sub (by omega),
    CharP.cast_eq_zero F p, Nat.cast_one,zero_sub]

set_option maxHeartbeats 1200000 in
lemma lift [Fintype F] [CharP F p] (hf : Fintype.card F = p) (hd : d+2=p)
    (hp5 : 5 ≤ p) (hm : 0 < m) (Y : ℕ → Fin (d+1) → F)
    (hc : Y m = Y 0) (hi : Set.InjOn Y (Set.Iio m))
    (hs : ∀ i < m, ∀ j : Fin (d+1),
      Y (i+1) j = Y i j + (Y (i+1) 0 - Y i 0) * Y i 0 ^ j.val)
    (hv : ∑ i ∈ range m, (Y (i+1) 0 - Y i 0) * Y i 0 ^ (d+1) = -2) :
    ∃ X : ℕ → Fin (d+2) → F,
      X (p*m) = X 0 ∧ Set.InjOn X (Set.Iio (p*m)) ∧
      (∀ i, ∀ j : Fin (d+2), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val) ∧
      (∀ t r, r ≤ m → X (t*m+r) 0 = Y r 0) ∧
      ∀ t r, r ≤ m → ∀ j : Fin (d+2),
        X (t*m+r) j = X r j + (t : F)*2*(∑ i ∈ range p, (i : F)^j.val) := by
  let V (r : ℕ) := ∑ i ∈ range r, (Y (i+1) 0 - Y i 0) * Y i 0 ^ (d+1)
  let Z (t r : ℕ) : Fin (d+2) → F :=
    Fin.snoc (α := fun _ => F) (Y r) (V r + (t : F) * (-2))
  let X (i : ℕ) := Z (i/m) (i%m)
  have v0 : V 0 = 0 := by simp [V]
  have vm : V m = -2 := hv
  have eqZ (t r : ℕ) (hr : r < m) : X (t*m+r) = Z t r := by
    have he : (t*m+r)/m = t := Nat.div_eq_of_lt_le (by omega) (by rw [Nat.add_mul]; omega)
    have hmod := Nat.div_add_mod' (t*m+r) m
    rw [he] at hmod
    simp only [X, he, show (t*m+r)%m = r by omega]
  have valZ (t r : ℕ) (hr : r ≤ m) : X (t*m+r) = Z t r := by
    rcases lt_or_eq_of_le hr with h | h
    · exact eqZ t r h
    subst r
    rw [show t*m+m = (t+1)*m+0 by rw [Nat.add_mul]; omega, eqZ _ _ hm]
    dsimp [Z]
    rw [hc,vm,v0,Nat.cast_add,Nat.cast_one]
    congr 1
    ring
  have base (r : ℕ) (hr : r ≤ m) : X r = Z 0 r := by simpa using valZ 0 r hr
  have hnz : (-2 : F) ≠ 0 := by
    apply neg_ne_zero.mpr
    rw [← Nat.cast_two, Ne, CharP.cast_eq_zero_iff F p]
    intro e
    have := Nat.le_of_dvd (by decide : 0 < 2) e
    omega
  refine ⟨X,?_,?_,?_,?_,?_⟩
  · have e := eqZ p 0 hm
    rw [Nat.add_zero (p*m)] at e
    rw [e,base 0 (by omega)]
    simp [Z, CharP.cast_eq_zero F p]
  · intro i h1 k h2 he
    change i < p*m at h1
    change k < p*m at h2
    have hr : i%m = k%m := by
      apply hi (Set.mem_Iio.mpr (Nat.mod_lt i hm)) (Set.mem_Iio.mpr (Nat.mod_lt k hm))
      funext j
      simpa only [X,Z,Fin.snoc_castSucc] using congrFun he j.castSucc
    have hlast := congrFun he (Fin.last (d+1))
    simp only [X,Z,Fin.snoc_last,hr] at hlast
    have hdv : i/m = k/m := by
      apply CharP.natCast_injOn_Iio F p (Set.mem_Iio.mpr ((Nat.div_lt_iff_lt_mul hm).mpr h1))
        (Set.mem_Iio.mpr ((Nat.div_lt_iff_lt_mul hm).mpr h2))
      exact mul_right_cancel₀ hnz (add_left_cancel hlast)
    have e := Nat.div_add_mod' i m
    rw [hdv, hr, Nat.div_add_mod'] at e
    exact e.symm
  · intro i j
    let t := i / m
    let r := i % m
    have hr : r < m := Nat.mod_lt i hm
    have e : i = t*m+r := (Nat.div_add_mod' i m).symm
    have e' : i+1 = t*m+(r+1) := by omega
    rw [e',valZ _ _ hr,e,valZ _ _ hr.le]
    cases j using Fin.lastCases with
    | cast j =>
      simpa only [Z, Fin.snoc_castSucc, Fin.snoc_apply_zero,Fin.val_castSucc] using hs r hr j
    | last =>
      simp only [Z,Fin.snoc_last,Fin.snoc_apply_zero,Fin.val_last]
      dsimp only [V]
      rw [sum_range_succ]
      ring
  · intro t r hr
    rw [valZ t r hr]
    simp [Z]
  · intro t r hr j
    rw [valZ t r hr, base r hr]
    cases j using Fin.lastCases with
    | cast j =>
      have z : (∑ i ∈ range p, (i : F)^j.val) = 0 := by
        rw [sum_fields hf]
        exact FiniteField.sum_pow_lt_card_sub_one F j.val (by omega)
      simp [Z,z]
    | last =>
      simp only [Z,Fin.snoc_last,Fin.val_last,top_sum hf hd,Nat.cast_zero]
      ring

lemma unit_run {n : ℕ} (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (a s k : ℕ) (h0 : X a 0 = (s : F))
    (hu : ∀ i < k, X (a+i+1) 0 - X (a+i) 0 = 1) :
    X (a+k) 0 = ((s+k : ℕ) : F) ∧
    ∀ j : Fin (n+1), X (a+k) j + (∑ i ∈ range s, (i : F)^j.val) =
      X a j + (∑ i ∈ range (s+k), (i : F)^j.val) := by
  induction k with
  | zero => exact ⟨h0,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨hk,he⟩ := ih (fun i hi => hu i (by omega))
    have h1 := hu k (by omega)
    rw [Nat.add_succ, Nat.add_succ s]
    refine ⟨?_,fun j => ?_⟩
    · rw [Nat.cast_succ]
      linear_combination h1 + hk
    · rw [hs (a+k) j, h1, hk, one_mul, sum_range_succ _ (s+k)]
      linear_combination he j

set_option maxHeartbeats 1000000 in
lemma prefix_values [CharP F p] {n : ℕ} (hp5 : 5 ≤ p) (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hx : X 0 0 = 1)
    (hu : ∀ i < 2*p-1, X (i+1) 0 - X i 0 = if i=p-1 then 2 else 1) :
    (∀ j : Fin (n+1), X (p-1) j =
      X 0 j + (∑ i ∈ range p, (i : F)^j.val) - (0 : F)^j.val) ∧
    (∀ j : Fin (n+1), X (2*p-2) j =
      X 0 j + 2*(∑ i ∈ range p, (i : F)^j.val) - (1 : F)^j.val) := by
  obtain ⟨h1,e1⟩ := unit_run X hs 0 1 (p-1) (by simpa using hx) (by
    intro i hi
    rw [zero_add,hu i (by omega),if_neg (by omega)])
  rw [zero_add,show 1+(p-1) = p by omega,CharP.cast_eq_zero F p] at h1
  have ea (j : Fin (n+1)) : X (p-1) j =
      X 0 j + (∑ i ∈ range p, (i : F)^j.val) - (0 : F)^j.val := by
    have h := e1 j
    rw [zero_add,show 1+(p-1) = p by omega,sum_range_one,Nat.cast_zero] at h
    exact eq_sub_of_add_eq h
  have h2 := hu (p-1) (by omega)
  rw [if_pos rfl,show p-1+1=p by omega,h1,sub_zero] at h2
  have eb (j : Fin (n+1)) : X p j = X (p-1) j + 2 * (0 : F)^j.val := by
    have e := hs (p-1) j
    rw [show p-1+1=p by omega,h1,h2,sub_zero] at e
    exact e
  obtain ⟨_,e2⟩ := unit_run X hs p 2 (p-2) (by simpa using h2) (by
    intro i hi
    rw [hu (p+i) (by omega),if_neg (by omega)])
  refine ⟨ea,fun j => ?_⟩
  have e := e2 j
  rw [show p+(p-2)=2*p-2 by omega,show 2+(p-2)=p by omega,eb,ea,
    sum_range_succ _ 1,sum_range_one,Nat.cast_zero,Nat.cast_one] at e
  linear_combination e

set_option maxHeartbeats 1200000 in
lemma chord_values [CharP F p] (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2*p < m)
    {n : ℕ} (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hx : X 0 0 = 1)
    (hu : ∀ i < 2*p-1, X (i+1) 0 - X i 0 = if i=p-1 then 2 else 1)
    (hshift : ∀ t r, r ≤ m → ∀ j : Fin (n+1),
      X (t*m+r) j = X r j + (t : F)*2*(∑ i ∈ range p, (i : F)^j.val))
    (hlevel : ∀ t r, r ≤ m → X (t*m+r) 0 = X r 0) :
    let b := (p-1)/2*m + (p-1)
    let c := (p-1)*m + (2*p-2)
    (∀ j : Fin (n+1), X 0 j = X b j + 1 * X b 0 ^ j.val) ∧
    (∀ j : Fin (n+1), X c j = X 0 j + (-1) * X 0 0 ^ j.val) ∧
    (∀ j : Fin (n+1), X (b+1) j = X (c+1) j + 1 * X (c+1) 0 ^ j.val) := by
  intro b c
  have odd := hp.odd_of_ne_two (by omega)
  obtain ⟨q,hq⟩ := odd
  have eh : (p-1)/2 * 2 = p-1 := by omega
  have ehF : (((p-1)/2 : ℕ) : F) * 2 = -1 := by
    rw [← Nat.cast_two (R:=F),← Nat.cast_mul,eh,Nat.cast_sub (by omega),
      CharP.cast_eq_zero F p,Nat.cast_one,zero_sub]
  have ep : ((p-1 : ℕ) : F) = -1 := by
    rw [Nat.cast_sub (by omega),CharP.cast_eq_zero F p,Nat.cast_one,zero_sub]
  obtain ⟨ea,ed⟩ := prefix_values hp5 X hs hx hu
  have hb (j : Fin (n+1)) : X b j = X 0 j - (0 : F)^j.val := by
    dsimp only [b]
    rw [hshift _ _ (by omega),ehF,ea]
    ring
  have hc (j : Fin (n+1)) : X c j = X 0 j - (1 : F)^j.val := by
    dsimp only [c]
    rw [hshift _ _ (by omega),ep,ed]
    ring
  have hb0 : X b 0 = 0 := by simp [hb,hx]
  have hc0 : X c 0 = 0 := by simp [hc,hx]
  have next (t r : ℕ) (hr : r < 2*p-1) :
      X (t*m+r+1) 0 - X (t*m+r) 0 = if r = p-1 then 2 else 1 := by
    rw [Nat.add_assoc, hlevel _ (r+1) (by omega), hlevel _ r (by omega),hu r hr]
  have hb1 : X (b+1) 0 - X b 0 = 2 := by
    dsimp only [b]
    rw [next _ _ (by omega),if_pos rfl]
  have hc1 : X (c+1) 0 - X c 0 = 1 := by
    dsimp only [c]
    rw [next _ _ (by omega),if_neg (by omega)]
  have hc' : X (c+1) 0 = 1 := by simpa [hc0] using hc1
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [hb0,hb]
    ring
  · rw [hx,hc]
    ring
  · rw [hs b j,hs c j,hb1,hc1,hc',hb0,hc0,hb,hc]
    ring

set_option maxHeartbeats 1100000 in
lemma delete {n N b c : ℕ} (X : ℕ → Fin (n+1) → F)
    (hclose : X N = X 0) (hinj : Set.InjOn X (Set.Iio N))
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hbc : b < c) (hN : c+2 < N)
    (h1 : ∀ j : Fin (n+1), X 0 j = X b j + 1 * X b 0 ^ j.val)
    (h2 : ∀ j : Fin (n+1), X c j = X 0 j + (-1) * X 0 0 ^ j.val)
    (h3 : ∀ j : Fin (n+1), X (b+1) j = X (c+1) j + 1 * X (c+1) 0 ^ j.val) :
    ∃ (v : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk v v),
      w.IsCycle ∧ w.length = 2*(N-1) := by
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
  let f : ℕ → (Fin (n+1) → F) ⊕ (Fin (n+1) → F) :=
    fun i => if i%2 = 0 then Sum.inr (X (i/2)) else Sum.inl (y (i/2))
  have fe (i : ℕ) : f (2*i) = Sum.inr (X i) := by
    simp only [f,if_pos (show (2*i)%2 = 0 by omega),show (2*i)/2=i by omega]
  have fo (i : ℕ) : f (2*i+1) = Sum.inl (y i) := by
    simp only [f,if_neg (show (2*i+1)%2 ≠ 0 by omega),show (2*i+1)/2=i by omega]
  have fc : f (2*N) = f 0 := by
    rw [fe,hclose]
    exact (fe 0).symm
  have fi : Set.InjOn f (Set.Iio (2*N)) := by
    intro i hi j hj hij
    change i < 2*N at hi
    change j < 2*N at hj
    simp only [f] at hij
    split at hij <;> split at hij <;> simp only [Sum.inr.injEq, Sum.inl.injEq,
      reduceCtorEq] at hij
    · have e := hinj (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega
    · have e := hy (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hij
      omega
  have fa (i : ℕ) (_ : i < 2*N) : (wengerGraph n F).Adj (f i) (f (i+1)) := by
    by_cases ei : i%2 = 0
    · simp only [f,if_pos ei,if_neg (show (i+1)%2 ≠ 0 by omega),show (i+1)/2=i/2 by omega]
      exact (link (i/2) (i/2) 0 (by simp)).symm
    · simp only [f,if_neg ei,if_pos (show (i+1)%2 = 0 by omega),show (i+1)/2=i/2+1 by omega]
      exact link (i/2) (i/2+1) _ (hs _)
  rw [show 2*(N-1)=2*N-2*1 by omega]
  refine simple_graph_three_strip_deletion (wengerGraph n F) (2*N) 1 f fc fi fa
    (by omega) (fun _ => 0) (fun _ => 2*b+1) (fun _ => 2*c)
    (by intros; exact ⟨by omega,by omega⟩) (by intros; omega) (by intros; omega) ?_
  intro i _
  refine ⟨?_,?_,?_⟩
  · rw [fo b]
    exact (link b 0 1 h1).symm
  · rw [fe c]
    exact link 0 c (-1) h2
  · rw [show 2*b+1+1=2*(b+1) by omega,show 2*c+3=2*(c+1)+1 by omega,fe,fo]
    exact (link (c+1) (b+1) 1 h3).symm

end WGTop

theorem wenger_one_short_from_shift (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d m : ℕ) (hd : d+2=p) (hm : m=p^(d+1))
    (Y : ℕ → Fin (d+1) → F) (hc : Y m=Y 0) (hi : Set.InjOn Y (Set.Iio m))
    (hs : ∀ i < m, ∀ j : Fin (d+1), Y (i+1) j=Y i j+(Y (i+1) 0 - Y i 0)*Y i 0 ^ j.val)
    (hv : ∑ i ∈ Finset.range m, (Y (i+1) 0 - Y i 0)*Y i 0 ^ (d+1) = -2)
    (h0 : Y 0 0=1) (hstep : ∀ i < 2*p-1, Y (i+1) 0 - Y i 0 = if i=p-1 then 2 else 1) :
    ∃ (v : (Fin (d+2) → F) ⊕ (Fin (d+2) → F)) (w : (wengerGraph (d+1) F).Walk v v),
      w.IsCycle ∧ w.length = 2*(p^p-1) := by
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
  rw [heq]
  refine WGTop.delete X hcX hiX hsX ?_ ?_ h1 h2 h3
  · have := Nat.mul_le_mul_right m (show (p-1)/2 ≤ p-1 by omega)
    omega
  · have e : (p-1)*m+m = p*m := by
      rw [← Nat.succ_mul,show (p-1).succ = p by omega]
    omega
