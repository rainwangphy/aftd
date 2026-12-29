import AFTD.Prelude
import AFTD.Kb.Tcs.WengerShiftProjection
import AFTD.Kb.Tcs.WengerRowEmbedding
import AFTD.Kb.Tcs.OrderedDisjointOrbitBlocks

/-!
# wenger_pruned_projection

Topic: graphs   Node: af5c028af639

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Used in the pruned forest construction for prime boundary dimensions.

Over a prime field of order p at least five, d+2=p, the row successor of centers D is transitive on R times the field. Assume more than two active rows, all translates inside R, and |D|(p−1)+1=|R|+(p−1). In a nonempty subset A of D every center has a consecutive pair of rows belonging only to it. Then there is a closed injective-before-return sequence of |R|p line labels in d+1 coordinates with matched moment increments and total shift −2 at degree d+1. It has |A| ordered blocks fitting in one lap with starts separated by at least two and the first 2p−1 increments of each equal to one except for a double step at offset p−1.
-/

namespace WGShort
open WGEmbed WGShift

theorem fresh_run {F : Type*} [Field F] [DecidableEq F] {d : ℕ}
    (p : ℕ) [CharP F p] (hp5 : 5 ≤ p)
    (B : Finset (Fin d → F)) (w : Fin d → F) (a : F)
    (hfree : ∀ t : F, (w - moment a + moment t ∈ B ↔ t = a) ∧
      (w - moment (a+1) + moment t ∈ B ↔ t = a+1)) :
    let x := fun i : ℕ => (WGShift.step B)^[i] (w - moment a, a+1)
    (∀ i < 2*p-1, (x (i+1)).2 - (x i).2 = if i=p-1 then 2 else 1) ∧
      (∀ i < 2*p, (x i).1 = w - moment a ∨ (x i).1 = w - moment (a+1)) := by
  intro x
  have nx (i : ℕ) : x (i+1) = step B (x i) :=
    Function.iterate_succ_apply' (step B) i (w - moment a, a+1)
  have nz (i : ℕ) (hi : i < p-1) : (i : F) + 1 ≠ 0 := by
    intro e
    have hd : p ∣ i+1 := (CharP.cast_eq_zero_iff F p (i+1)).mp (by simpa using e)
    have := Nat.le_of_dvd (Nat.succ_pos i) hd
    omega
  have pass (i : ℕ) (hi : i < p-1) :
      step B (w - moment a, a+1+(i:F)) = (w - moment a, a+1+(i:F)+1) := by
    have hn : a+1+(i:F) ≠ a := by
      intro e
      apply nz i hi
      linear_combination e
    unfold step
    exact if_neg (mt (hfree _).1.mp hn)
  have seg (i : ℕ) (hi : i < p) : x i = (w - moment a, a+1+(i:F)) := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      rw [nx, ih (by omega), pass i (by omega), Nat.cast_succ, add_assoc (a+1)]
  have last : x (p-1) = (w - moment a, a) := by
    rw [seg _ (by omega), Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one,
      CharP.cast_eq_zero F p]
    congr 1
    ring
  have jump : x p = (w - moment (a+1), a+2) := by
    have h := nx (p-1)
    rw [show p-1+1 = p by omega, last] at h
    rw [h, step, if_pos ((hfree a).1.mpr rfl)]
    simp only [sub_add_cancel]
  have pass' (j : ℕ) (hj : j < p-1) :
      step B (w - moment (a+1), a+2+(j:F)) =
        (w - moment (a+1), a+2+(j:F)+1) := by
    have hn : a+2+(j:F) ≠ a+1 := by
      intro e
      apply nz j hj
      linear_combination e
    unfold step
    exact if_neg (mt (hfree _).2.mp hn)
  have seg' (j : ℕ) (hj : j < p) : x (p+j) = (w - moment (a+1), a+2+(j:F)) := by
    induction j with
    | zero => simpa using jump
    | succ j ih =>
      rw [Nat.add_succ, nx, ih (by omega), pass' j (by omega), Nat.cast_succ, add_assoc (a+2)]
  constructor
  · intro i hi
    by_cases he : i = p-1
    · rw [if_pos he, he, show p-1+1 = p by omega, jump, last]
      simp
    rw [if_neg he, nx]
    by_cases h : i < p
    · rw [seg i h, pass i (by omega)]
      simp
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
      rw [seg' j (by omega), pass' j (by omega)]
      simp
  · intro i hi
    by_cases h : i < p
    · left
      rw [seg i h]
    · right
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ i by omega)
      rw [seg' j (by omega)]

end WGShort

namespace WGShort
open Finset WGShift WGEmbed
variable {F : Type*} [Field F] [DecidableEq F] [Fintype F] {d : ℕ}

theorem lap {V : Type*} (T : V → V) (U : Finset V)
    (closed : ∀ x ∈ U, T x ∈ U) (trans : ∀ x y, x ∈ U → y ∈ U → ∃ k, T^[k] x = y)
    (x : V) (hx : x ∈ U) (m : ℕ) (hm : U.card=m) :
    T^[m] x = x ∧ Set.InjOn (fun i : ℕ => T^[i] x) (Set.Iio m) ∧
      (∀ i : ℕ, T^[i] x ∈ U) ∧ ∀ y ∈ U, ∃ k < m, T^[k] x = y := by
  classical
  let f (u : ↥U) : ↥U := ⟨T u.val,closed u.val u.property⟩
  have it (i : ℕ) (u : ↥U) : (f^[i] u).val = T^[i] u.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' T]
      exact congrArg T ih
  have all (u v : ↥U) : ∃ k, f^[k] u=v := by
    obtain ⟨k,h⟩ := trans _ _ u.property v.property
    exact ⟨k,Subtype.ext ((it k u).trans h)⟩
  let a : ↥U := ⟨x,hx⟩
  obtain ⟨cl,hi,cov⟩ := WGShift.orbit f all a m (by rwa [Fintype.card_coe])
  refine ⟨(it m a).symm.trans (congrArg Subtype.val cl),?_,?_,?_⟩
  · intro i h j k e
    exact hi h k (Subtype.ext ((it i a).trans (e.trans (it j a).symm)))
  · intro i
    have h := (f^[i] a).property
    rw [it] at h
    exact h
  · intro y hy
    obtain ⟨k,t,e⟩ := cov ⟨y,hy⟩
    exact ⟨k,t,(it k a).symm.trans (congrArg Subtype.val e)⟩

theorem shift (p : ℕ) [CharP F p] (hf : Fintype.card F = p)
    (hp5 : 5 ≤ p) (hd : d + 2 = p) (D R : Finset (Fin d → F))
    (inside : ∀ w ∈ D, ∀ s, w - moment s ∈ R)
    (hD : D.card * (p - 1) + 1 = R.card + (p - 1)) :
    ∑ x ∈ R ×ˢ (univ : Finset F), ((step D x).2 - x.2) * x.2 ^ (d + 1) = -2 := by
  have hzero : (p : F) = 0 := CharP.cast_eq_zero F p
  have hc : (R.card : F) + (D.card : F) = 2 := by
    have e := congrArg (fun k : ℕ => (k : F)) hD
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (show 1 ≤ p by omega),
      Nat.cast_one, hzero] at e
    linear_combination -e
  have powers : (∑ t : F, t ^ (d + 1)) = -1 := by
    calc
      _ = ∑ t : F, (1 - if t = 0 then (1 : F) else 0) := by
        refine Finset.sum_congr rfl ?_
        intro t _
        by_cases ht : t = 0
        · simp [ht]
        · rw [if_neg ht, sub_zero, show d + 1 = Fintype.card F - 1 by omega]
          exact FiniteField.pow_card_sub_one_eq_one t ht
      _ = -1 := by simp [Finset.sum_sub_distrib, hf]
  have cnt (t : F) : (R.filter (fun y => y+moment t ∈ D)).card = D.card := by
    refine card_bij (fun y _ => y+moment t) (fun _ h => (mem_filter.mp h).2)
      (fun _ _ _ _ e => add_right_cancel e) ?_
    intro w hw
    exact ⟨w-moment t,mem_filter.mpr ⟨inside w hw t,by rwa [sub_add_cancel]⟩,
      sub_add_cancel _ _⟩
  rw [sum_product, sum_comm]
  calc
    _ = ∑ t : F, (2 : F) * t^(d+1) := by
      refine sum_congr rfl ?_
      intro t _
      have val (y : Fin d → F) : (step D (y,t)).2 - t =
          1 + if y+moment t ∈ D then (1:F) else 0 := by
        by_cases h : y+moment t ∈ D <;> simp only [step,h,if_true,if_false] <;> ring
      dsimp only
      simp_rw [val]
      rw [← sum_mul,sum_add_distrib,← sum_filter,sum_const,sum_const,cnt]
      simp only [nsmul_eq_mul,mul_one,hc]
    _ = -2 := by rw [← mul_sum,powers]; ring
end WGShort

open WGEmbed WGShift WGShort Finset in
theorem wenger_pruned_projection (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p : ℕ) [CharP F p] (hf : Fintype.card F=p) (hp5 : 5 ≤ p)
    (d : ℕ) (hd : d+2=p) (D R A : Finset (Fin d → F))
    (hD : D.card*(p-1)+1=R.card+(p-1)) (nr : 2 < R.card)
    (inside : ∀ w ∈ D, ∀ s, w-moment s ∈ R)
    (tran : ∀ x y : (Fin d → F) × F, x.1 ∈ R → y.1 ∈ R →
      ∃ k : ℕ, (WGShift.step D)^[k] x = y)
    (ha : A ⊆ D) (ne : A.Nonempty)
    (fresh : ∀ w ∈ A, ∃ j : F, ∀ t : F,
        (w-moment j+moment t ∈ D ↔ t=j) ∧ (w-moment (j+1)+moment t ∈ D ↔ t=j+1)) :
    let m := R.card*p
    ∃ (Y : ℕ → Fin (d+1) → F) (a : ℕ → ℕ),
      Y m = Y 0 ∧ Set.InjOn Y (Set.Iio m) ∧
      (∀ i < m, ∀ j : Fin (d+1),
        Y (i+1) j = Y i j + (Y (i+1) 0 - Y i 0) * Y i 0 ^ j.val) ∧
      (∑ i ∈ range m, (Y (i+1) 0 - Y i 0) * Y i 0 ^ (d+1) = -2) ∧
      (∀ i < A.card, a i+2*p ≤ m) ∧
      (∀ i < A.card, ∀ j < A.card, i < j → a i+2 ≤ a j) ∧
      (∀ i < A.card, ∀ j < 2*p-1, Y (a i+j+1) 0 - Y (a i+j) 0 = if j=p-1 then 2 else 1) := by
  intro m
  let U := R ×ˢ (univ : Finset F)
  have closed (x : (Fin d → F) × F) (h : x ∈ U) : step D x ∈ U := by
    refine mem_product.mpr ⟨?_, mem_univ _⟩
    unfold step
    split
    · exact inside _ (by assumption) _
    · exact (mem_product.mp h).1
  let j (w : ↥A) := (fresh _ w.property).choose
  have hj (w : ↥A) := (fresh _ w.property).choose_spec
  let s (w : ↥A) := (w.val-moment (j w),j w+1)
  have hs (w : ↥A) : s w ∈ U :=
    mem_product.mpr ⟨inside _ (ha w.property) _,mem_univ _⟩
  have run (w : ↥A) := fresh_run p hp5 D w.val (j w) (hj w)
  have sep (w u : ↥A) (hne : w ≠ u) (t : ℕ) (ht : t < 2*p) :
      (step D)^[t] (s w) ≠ s u := by
    intro e
    apply hne
    apply Subtype.ext
    have r := (run w).2 t ht
    change ((step D)^[t] (s w)).1 = w.val-moment (j w) ∨
        ((step D)^[t] (s w)).1 = w.val-moment (j w+1) at r
    rw [e] at r
    change u.val-moment (j u) = _ ∨ u.val-moment (j u) = _ at r
    have key (v : F) (hv : w.val-moment v+moment (j u) ∈ D ↔ j u=v)
        (eq : u.val-moment (j u)=w.val-moment v) : w.val=u.val := by
      have hh := hv.mp (by rw [← eq,sub_add_cancel]; exact ha u.property)
      rw [hh] at eq
      exact (sub_left_inj.mp eq).symm
    exact r.elim (key _ (hj w (j u)).1) (key _ (hj w (j u)).2)
  obtain ⟨w,hw⟩ := ne
  let i₀ : ↥A := ⟨w,hw⟩
  let : Nonempty ↥A := ⟨i₀⟩
  have um : U.card=m := by simp only [U,m,card_product,card_univ,hf]
  obtain ⟨cl,hi,mem,cover⟩ := lap (step D) U closed
    (fun x y hx hy => tran x y (mem_product.mp hx).1 (mem_product.mp hy).1) (s i₀) (hs i₀) m um
  have hm : 2*p < m := Nat.mul_lt_mul_of_pos_right nr (by omega)
  obtain ⟨a,fit,gap,hit⟩ := ordered_disjoint_orbit_blocks (step D) s (2*p) m
    (by omega) hm sep i₀ cl hi (fun i => cover _ (hs i))
  rw [Fintype.card_coe] at fit gap hit
  obtain ⟨P,hP⟩ := prime_row_antiderivative (F := F) p d (by omega)
  let Z (i : ℕ) := (step D)^[i] (s i₀)
  let X (x : (Fin d → F) × F) : Fin (d + 1) → F :=
    Fin.cons (α := fun _ => F) x.2 (fun j => x.1 j + P x.2 j)
  have nextZ (i : ℕ) : Z (i + 1) = WGShift.step D (Z i) :=
    Function.iterate_succ_apply' (WGShift.step D) i (s i₀)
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
  refine ⟨fun i => X (Z i), a, congrArg X cl, ?_, ?_, ?_, fit, gap, ?_⟩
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
    refine Eq.trans ?_ (WGShort.shift p hf hp5 hd D R inside hD)
    refine sum_bij (fun i _ => Z i) (fun i _ => mem i) ?_ ?_ ?_
    · intro i h j k eq
      exact hi (mem_range.mp h) (mem_range.mp k) eq
    · intro x hx
      obtain ⟨i,h,e⟩ := cover x hx
      exact ⟨i,mem_range.mpr h,e⟩
    · intro i _
      rw [nextZ]
  · intro i h k hk
    obtain ⟨z,he⟩ := hit i h
    simp only [x0,Z,add_assoc]
    rw [Nat.add_comm (a i) (k+1),Nat.add_comm (a i) k,Function.iterate_add_apply,
      Function.iterate_add_apply (step D) k (a i), he]
    exact (run z).1 k hk
