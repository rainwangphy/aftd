import AFTD.Prelude
import AFTD.Kb.Tcs.WengerOneShortFromShift
import AFTD.Kb.Tcs.SimpleGraphThreeStripDeletion
import AFTD.Kb.Tcs.WengerGraph

/-!
# wenger_prime_shift_block_deletions

Topic: graphs   Node: 665765bf89ec

Provenance: helper lemma. OP-4398, arXiv:2612.38329, Conjecture 1. Simultaneous shortening after lifting a partial projected tour.

Over a prime field of order p at least five, let d+2=p and m>2p. Suppose a closed sequence of m distinct projected labels with matched-direction steps has total additional coordinate shift −2. Suppose r ordered starts at least two indices apart allow blocks of 2p labels within the listing, each with 2p−1 consecutive level increments all one except the double increment at offset p−1. If pm−r≥2 then in dimension d+1 there is a simple cycle of length 2(pm−r).
-/

namespace WGBlocks
open Finset

variable {F : Type*} [Field F] {p m : ℕ}

lemma sum_translate [Fintype F] [CharP F p] (hf : Fintype.card F = p)
    (u : F) (j : ℕ) :
    (∑ i ∈ range p, (u+(i : F))^j) = ∑ i ∈ range p, (i : F)^j := by
  classical
  have inj : Set.InjOn (fun i : ℕ => (i : F)) ↑(range p) := by
    intro i hi k hk he
    exact CharP.natCast_injOn_Iio F p (mem_range.mp hi) (mem_range.mp hk) he
  have h : (range p).image (fun i : ℕ => (i : F)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_of_injOn inj,card_range,card_univ,hf]
  rw [WGTop.sum_fields hf]
  calc
    _ = ∑ x : F, (u+x)^j := by rw [← h,sum_image inj]
    _ = ∑ x : F, x^j := Equiv.sum_comp (Equiv.addLeft u) (fun x => x^j)

lemma unit_run {n : ℕ} (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (u : F) (a s k : ℕ) (h0 : X a 0 = u+(s : F))
    (hu : ∀ i < k, X (a+i+1) 0 - X (a+i) 0 = 1) :
    X (a+k) 0 = u+((s+k : ℕ) : F) ∧
    ∀ j : Fin (n+1), X (a+k) j + (∑ i ∈ range s, (u+(i : F))^j.val) =
      X a j + (∑ i ∈ range (s+k), (u+(i : F))^j.val) := by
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
lemma prefix_values [Fintype F] [CharP F p] (hf : Fintype.card F = p) (u : F) {n : ℕ} (hp5 : 5 ≤ p) (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hx : X 0 0 = u+1)
    (hu : ∀ i < 2*p-1, X (i+1) 0 - X i 0 = if i=p-1 then 2 else 1) :
    (∀ j : Fin (n+1), X (p-1) j =
      X 0 j + (∑ i ∈ range p, (i : F)^j.val) - u^j.val) ∧
    (∀ j : Fin (n+1), X (2*p-2) j =
      X 0 j + 2*(∑ i ∈ range p, (i : F)^j.val) - (u+1)^j.val) := by
  obtain ⟨h1,e1⟩ := unit_run X hs u 0 1 (p-1) (by simpa using hx) (by
    intro i hi
    rw [zero_add,hu i (by omega),if_neg (by omega)])
  rw [zero_add,show 1+(p-1) = p by omega,CharP.cast_eq_zero F p,add_zero] at h1
  have ea (j : Fin (n+1)) : X (p-1) j =
      X 0 j + (∑ i ∈ range p, (i : F)^j.val) - u^j.val := by
    have h := e1 j
    rw [zero_add,show 1+(p-1) = p by omega,sum_range_one,Nat.cast_zero,add_zero,sum_translate hf] at h
    exact eq_sub_of_add_eq h
  have h2 := hu (p-1) (by omega)
  rw [if_pos rfl,show p-1+1=p by omega,h1] at h2
  have hp0 : X p 0 = u+2 := by linear_combination h2
  have eb (j : Fin (n+1)) : X p j = X (p-1) j + 2 * u^j.val := by
    have e := hs (p-1) j
    rw [show p-1+1=p by omega,h1,h2] at e
    exact e
  obtain ⟨_,e2⟩ := unit_run X hs u p 2 (p-2) (by simpa using hp0) (by
    intro i hi
    rw [hu (p+i) (by omega),if_neg (by omega)])
  refine ⟨ea,fun j => ?_⟩
  have e := e2 j
  rw [show p+(p-2)=2*p-2 by omega,show 2+(p-2)=p by omega,eb,ea,
    sum_range_succ _ 1,sum_range_one,Nat.cast_zero,Nat.cast_one,add_zero,sum_translate hf] at e
  linear_combination e

set_option maxHeartbeats 1400000 in
lemma chord_values [Fintype F] [CharP F p] (hf : Fintype.card F = p) (u : F) (hp : p.Prime) (hp5 : 5 ≤ p) (hm : 2*p < m)
    {n : ℕ} (X : ℕ → Fin (n+1) → F)
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hx : X 0 0 = u+1)
    (hu : ∀ i < 2*p-1, X (i+1) 0 - X i 0 = if i=p-1 then 2 else 1)
    (hshift : ∀ t r, r ≤ 2*p → ∀ j : Fin (n+1),
      X (t*m+r) j = X r j + (t : F)*2*(∑ i ∈ range p, (i : F)^j.val))
    (hlevel : ∀ t r, r ≤ 2*p → X (t*m+r) 0 = X r 0) :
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
  obtain ⟨ea,ed⟩ := prefix_values hf u hp5 X hs hx hu
  have hb (j : Fin (n+1)) : X b j = X 0 j - u^j.val := by
    dsimp only [b]
    rw [hshift _ _ (by omega),ehF,ea]
    ring
  have hc (j : Fin (n+1)) : X c j = X 0 j - (u+1)^j.val := by
    dsimp only [c]
    rw [hshift _ _ (by omega),ep,ed]
    ring
  have hb0 : X b 0 = u := by simp [hb,hx]
  have hc0 : X c 0 = u := by simp [hc,hx]
  have next (t r : ℕ) (hr : r < 2*p-1) :
      X (t*m+r+1) 0 - X (t*m+r) 0 = if r = p-1 then 2 else 1 := by
    rw [Nat.add_assoc, hlevel _ (r+1) (by omega), hlevel _ r (by omega),hu r hr]
  have hb1 : X (b+1) 0 - X b 0 = 2 := by
    dsimp only [b]
    rw [next _ _ (by omega),if_pos rfl]
  have hc1 : X (c+1) 0 - X c 0 = 1 := by
    dsimp only [c]
    rw [next _ _ (by omega),if_neg (by omega)]
  have hc' : X (c+1) 0 = u+1 := by linear_combination hc1 + hc0
  refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
  · rw [hb0,hb]
    ring
  · rw [hx,hc]
    ring
  · rw [hs b j,hs c j,hb1,hc1,hc',hb0,hc0,hb,hc]
    ring

set_option maxHeartbeats 1500000 in
lemma delete {n N r : ℕ} (X : ℕ → Fin (n+1) → F)
    (hclose : X N = X 0) (hinj : Set.InjOn X (Set.Iio N))
    (hs : ∀ i, ∀ j : Fin (n+1), X (i+1) j = X i j + (X (i+1) 0 - X i 0) * X i 0 ^ j.val)
    (hr : 2 ≤ N-r) (a b c : ℕ → ℕ)
    (ho : ∀ i < r, ∀ j < r, a i < b j ∧ b i < c j)
    (hi : ∀ i < r, ∀ j < r, i < j → a i < a j ∧ b i < b j ∧ c i+2 ≤ c j)
    (hb : ∀ i < r, c i+2 ≤ N)
    (ha : ∀ i < r,
      (∀ j : Fin (n+1), X (a i) j = X (b i) j + 1 * X (b i) 0 ^ j.val) ∧
      (∀ j : Fin (n+1), X (c i) j = X (a i) j + (-1) * X (a i) 0 ^ j.val) ∧
      (∀ j : Fin (n+1), X (b i+1) j = X (c i+1) j + 1 * X (c i+1) 0 ^ j.val)) :
    ∃ (v : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk v v),
      w.IsCycle ∧ w.length = 2*(N-r) := by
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
  rw [show 2*(N-r)=2*N-2*r by omega]
  refine simple_graph_three_strip_deletion (wengerGraph n F) (2*N) r f fc fi fa
    (by omega) (fun i => 2*a i) (fun i => 2*b i+1) (fun i => 2*c i) ?_ ?_ ?_ ?_
  · intro i h j k
    obtain ⟨u,v⟩ := ho i h j k
    omega
  · intro i h j k e
    obtain ⟨u,v,w⟩ := hi i h j k e
    omega
  · intro i h
    have := hb i h
    omega
  · intro i h
    obtain ⟨h1,h2,h3⟩ := ha i h
    refine ⟨?_,?_,?_⟩
    · rw [fe,fo]
      exact (link _ _ 1 h1).symm
    · rw [fo,fe]
      exact link _ _ (-1) h2
    · rw [show 2*b i+1+1=2*(b i+1) by omega,show 2*c i+3=2*(c i+1)+1 by omega,fe,fo]
      exact (link _ _ 1 h3).symm

end WGBlocks

set_option maxHeartbeats 1000000

theorem wenger_prime_shift_block_deletions (F : Type*) [Field F] [Fintype F]
    (p : ℕ) [CharP F p] (hp : p.Prime) (hf : Fintype.card F = p) (hp5 : 5 ≤ p)
    (d m : ℕ) (hd : d+2=p) (hm : 2*p < m)
    (Y : ℕ → Fin (d+1) → F) (hc : Y m=Y 0) (hi : Set.InjOn Y (Set.Iio m))
    (hs : ∀ i < m, ∀ j : Fin (d+1), Y (i+1) j=Y i j+(Y (i+1) 0 - Y i 0)*Y i 0 ^ j.val)
    (hv : ∑ i ∈ Finset.range m, (Y (i+1) 0 - Y i 0)*Y i 0 ^ (d+1) = -2)
    (r : ℕ) (hr : 2 ≤ p*m-r) (a : ℕ → ℕ)
    (ha : ∀ i < r, a i+2*p ≤ m)
    (hsep : ∀ i < r, ∀ j < r, i < j → a i+2 ≤ a j)
    (hstep : ∀ i < r, ∀ j < 2*p-1, Y (a i+j+1) 0 - Y (a i+j) 0 = if j=p-1 then 2 else 1) :
    ∃ (v : (Fin (d+2) → F) ⊕ (Fin (d+2) → F)) (w : (wengerGraph (d+1) F).Walk v v),
      w.IsCycle ∧ w.length = 2*(p*m-r) := by
  obtain ⟨X,hcX,hiX,hsX,h0X,hvX⟩ := WGTop.lift hf hd hp5 (by omega) Y hc hi hs hv
  have hx (s : ℕ) (h : s ≤ m) : X s 0=Y s 0 := by simpa using h0X 0 s h
  let B := (p-1)/2*m + (p-1)
  let C := (p-1)*m + (2*p-2)
  refine WGBlocks.delete X hcX hiX hsX hr a (fun i => a i+B) (fun i => a i+C) ?_ ?_ ?_ ?_
  · intro i h j g
    have hi' := ha i h
    have h1 := Nat.mul_le_mul_right m (show 1 ≤ (p-1)/2 by omega)
    have h2 := Nat.mul_le_mul_right m (show (p-1)/2 + 1 ≤ p-1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h2
    rw [Nat.one_mul] at h1
    dsimp only [B,C]
    omega
  · intro i h j g he
    have := hsep i h j g he
    omega
  · intro i h
    have e : (p-1)*m+m = p*m := by rw [← Nat.succ_mul,show (p-1).succ=p by omega]
    have := ha i h
    dsimp only [C]
    omega
  · intro i h
    have hlim := ha i h
    let Z := fun j => X (a i+j)
    have hZ (s : ℕ) (j : Fin (d+2)) :
        Z (s+1) j = Z s j + (Z (s+1) 0 - Z s 0) * Z s 0 ^ j.val := hsX (a i+s) j
    have hu (j : ℕ) (hj : j < 2*p-1) :
        Z (j+1) 0-Z j 0 = if j=p-1 then 2 else 1 := by
      change X (a i+j+1) 0 - X (a i+j) 0 = _
      rw [hx _ (by omega),hx _ (by omega),hstep i h j hj]
    have hv' (t s : ℕ) (hl : s ≤ 2*p) (j : Fin (d+2)) :
        Z (t*m+s) j=Z s j+(t : F)*2*(∑ k ∈ Finset.range p, (k : F)^j.val) := by
      dsimp only [Z]
      rw [show a i+(t*m+s)=t*m+(a i+s) by omega,hvX t _ (by omega)]
    have he (t s : ℕ) (hl : s ≤ 2*p) : Z (t*m+s) 0 = Z s 0 := by
      dsimp only [Z]
      rw [show a i+(t*m+s)=t*m+(a i+s) by omega,h0X t _ (by omega),hx _ (by omega)]
    exact WGBlocks.chord_values hf (Z 0 0-1) hp hp5 hm Z hZ (by ring) hu hv' he
