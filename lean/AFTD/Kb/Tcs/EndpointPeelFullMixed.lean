import AFTD.Prelude
import AFTD.Kb.Tcs.EndpointPeelRead
import AFTD.Kb.Tcs.EndpointPeelMarginal
import AFTD.Kb.Tcs.EndpointPeelMixed
import AFTD.Kb.Tcs.G

/-!
# endpoint_peel_full_mixed

Topic: graphs   Node: d8f3a06350d8

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

For n coin choices, the unnormalized product moment at positions r<t<n is 2^(n-t-1) times endpoint_peel_mixed at r,t. The same factor for one-time responses is provided in the proof development.
-/

open Finset

theorem endpoint_peel_read_future {x y : ℕ → ℝ} {r n : ℕ} (h : r < n) (S : Finset ℕ) :
    endpoint_peel_read x y (insert n S) r = endpoint_peel_read x y S r := by
  have hi : range r ∩ insert n S = range r ∩ S := by ext a; simp; omega
  have hd : range r \ insert n S = range r \ S := by ext a; simp; omega
  simp [endpoint_peel_read,hi,hd,Nat.ne_of_lt h]

theorem endpoint_peel_prefix_sum {D k : ℕ} (h : k ≤ D) (G : Finset ℕ → ℝ)
    (hl : ∀ n ≥ k, ∀ S, G (insert n S) = G S) :
    ∑ S ∈ (range D).powerset, G S = (2:ℝ)^(D-k) * ∑ S ∈ (range k).powerset, G S := by
  induction D, h using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [range_add_one, sum_powerset_insert (notMem_range_self)]
    have hh : ∑ S ∈ (range n).powerset, G (insert n S) = ∑ S ∈ (range n).powerset, G S :=
      sum_congr rfl fun S _ => hl n h S
    rw [hh,ih,show n+1-k=n-k+1 by omega,pow_succ]
    ring

theorem endpoint_peel_complement_sum (t : ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ (range t).powerset, f (range t \ S) = ∑ S ∈ (range t).powerset, f S := by
  let g := fun S : Finset ℕ => range t \ S
  have hm : ∀ S ∈ (range t).powerset, g S ∈ (range t).powerset := fun _ _ =>
    mem_powerset.mpr sdiff_subset
  have hinv (S : Finset ℕ) (hs : S ∈ (range t).powerset) : g (g S) = S := by
    have hsub := mem_powerset.mp hs
    ext a
    simp [g]
    exact fun ha => mem_range.mp (hsub ha)
  exact sum_nbij' g g hm hm hinv hinv (fun _ _ => rfl)

theorem endpoint_peel_read_complement (x y : ℕ → ℝ) (S : Finset ℕ) {r t : ℕ} (hr : r < t) :
    endpoint_peel_read x y S r = endpoint_peel_read y x (range t \ S) r := by
  have hi : range r ∩ (range t \ S) = range r \ S := by ext a; simp; omega
  have hd : range r \ (range t \ S) = range r ∩ S := by ext a; simp; omega
  by_cases hs : r ∈ S <;> simp [endpoint_peel_read,hs,hi,hd,hr]

theorem endpoint_peel_full_marginal (n t : ℕ) (ht : t<n) (f : ℝ → ℝ) (x y : ℕ → ℝ) :
    ∑ S ∈ (range n).powerset, f (endpoint_peel_read x y S t) =
      (2:ℝ)^(n-(t+1)) * endpoint_peel_marginal f x y t := by
  rw [endpoint_peel_prefix_sum (k := t+1) ht (fun S => f (endpoint_peel_read x y S t))
    (fun k hk S => by rw [endpoint_peel_read_future (by omega : t<k)])]
  congr 1
  rw [range_add_one,sum_powerset_insert notMem_range_self]
  have h0 {S : Finset ℕ} (hs : S ∈ (range t).powerset) : t ∉ S :=
    fun H => notMem_range_self (mem_powerset.mp hs H)
  have hv {S : Finset ℕ} (hs : S ∈ (range t).powerset) : range t ∩ insert t S = S := by
    have hh := mem_powerset.mp hs
    ext a
    simp
    exact fun h => mem_range.mp (hh h)
  have hA : ∑ S ∈ (range t).powerset, f (endpoint_peel_read x y S t) =
      ∑ S ∈ (range t).powerset, f (y S.card) := by
    rw [← endpoint_peel_complement_sum t (fun S => f (y S.card))]
    apply sum_congr rfl
    intro S hS
    simp [endpoint_peel_read,h0 hS]
  have hB : ∑ S ∈ (range t).powerset, f (endpoint_peel_read x y (insert t S) t) =
      ∑ S ∈ (range t).powerset, f (x S.card) := by
    apply sum_congr rfl
    intro S hS
    simp [endpoint_peel_read,hv hS]
  rw [hA,hB,add_comm,endpoint_peel_marginal,sum_add_distrib]

open Finset in
theorem endpoint_peel_full_mixed (n r t : ℕ) (ht : t < n) (hr : r < t) (x y : ℕ → ℝ) :
    ∑ S ∈ (range n).powerset, endpoint_peel_read x y S r * endpoint_peel_read x y S t =
      (2:ℝ)^(n-(t+1)) * endpoint_peel_mixed x y r t := by
  rw [endpoint_peel_prefix_sum (k := t+1) ht
    (fun S => endpoint_peel_read x y S r * endpoint_peel_read x y S t)
    (fun k hk S => by rw [endpoint_peel_read_future (by omega : r<k),
      endpoint_peel_read_future (by omega : t<k)])]
  congr 1
  rw [range_add_one,sum_powerset_insert notMem_range_self]
  have h0 {S : Finset ℕ} (hs : S ∈ (range t).powerset) : t ∉ S :=
    fun H => notMem_range_self (mem_powerset.mp hs H)
  have hv {S : Finset ℕ} (hs : S ∈ (range t).powerset) : range t ∩ insert t S = S := by
    have hh := mem_powerset.mp hs
    ext a
    simp
    exact fun h => mem_range.mp (hh h)
  have hA : ∑ S ∈ (range t).powerset, endpoint_peel_read x y S r * endpoint_peel_read x y S t =
      ∑ S ∈ (range t).powerset, endpoint_peel_read y x S r * y S.card := by
    rw [← endpoint_peel_complement_sum t (fun S => endpoint_peel_read y x S r * y S.card)]
    apply sum_congr rfl
    intro S hS
    rw [← endpoint_peel_read_complement x y S hr]
    simp [endpoint_peel_read,h0 hS]
  have hB : ∑ S ∈ (range t).powerset, endpoint_peel_read x y (insert t S) r *
        endpoint_peel_read x y (insert t S) t =
      ∑ S ∈ (range t).powerset, endpoint_peel_read x y S r * x S.card := by
    apply sum_congr rfl
    intro S hS
    rw [endpoint_peel_read_future hr]
    simp [endpoint_peel_read,hv hS]
  rw [hA,hB,add_comm,endpoint_peel_mixed,sum_add_distrib]
