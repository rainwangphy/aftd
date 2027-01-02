import AFTD.Prelude
import AFTD.Kb.Tcs.WengerCycleLengthConjecture
import AFTD.Kb.Tcs.WengerMomentGridCoordinates
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.HammingGridPlanePath

/-!
# hamming_loop_prime_power

Topic: graphs   Node: c84dd4410fd5

Provenance: helper lemma. OP-4852, IN-4003. Extends the incidence model of arXiv:2612.38329, Proposition 2.3 and Corollary 3.9. For the Hamilton case compare arXiv:2406.00401v1 Question 7.2 and the revised paper on page 13. See state/campaigns/hamming_incidence_cycle_lengths/product.md, experiments 102246 and 102899, and the OP-4398 technique of fixing both ends of each cell.

For every alphabet of prime-power cardinality q at least three, in dimension q there is a closed sequence of k steps changing a single coordinate with distinct words before closure and distinct coordinate lines, whenever 4 ≤ k ≤ q^q and k ≠ 5.
-/

set_option maxHeartbeats 1500000
open Finset
namespace HGExtract

abbrev Lab (K : Type*) (n : ℕ) := Fin (n+1) → K
variable {K : Type*} [Field K] {n k : ℕ}

def label (u : Lab K n ⊕ Lab K n) : Lab K n := Sum.elim id id u

lemma right {u : Lab K n} {w : Lab K n ⊕ Lab K n}
    (h : (wengerGraph n K).Adj (.inl u) w) : w = .inr (label w) := by
  cases w with
  | inl v => exact False.elim h
  | inr v => rfl

lemma left {u : Lab K n} {w : Lab K n ⊕ Lab K n}
    (h : (wengerGraph n K).Adj (.inr u) w) : w = .inl (label w) := by
  cases w with
  | inl v => rfl
  | inr v => exact False.elim h

lemma rebase {z : Lab K n ⊕ Lab K n} (p : (wengerGraph n K).Walk z z)
    (hc : p.IsCycle) (hl : p.length = 2*k) :
    ∃ (x : Lab K n) (q : (wengerGraph n K).Walk (.inr x) (.inr x)),
      q.IsCycle ∧ q.length = 2*k := by
  classical
  cases z with
  | inr x => exact ⟨x,p,hc,hl⟩
  | inl x =>
    have h := p.adj_getVert_succ (i := 0) (by have := hc.three_le_length; omega)
    rw [p.getVert_zero] at h
    have hm : Sum.inr (label (p.getVert 1)) ∈ p.support := by
      have hm' := p.getVert_mem_support 1
      rwa [right h] at hm'
    refine ⟨_, p.rotate _ hm, (SimpleGraph.Walk.isCycle_rotate hm).mpr hc, ?_⟩
    rwa [SimpleGraph.Walk.length_rotate]

lemma alternating {z : Lab K n} (p : (wengerGraph n K).Walk (.inr z) (.inr z))
    (hc : p.IsCycle) (hl : p.length = 2*k) :
    ∃ X Y : ℕ → Lab K n,
      X k = X 0 ∧ Set.InjOn X (Set.Iio k) ∧ Set.InjOn Y (Set.Iio k) ∧
      ∀ i < k, ∀ j : Fin n,
        Y i j.succ = Y i 0 * X i j.castSucc - X i j.succ ∧
        Y i j.succ = Y i 0 * X (i+1) j.castSucc - X (i+1) j.succ := by
  let X (i : ℕ) := label (p.getVert (2*i))
  let Y (i : ℕ) := label (p.getVert (2*i+1))
  have even (i : ℕ) (hi : i ≤ k) : p.getVert (2*i) = Sum.inr (X i) := by
    induction i with
    | zero => simp [X,label]
    | succ i ih =>
      have a := p.adj_getVert_succ (i := 2*i) (by omega)
      rw [ih (by omega)] at a
      have b := p.adj_getVert_succ (i := 2*i+1) (by omega)
      rw [left a] at b
      change p.getVert (2*(i+1)) = Sum.inr (label (p.getVert (2*(i+1))))
      rw [show 2*(i+1) = 2*i+1+1 by omega]
      exact right b
  have odd (i : ℕ) (hi : i < k) : p.getVert (2*i+1) = Sum.inl (Y i) := by
    have a := p.adj_getVert_succ (i := 2*i) (by omega)
    rw [even i hi.le] at a
    exact left a
  have inj (a b : ℕ) (ha : a < 2*k) (hb : b < 2*k)
      (he : p.getVert a = p.getVert b) : a = b :=
    hc.getVert_injOn' (show a ≤ p.length - 1 by omega)
      (show b ≤ p.length - 1 by omega) he
  refine ⟨X,Y,?_,?_,?_,?_⟩
  · simp [X,← hl]
  · intro i hi j hj he
    change i < k at hi
    change j < k at hj
    have := inj (2*i) (2*j) (by omega) (by omega) (by rw [even i hi.le,even j hj.le,he])
    omega
  · intro i hi j hj he
    change i < k at hi
    change j < k at hj
    have := inj (2*i+1) (2*j+1) (by omega) (by omega) (by rw [odd i hi,odd j hj,he])
    omega
  intro i hi j
  have a := p.adj_getVert_succ (i := 2*i) (by omega)
  have b := p.adj_getVert_succ (i := 2*i+1) (by omega)
  rw [even i hi.le,odd i hi] at a
  rw [odd i hi,show 2*i+1+1 = 2*(i+1) by omega,even (i+1) hi] at b
  exact ⟨eq_sub_iff_add_eq.mpr (a j), eq_sub_iff_add_eq.mpr (b j)⟩

lemma transport (F : Type*) [Fintype F] [Fintype K]
    (size : Fintype.card K = Fintype.card F) (hf : Fintype.card K = n+1)
    {z : Lab K n ⊕ Lab K n} (p : (wengerGraph n K).Walk z z)
    (hc : p.IsCycle) (hl : p.length = 2*k) : WGS.Loop F (Fintype.card F) k := by
  classical
  obtain ⟨_,q,hq,lq⟩ := rebase p hc hl
  obtain ⟨X,Y,close,ix,iy,inc⟩ := alternating q hq lq
  obtain ⟨T,ht⟩ := wenger_moment_grid_coordinates K n hf
  let letter : K ≃ F := Fintype.equivOfCardEq size
  let coord : K ≃ Fin (Fintype.card F) := Fintype.equivFinOfCardEq size
  let word (x : Lab K n) : WGS.Word (Fintype.card F) F := fun j => letter (T x (coord.symm j))
  have wi : Function.Injective word := by
    intro x y h
    apply T.injective
    funext s
    apply letter.injective
    simpa only [word,Equiv.symm_apply_apply] using congrFun h (coord s)
  have rel (x y : Lab K n) (t : K) :
      WGS.same (word x) (word y) (coord t) ↔
        ∀ j : Fin n, t * x j.castSucc - x j.succ = t * y j.castSucc - y j.succ := by
    rw [ht x y t]
    constructor
    · intro h s hst
      apply letter.injective
      simpa only [word,Equiv.symm_apply_apply] using h (coord s) (coord.injective.ne hst)
    · intro h l hl'
      exact congrArg letter (h (coord.symm l) (fun g => hl' (coord.symm_apply_eq.mp g)))
  refine ⟨fun i => word (X i), fun i => coord (Y i 0), congrArg word close, ?_, ?_, ?_⟩
  · exact fun _ hi _ hj h => ix hi hj (wi h)
  · intro i hi
    exact (rel (X i) (X (i+1)) (Y i 0)).mpr fun j =>
      (inc i hi j).1.symm.trans (inc i hi j).2
  intro i hi j hj htij line
  have eq : Y i 0 = Y j 0 := coord.injective htij
  have H := (rel (X i) (X j) (Y i 0)).mp line
  apply iy hi hj
  funext l
  refine Fin.cases eq (fun a => ?_) l
  rw [(inc i hi a).1,(inc j hj a).1,← eq]
  exact H a

end HGExtract

theorem hamming_loop_prime_power (F : Type*) [Fintype F] (hq : 3 ≤ Fintype.card F)
    (pp : IsPrimePow (Fintype.card F)) (k : ℕ) (lo : 4 ≤ k)
    (hi : k ≤ Fintype.card F ^ Fintype.card F) (hne : k ≠ 5) :
    WGS.Loop F (Fintype.card F) k := by
  classical
  obtain ⟨p,r,hp,hr,he⟩ := (isPrimePow_nat_iff _).mp pp
  let : Fact p.Prime := ⟨hp⟩
  let K := GaloisField p r
  let : Fintype K := Fintype.ofFinite K
  have size : Fintype.card K = Fintype.card F :=
    (Fintype.card_eq_nat_card.trans (GaloisField.card p r hr.ne')).trans he
  let n := Fintype.card K - 1
  have hf : Fintype.card K = n+1 := by unfold n; omega
  obtain ⟨_,walk,hc,hl⟩ := wenger_cycle_length_conjecture K (by omega) n (by omega)
    le_rfl k lo (by rwa [← hf, size]) hne
  exact HGExtract.transport F size hf walk hc hl
