import AFTD.Prelude
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerHammingCellTours
import AFTD.Kb.Tcs.WengerCoarseTour
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.HammingShortOppositePaths
import AFTD.Kb.Tcs.WengerHammingOppositePaths
import AFTD.Kb.Tcs.WengerExtensionSize
import AFTD.Kb.Tcs.PairedCellLengthInterval
import AFTD.Kb.Tcs.WengerCycleOfDistinctOwners
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# wenger_extension_long_cycles

Topic: graphs   Node: 9510ad39ec3f

Provenance: original. Related work: OP-4398, arXiv:2612.38329, Conjecture 1 and Theorems 1.1 and 1.2. The published short range and Hamiltonian endpoint hold uniformly. The full interval in that paper has dimension fixed and field order sufficiently large.

For every field F with Field and Fintype structures, and every natural number p with CharP F p, assume p is prime, p is at least seven and p² is at most the cardinality q of F. For every pair of natural numbers n and k satisfying p ≤ n+1 ≤ q and (2q+1)q^(n−1) < k ≤ q^(n+1), there are a vertex a in the sum of two copies of the functions from Fin (n+1) to F and a walk w from a to a in wengerGraph n F such that w is a cycle and has length exactly 2*k.
-/

namespace WGAssembly
open WGSmall

lemma choose_paths (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (M k : ℕ)
    (hm : p^p ≤ M) (hk : M*p ≤ k) (hu : k ≤ M*p^p)
    (w u : ℕ → ZMod p → ZMod p) (e : ℕ → ZMod p) :
    ∃ L : ℕ → ℕ, ∑ i ∈ Finset.range M, L i = k ∧
      ∀ i < M, 0 < L i ∧ Path (L i) (w i) (u i) (e i) := by
  have hcard := ZMod.card p
  have opt (i : ℕ) := hamming_short_opposite_paths (ZMod p) (by omega) (w i) (u i) (e i)
  choose s hs all using opt
  have sq : p^2 ≤ p^p := Nat.pow_le_pow_right (by omega) (by omega)
  have room : p+1 < p^p := lt_of_lt_of_le (by nlinarith) sq
  have low : ∑ i ∈ Finset.range M, s i ≤ k := by
    calc
      _ ≤ ∑ _i ∈ Finset.range M, p := Finset.sum_le_sum (fun i _ => (all i).1.trans_eq hcard)
      _ = M*p := by simp
      _ ≤ _ := hk
  obtain ⟨L,hl,len⟩ := paired_cell_length_interval M (p^p) k s hm
    (fun i _ => lt_of_le_of_lt (Nat.add_le_add_right ((all i).1.trans_eq hcard) 1) room) low hu
  refine ⟨L,len,?_⟩
  intro i hi
  have long (n : ℕ) (hn : n=p^p ∨ n=p^p-1) : Path n (w i) (u i) (e i) :=
    wenger_hamming_opposite_paths (ZMod p) p Fact.out hcard hp n hn (w i) (u i) (e i)
  rcases hl i hi with h|h|h|h
  · rw [h]
    exact ⟨hs i,(all i).2.1⟩
  · rw [h]
    exact ⟨by omega,(all i).2.2⟩
  · exact ⟨by omega,long _ (.inr h)⟩
  · exact ⟨by omega,long _ (.inl h)⟩

end WGAssembly

namespace WGAssembly
open WGCoarse
variable {K F : Type*} [Field K] [Fintype K] [Field F] {n : ℕ}

def E (x y : Fin (n+1) → F) : Prop := x = y + (x 0-y 0) • v n (y 0)

noncomputable def pack (ι : K →+* F) (s : Fin (n+1) → F) (w : K → K) :=
  s + encode ι n (s 0) w

lemma same_line (ι : K →+* F) (s : Fin (n+1) → F) (w y : K → K)
    (h : ∀ a : K, a ≠ ∑ j, y j → w a = y a) : E (pack ι s w) (pack ι s y) := by
  classical
  let e := ∑ j, y j
  have eq : w = y + Pi.single e (w e - y e) := by
    funext a
    by_cases ne : a=e
    · simp [ne]
    simp [Pi.single_eq_of_ne ne,h a ne]
  have lev : pack ι s y 0=s 0 + ι e := by rw [pack,Pi.add_apply,encode_level]
  have ex : pack ι s w = pack ι s y + ι (w e - y e) • v n (pack ι s y 0) := by
    conv_lhs => rw [eq]
    rw [lev]
    simp only [pack,map_add,encode_single,add_assoc]
  have dif : pack ι s w 0 - pack ι s y 0=ι (w e - y e) := by
    rw [ex]
    simp [v]
  unfold E
  rw [dif]
  exact ex

variable [DecidableEq K]

noncomputable def own (w : K → K) (t : K) : K → K := w + Pi.single t (t - ∑ a, w a)

lemma direction (w : K → K) (t : K) : ∑ a, own w t a = t := by
  simp [own,Finset.sum_add_distrib,Pi.single_apply]

lemma off (w : K → K) (t z : K) (h : z ≠ t) : own w t z=w z := by
  simp [own,h]

lemma owner_unique (w u : K → K) (t : K) (ht : t=∑ z, u z)
    (h : ∀ z, z ≠ t → w z=u z) : own w t = u := by
  have eq : (∑ z, w z) = (∑ z, u z) + (w t-u t) := by
    have sub : (∑ z, (w z - u z)) = w t-u t := by
      rw [Finset.sum_eq_single t]
      · intro z _ hz
        rw [h z hz,sub_self]
      · simp
    rw [Finset.sum_sub_distrib] at sub
    rw [← sub]
    abel
  funext z
  by_cases e : z=t
  · subst z
    simp only [own,Pi.add_apply,Pi.single_eq_same,eq,← ht]
    abel
  rw [off _ _ _ e,h _ e]

lemma from_E {k : ℕ} (hk : 2 ≤ k) (x y : ℕ → Fin (n+1) → F)
    (cl : x k=x 0) (xi : Set.InjOn x (Set.Iio k)) (yi : Set.InjOn y (Set.Iio k))
    (h : ∀ i < k, E (x i) (y i) ∧ E (x (i+1)) (y i)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  have pts (i : ℕ) (hi : i < k) (j : Fin (n+1)) :
      x i j = y i j + (x i 0 - y i 0) * y i 0 ^ j.val := congrFun (h i hi).1 j
  refine wenger_cycle_of_distinct_owners hk x (fun i => y i 0) cl xi ?_ ?_
  · have he (i : ℕ) (hi : i < k) :
        (fun j : Fin (n+1) => x i j + (y i 0 - x i 0) * y i 0 ^ j.val)=y i := by
      funext j
      rw [pts i hi j]
      ring
    intro i hi j hj eq
    exact yi hi hj ((he i hi).symm.trans (eq.trans (he j hj)))
  · intro i hi j
    have step : x (i+1) j = y i j + (x (i+1) 0 - y i 0) * y i 0 ^ j.val :=
      congrFun (h i hi).2 j
    rw [step,pts i hi j]
    ring

end WGAssembly

namespace WGAssembly
open WGCoarse

lemma realize (F : Type*) [Field F] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p)
    (ι : ZMod p →+* F) (n M k : ℕ) (hm : p^p ≤ M) (hk : M*p ≤ k)
    (hu : k ≤ M*p^p) (s : ℕ → Fin (n+1) → F) (cl : s M=s 0)
    (sep : ∀ i < M, ∀ j < M, ∀ u w : ZMod p → ZMod p,
      pack ι (s i) u = pack ι (s j) w → i=j ∧ u=w)
    (link : ∀ i < M, ∃ (u w : ZMod p → ZMod p) (c : F),
      pack ι (s (i+1)) w = pack ι (s i) u + c • v n (pack ι (s i) u 0)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  have pos : 0 < M := lt_of_lt_of_le (pow_pos (by omega) _) hm
  have h2 : 2 ≤ k := le_trans (show 2 ≤ p by omega)
    ((Nat.le_mul_of_pos_left _ pos).trans hk)
  have shift (i : ℕ) (hi : i < M) : s ((i+1)%M)=s (i+1) := by
    by_cases lt : i+1 < M
    · rw [Nat.mod_eq_of_lt lt]
    rw [show i+1=M by omega,Nat.mod_self,cl]
  have l (i : ℕ) : ∃ u w : ZMod p → ZMod p, i < M →
      E (pack ι (s ((i+1)%M)) w) (pack ι (s i) u) := by
    by_cases hi : i < M
    · obtain ⟨u,w,c,he⟩ := link i hi
      refine ⟨u,w,fun _ => ?_⟩
      rw [shift i hi]
      unfold E
      rw [he]
      simp [v]
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose u out hout using l
  let w (i : ℕ) := out (if i=0 then M-1 else i-1)
  let e (i : ℕ) := ∑ t, u i t
  have start (i : ℕ) (hi : i < M) : w ((i+1)%M)=out i := by
    by_cases lt : i+1 < M
    · simp [w,Nat.mod_eq_of_lt lt]
    have h : i+1=M := by omega
    simp [w,h,show M-1=i by omega]
  obtain ⟨L,hL,paths⟩ := choose_paths p hp M k hm hk hu w u e
  have hpos (i : ℕ) (hi : i < M) := (paths i hi).1
  have opt (i : ℕ) (hi : i < M) := (paths i hi).2
  unfold WGSmall.Path at opt
  choose! x t xi ti step first last offE using opt
  let X (i a : ℕ) := pack ι (s i) (x i a)
  let Y (i a : ℕ) := pack ι (s i) (own (x i a) (t i a))
  have Xinj (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (a : ℕ) (ha : a < L i)
      (b : ℕ) (hb : b < L j) (h : X i a=X j b) : i=j ∧ a=b := by
    obtain ⟨rfl,hx⟩ := sep _ hi _ hj _ _ h
    exact ⟨rfl,xi i hi ha hb hx⟩
  have Yinj (i : ℕ) (hi : i < M) (j : ℕ) (hj : j < M) (a : ℕ) (ha : a < L i)
      (b : ℕ) (hb : b < L j) (h : Y i a=Y j b) : i=j ∧ a=b := by
    obtain ⟨rfl,hy⟩ := sep _ hi _ hj _ _ h
    change own (x i a) (t i a)=own (x i b) (t i b) at hy
    have ht : t i a=t i b := by rw [← direction (x i a) (t i a),hy,direction]
    refine ⟨rfl,ti i hi a ha b hb ht ?_⟩
    intro z hz
    rw [← off (x i a) (t i a) z hz,hy,off _ _ _ (by rwa [← ht])]
  have inside (i : ℕ) (_ : i < M) (a : ℕ) (_ : a < L i) : E (X i a) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (off _ _ _ hz).symm
  have next (i : ℕ) (hi : i < M) (a : ℕ) (ha : a+1 < L i) : E (X i (a+1)) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (step i hi a ha z hz).trans (off _ _ _ hz).symm
  have cross (i : ℕ) (hi : i < M) : E (X ((i+1)%M) 0) (Y i (L i-1)) := by
    have h := owner_unique (x i (L i-1)) (u i) (e i) rfl (offE i hi)
    unfold X Y
    rw [first _ (Nat.mod_lt _ pos),start i hi,last _ hi,h]
    exact hout i hi
  have ready := cyclic_join_disjoint_paths E M pos L hpos X Y Xinj Yinj inside next cross
  dsimp only at ready
  rw [hL] at ready
  obtain ⟨A,B,close,hA,hB,h⟩ := ready
  exact from_E h2 A B close hA hB h

end WGAssembly

theorem wenger_extension_long_cycles (F : Type*) [Field F] [Fintype F] (p : ℕ)
    [CharP F p] (hp : p.Prime) (hp7 : 7 ≤ p) (hq : p^2 ≤ Fintype.card F)
    (n k : ℕ) (hb : p ≤ n+1) (hn : n+1 ≤ Fintype.card F)
    (hk : (2*Fintype.card F+1)*(Fintype.card F)^(n-1) < k) (hu : k ≤ (Fintype.card F)^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨ι,d,m,hm,hd,num,tours⟩ := wenger_hamming_cell_tours F p (by omega) n hb hn
  obtain ⟨j,hj,size,lo,up⟩ := wenger_extension_size p (Fintype.card F) n d m k hp7 hq hb hm hd num hk hu
  obtain ⟨s,cl,sep,links⟩ := tours j hj
  exact WGAssembly.realize F p hp7 ι n (m*p^j) k size lo up s cl sep links
