import AFTD.Prelude
import AFTD.Kb.Tcs.WengerBinaryHammingCellTours
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.HammingFourNormalizedPaths
import AFTD.Kb.Tcs.HammingFourRelabel
import AFTD.Kb.Tcs.WengerBinaryExtensionSize
import AFTD.Kb.Tcs.PairedCellLengthInterval
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.HammingShortOppositePaths
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCoarseTour

/-!
# wenger_binary_extension_long_cycles

Topic: graphs   Node: fe54e5840539

Provenance: original. Related work: OP-4398, IN-3355 and IN-3367. Partial answer to Conjecture 1 in arXiv:2612.38329 beyond the short interval and Hamilton endpoint of Theorem 1.1 and the fixed-dimension asymptotic of Theorem 1.2. Four-symbol cell paths from experiments 90931 and 90934.

In every finite field F of characteristic two and order q, for natural n,k such that 4 ≤ n+1 ≤ q, q^(n+1) ≥ 65536 and max(q^n,3072) ≤ k ≤ q^(n+1), the Wenger graph wengerGraph n F has a simple cycle of length 2k.
-/

namespace WGBinAssembly

open WGCoarse (v)
open WGAssembly (E from_E)
open WGBinary (encode encode_level encode_single)

abbrev Alphabet := ZMod 2 × ZMod 2

lemma choose_paths (M k : ℕ) (hm : 256 ≤ M) (hk : M*6 ≤ k) (hu : k ≤ M*256)
    (w u : ℕ → Alphabet → Alphabet) (e : ℕ → Alphabet) :
    ∃ L : ℕ → ℕ, ∑ i ∈ Finset.range M, L i = k ∧
      ∀ i < M, 0 < L i ∧ WGSmall.Path (L i) (w i) (u i) (e i) := by
  have hcard : Fintype.card Alphabet = 4 := by simp [Alphabet]
  have low : ∑ _i ∈ Finset.range M, (6 : ℕ) ≤ k := by
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact hk
  obtain ⟨L,hl,len⟩ := paired_cell_length_interval M 256 k (fun _ => 6) hm
    (fun _ _ => by decide) low hu
  refine ⟨L,len,?_⟩
  intro i hi
  have opt : L i = 6 ∨ L i = 7 ∨ L i = 255 ∨ L i = 256 := hl i hi
  exact ⟨by omega, hamming_four_relabel (hamming_four_normalized_paths _ opt)
    hcard (w i) (u i) (e i)⟩

section
variable {K F : Type*} [AddCommGroup K] [Fintype K] [Field F] {n : ℕ}

noncomputable def pack (ι : K →+ F) (s : Fin (n+1) → F) (w : K → K) :=
  s + encode ι n (s 0) w

lemma same_line (ι : K →+ F) (s : Fin (n+1) → F) (w y : K → K)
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

end

lemma join (F : Type*) [Field F] (ι : Alphabet →+ F) (n M k : ℕ)
    (hm : 256 ≤ M) (hk : M*6 ≤ k) (hu : k ≤ M*256)
    (s : ℕ → Fin (n+1) → F) (cl : s M=s 0)
    (sep : ∀ i < M, ∀ j < M, ∀ u w : Alphabet → Alphabet,
      pack ι (s i) u = pack ι (s j) w → i=j ∧ u=w)
    (link : ∀ i < M, ∃ (u w : Alphabet → Alphabet) (c : F),
      pack ι (s (i+1)) w = pack ι (s i) u + c • v n (pack ι (s i) u 0)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  classical
  have pos : 0 < M := by omega
  have h2 : 2 ≤ k := by omega
  have shift (i : ℕ) (hi : i < M) : s ((i+1)%M)=s (i+1) := by
    by_cases lt : i+1 < M
    · rw [Nat.mod_eq_of_lt lt]
    rw [show i+1=M by omega,Nat.mod_self,cl]
  have l (i : ℕ) : ∃ u w : Alphabet → Alphabet, i < M →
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
  obtain ⟨L,hL,paths⟩ := choose_paths M k hm hk hu w u e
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

end WGBinAssembly

theorem wenger_binary_extension_long_cycles (F : Type*) [Field F] [Fintype F]
    [CharP F 2] (n k : ℕ) (hb : 4 ≤ n+1) (hn : n+1 ≤ Fintype.card F)
    (ht : 65536 ≤ (Fintype.card F)^(n+1)) (hk : (Fintype.card F)^n ≤ k)
    (hs : 3072 ≤ k) (hu : k ≤ (Fintype.card F)^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  obtain ⟨ι,d,m,_,hm,hd,num,tours⟩ := wenger_binary_hamming_cell_tours F n hb hn
  obtain ⟨j,hj,size,lo,up⟩ :=
    wenger_binary_extension_size (Fintype.card F) n d m k hm hd num ht hk hs hu
  obtain ⟨s,cl,sep,links⟩ := tours j hj
  exact WGBinAssembly.join F ι n (m*2^j) k size lo up s cl sep links
