import AFTD.Prelude
import AFTD.Kb.Tcs.WengerSmallBoundaryLongCycles
import AFTD.Kb.Tcs.WengerExtensionLongCycles
import AFTD.Kb.Tcs.HammingShortOppositePaths
import AFTD.Kb.Tcs.PairedCellLengthInterval
import AFTD.Kb.Tcs.CyclicJoinDisjointPaths
import AFTD.Kb.Tcs.WengerHammingCellTours
import AFTD.Kb.Tcs.WengerGraph
import AFTD.Kb.Tcs.WengerCoarseTour

/-!
# wenger_five_extension_long_cycles

Topic: graphs   Node: 342b9a2f560d

Provenance: helper lemma. IN-3367, OP-4398. arXiv:2612.38329, Conjecture 1 and Theorems 1.1–1.2. Five-symbol endpoint construction from the orderings of experiments 91150 and 91153. See turns.md.

In characteristic five over a finite field F of size q at least 25, the Wenger graph in dimension n has a simple cycle of length 2k whenever 5 ≤ n+1 ≤ q and (2q+1)q^(n−1) < k ≤ q^(n+1).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

set_option maxHeartbeats 1200000 in
theorem hamming_five_relabel {k : ℕ}
    (h : ∀ d : Fin 5, ∃ (a b : Fin 5 → Fin 5) (e : Fin 5),
      WGSmall.Path k a b e ∧ (Finset.univ.filter fun z => z ≠ e ∧ a z ≠ b z).card = d.val)
    {K : Type*} [Fintype K] (hc : Fintype.card K = 5) (w v : K → K) (e : K) :
    WGSmall.Path k w v e := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have memS (z : K) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  have he : e ∉ S := by simp [memS]
  have hd : S.card < 5 := by
    have upper := Finset.card_le_univ (insert e S)
    rw [Finset.card_insert_of_notMem he,hc] at upper
    exact upper
  obtain ⟨a,b,q,path,count⟩ := h ⟨S.card,hd⟩
  let T := Finset.univ.filter fun z => z ≠ q ∧ a z ≠ b z
  have memT (z : Fin 5) : z ∈ T ↔ z ≠ q ∧ a z ≠ b z := by simp [T]
  have hq : q ∉ T := by simp [memT]
  have ht : T.card = S.card := count
  let E : Fin 5 ≃ K := (Fintype.equivFinOfCardEq hc).symm
  let D : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let A : Fin S.card ≃ T :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans ht)).symm
  let f (i : Fin S.card) := E (A i).val
  let g (i : Fin S.card) := (D i).val
  have fi : Function.Injective (Fin.cons (α := fun _ => K) (E q) f) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      have eq : (A i).val = q := E.injective hi
      exact hq (eq ▸ (A i).property)
    · intro i j eq
      exact A.injective (Subtype.ext (E.injective eq))
  have gi : Function.Injective (Fin.cons (α := fun _ => K) e g) := by
    apply Fin.cons_injective_of_injective
    · rintro ⟨i,hi⟩
      exact he (hi ▸ (show g i ∈ S from (D i).property))
    · exact Subtype.val_injective.comp D.injective
  obtain ⟨ρ,hρ⟩ := Equiv.Perm.exists_extending_pair _ _ fi gi
  let π : Fin 5 ≃ K := E.trans ρ
  have h0 : π q = e := by
    have eq := hρ 0
    simp only [Fin.cons_zero] at eq
    exact eq
  have hs (i : Fin S.card) : π (A i).val = (D i).val := by
    have eq := hρ i.succ
    simp only [Fin.cons_succ] at eq
    exact eq
  have indexed (z : Fin 5) : z ∈ T ↔ π z ∈ S := by
    constructor
    · intro hz
      obtain ⟨i,hi⟩ := A.surjective ⟨z,hz⟩
      have eq : (A i).val = z := congrArg Subtype.val hi
      rw [← eq, hs]
      exact (D i).property
    · intro hz
      obtain ⟨i,hi⟩ := D.surjective ⟨π z,hz⟩
      have eq : (A i).val = z :=
        π.injective ((hs i).trans (congrArg Subtype.val hi))
      rw [← eq]
      exact (A i).property
  have two (a b c d : K) (diff : a ≠ b ↔ c ≠ d) :
      ∃ σ : Equiv.Perm K, σ a = c ∧ σ b = d := by
    by_cases eq : a=b
    · have eq' : c=d := by by_contra ne; exact diff.mpr ne eq
      exact ⟨Equiv.swap a c,by simp,by rw [← eq,← eq']; simp⟩
    have eq' := diff.mp eq
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
      (fun z : Bool => if z then a else b) (fun z => if z then c else d)
      (by intro i j; cases i <;> cases j <;> simp [eq,Ne.symm eq])
      (by intro i j; cases i <;> cases j <;> simp [eq',eq'.symm])
    exact ⟨σ,hσ true,hσ false⟩
  obtain ⟨x,t,xi,ti,step,x0,tlast,last⟩ := path
  have maps (z : Fin 5) : ∃ σ : Equiv.Perm K, σ (E (x 0 z))=w (π z) ∧
      (π z ≠ e → σ (E (x (k-1) z))=v (π z)) := by
    by_cases hn : π z = e
    · exact ⟨Equiv.swap (E (x 0 z)) (w (π z)),by simp,fun ne => (ne hn).elim⟩
    have nz : z ≠ q := fun hz => hn ((congrArg π hz).trans h0)
    have diff : E (x 0 z) ≠ E (x (k-1) z) ↔ w (π z) ≠ v (π z) := by
      rw [x0,last z nz]
      constructor
      · intro hne
        have ab : a z ≠ b z := fun eq => hne (congrArg E eq)
        exact ((memS _).mp ((indexed z).mp ((memT _).mpr ⟨nz,ab⟩))).2
      · intro hne
        exact E.injective.ne ((memT _).mp ((indexed z).mpr ((memS _).mpr ⟨hn,hne⟩))).2
    obtain ⟨σ,h1,h2⟩ := two _ _ _ _ diff
    exact ⟨σ,h1,fun _ => h2⟩
  choose σ h1 h2 using maps
  let y (i : ℕ) (z : K) := σ (π.symm z) (E (x i (π.symm z)))
  have atπ (i : ℕ) (z : Fin 5) : y i (π z) = σ z (E (x i z)) := by simp [y]
  refine ⟨y,fun i => π (t i),?_,?_,?_,?_,(congrArg π tlast).trans h0,?_⟩
  · intro i hi j hj eq
    apply xi hi hj
    funext z
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ,eq]
  · intro i hi j hj eq same
    apply ti i hi j hj (π.injective eq)
    intro z hz
    apply E.injective
    apply (σ z).injective
    rw [← atπ,← atπ]
    exact same (π z) (π.injective.ne hz)
  · intro i hi s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,atπ,step _ hi z (fun hz => hs' (congrArg π hz))]
  · funext s
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h1]
  · intro s hs'
    obtain ⟨z,rfl⟩ := π.surjective s
    rw [atπ,h2 _ hs']

open WGTape in
set_option maxHeartbeats 2200000 in
theorem hamming_five_cell_paths {k : ℕ} (hk : k=3124 ∨ k=3125)
    {K : Type*} [Fintype K] (hc : Fintype.card K = 5) (w v : K → K) (e : K) :
    WGSmall.Path k w v e := by
  refine hamming_five_relabel ?_ hc w v e
  intro d
  rcases hk with rfl|rfl <;> fin_cases d
  · have h : turns 5 order5 3124 20 0 0 1108 1829 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3124 0 0 0 0 0 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3124 0 0 0 0 1828 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3124 0 0 0 1828 2485 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3124 3 70 948 1170 2298 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3125 0 0 0 0 0 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3125 0 0 0 0 1828 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3125 0 0 0 1828 2485 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3125 2 0 81 634 1595 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩
  · have h : turns 5 order5 3125 3 70 948 1170 2298 = true := by decide +kernel
    exact ⟨_,_,_,turn_path 5 checked5 h, by decide +kernel⟩

namespace WGFivAssembly

open WGCoarse (v)
open WGAssembly (E pack same_line own direction off owner_unique from_E)

abbrev Alphabet := ZMod 5

lemma size (q n d m k : ℕ) (hq : 25 ≤ q) (hn : 5 ≤ n+1)
    (hm : 0 < m) (hd : q ≤ 5^d*5) (hc : m*5^d*3125=q^(n+1))
    (hk : (2*q+1)*q^(n-1) < k) (hu : k ≤ q^(n+1)) :
    ∃ j ≤ d, 3125 ≤ m*5^j ∧ (m*5^j)*6 ≤ k ∧ k ≤ (m*5^j)*3125 := by
  have qp : 0 < q := by omega
  have top : 3125 ≤ m*5^d := by
    have cap : 25^5 ≤ m*5^d*3125 :=
      ((Nat.pow_le_pow_left hq 5).trans (Nat.pow_le_pow_right qp hn)).trans_eq hc.symm
    norm_num at cap
    omega
  have low : 2*q^n ≤ k := by
    calc
      2*q^n = (2*q)*q^(n-1) := by
        rw [mul_assoc, ← pow_succ', show n-1+1=n by omega]
      _ ≤ (2*q+1)*q^(n-1) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := hk.le
  have small : 25^4 ≤ q^n :=
    (Nat.pow_le_pow_left hq 4).trans (Nat.pow_le_pow_right qp (by omega))
  norm_num at small
  let M (j : ℕ) := m*5^j
  have last : 3125 ≤ M d ∧ k ≤ M d*3125 := ⟨top, hu.trans_eq hc.symm⟩
  have hex : ∃ j, 3125 ≤ M j ∧ k ≤ M j*3125 := ⟨d, last⟩
  let j := Nat.find hex
  have hj : 3125 ≤ M j ∧ k ≤ M j*3125 := Nat.find_spec hex
  refine ⟨j, Nat.find_min' hex last, hj.1, ?_, hj.2⟩
  change M j*6 ≤ k
  by_cases hz : j = 0
  · have base : 0 < m*6 ∧ m*6 ≤ q^n := by
      refine ⟨Nat.mul_pos hm (by decide), ?_⟩
      apply Nat.le_of_mul_le_mul_right _ (show 0 < (5:ℕ)^d by positivity)
      have cap : m*5^d*3125 ≤ q^n*5^d*5 := by
        rw [hc, pow_succ, mul_assoc (q^n)]
        exact Nat.mul_le_mul_left _ hd
      rw [mul_right_comm m 6 (5^d)]
      omega
    simpa only [hz, M, pow_zero, mul_one] using base.2.trans (show q^n ≤ k by omega)
  have prev : ¬ (3125 ≤ M (j-1) ∧ k ≤ M (j-1)*3125) :=
    Nat.find_min hex (show j-1 < j by omega)
  have step : M j = M (j-1)*5 := by
    calc
      M j = M (j-1+1) := congrArg M (show j=j-1+1 by omega)
      _ = M (j-1)*5 := by unfold M; rw [pow_succ,mul_assoc]
  rw [step]
  omega

open WGSmall in
lemma short (K : Type*) [Field K] [Fintype K]
    (hp : Fintype.card K = 5) (w v : K → K) (e : K) :
    ∃ s : ℕ, 0 < s ∧ s ≤ 6 ∧ Path s w v e ∧ Path (s+1) w v e := by
  classical
  let S := Finset.univ.filter fun z => z ≠ e ∧ w z ≠ v z
  have mem (z : K) : z ∈ S ↔ z ≠ e ∧ w z ≠ v z := by simp [S]
  by_cases empty : S=∅
  · have same (z : K) (ne : z ≠ e) : w z=v z := by
      by_contra h
      have := (mem z).mpr ⟨ne,h⟩
      simp [empty] at this
    exact ⟨6,by omega,by omega,at_zero (by omega) w v e same 6 (.inl rfl),
      at_zero (by omega) w v e same 7 (.inr rfl)⟩
  have pos : 0 < S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have upper := Finset.card_le_univ (insert e S)
  rw [Finset.card_insert_of_notMem (by simp [mem])] at upper
  let E : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let t (i : ℕ) := if hi : i < S.card then (E ⟨i,hi⟩).val else e
  have dec (i : ℕ) (hi : i < S.card) : t i ≠ e ∧ w (t i) ≠ v (t i) := by
    apply (mem _).mp
    rw [show t i=(E ⟨i,hi⟩).val by simp [t,hi]]
    exact (E _).property
  have inj : Set.InjOn t (Set.Iio S.card) := by
    intro i hi j hj he
    change i < S.card at hi
    change j < S.card at hj
    simp only [t,dif_pos hi,dif_pos hj] at he
    exact congrArg Fin.val (E.injective (Subtype.ext he))
  have hit (z : K) (hz : z ≠ e) (ne : w z ≠ v z) : ∃ i < S.card, t i=z := by
    obtain ⟨i,h⟩ := E.surjective ⟨z,(mem z).mpr ⟨hz,ne⟩⟩
    exact ⟨i.val,i.isLt,by simp [t,i.isLt,h]⟩
  refine ⟨S.card+1,by omega,upper.trans (by omega),linear w v e _ t (fun i hi => (dec i hi).2)
    inj (fun i hi he => ((dec i hi).1 he).elim) hit,?_⟩
  let u : K → K := Function.update v e (w e+1)
  have step : Path (S.card+1+1) w u e := by
    refine linear w u e _ (Nat.casesOn · e t) ?_ ?_ ?_ ?_
    · rintro (_|i) hi
      · simp [u]
      · simpa [u,(dec i (by omega)).1] using (dec i (by omega)).2
    · intro i hi j hj h
      change i < S.card+1 at hi
      change j < S.card+1 at hj
      cases i <;> cases j
      · rfl
      · exact ((dec _ (Nat.lt_of_succ_lt_succ hj)).1 h.symm).elim
      · exact ((dec _ (Nat.lt_of_succ_lt_succ hi)).1 h).elim
      · exact congrArg Nat.succ (inj (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) h)
    · rintro (_|i) hi he
      · omega
      exact ((dec i (by omega)).1 he).elim
    · intro z hz h
      obtain ⟨i,hi,he⟩ := hit z hz (by simpa [u,hz] using h)
      exact ⟨i+1,by omega,he⟩
  obtain ⟨x,y,a,b,c,hx,hy,off⟩ := step
  exact ⟨x,y,a,b,c,hx,hy,fun z hz => by simpa [u,hz] using off z hz⟩

lemma choose_paths [Fact (Nat.Prime 5)] (M k : ℕ) (hm : 3125 ≤ M) (hk : M*6 ≤ k) (hu : k ≤ M*3125)
    (w u : ℕ → Alphabet → Alphabet) (e : ℕ → Alphabet) :
    ∃ L : ℕ → ℕ, ∑ i ∈ Finset.range M, L i = k ∧
      ∀ i < M, 0 < L i ∧ WGSmall.Path (L i) (w i) (u i) (e i) := by
  have hcard : Fintype.card Alphabet = 5 := ZMod.card 5
  have opt (i : ℕ) := short Alphabet hcard (w i) (u i) (e i)
  choose s hs all using opt
  have low : ∑ i ∈ Finset.range M, s i ≤ k := by
    calc
      _ ≤ ∑ _i ∈ Finset.range M, (6 : ℕ) := Finset.sum_le_sum (fun i _ => (all i).1)
      _ = M*6 := by simp
      _ ≤ _ := hk
  obtain ⟨L,hl,len⟩ := paired_cell_length_interval M 3125 k s hm
    (fun i _ => by have := (all i).1; omega) low hu
  refine ⟨L,len,?_⟩
  intro i hi
  rcases hl i hi with h|h|h|h
  · rw [h]
    exact ⟨hs i,(all i).2.1⟩
  · rw [h]
    exact ⟨by omega,(all i).2.2⟩
  · exact ⟨by omega,hamming_five_cell_paths (.inl h) hcard (w i) (u i) (e i)⟩
  · exact ⟨by omega,hamming_five_cell_paths (.inr h) hcard (w i) (u i) (e i)⟩

lemma join (F : Type*) [Field F] [Fact (Nat.Prime 5)] (ι : Alphabet →+* F) (n M k : ℕ)
    (hm : 3125 ≤ M) (hk : M*6 ≤ k) (hu : k ≤ M*3125)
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
    rw [← WGAssembly.off (x i a) (t i a) z hz,hy,WGAssembly.off _ _ _ (by rwa [← ht])]
  have inside (i : ℕ) (_ : i < M) (a : ℕ) (_ : a < L i) : E (X i a) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (WGAssembly.off _ _ _ hz).symm
  have next (i : ℕ) (hi : i < M) (a : ℕ) (ha : a+1 < L i) : E (X i (a+1)) (Y i a) := by
    apply same_line
    rw [direction]
    exact fun z hz => (step i hi a ha z hz).trans (WGAssembly.off _ _ _ hz).symm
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

end WGFivAssembly

theorem wenger_five_extension_long_cycles (F : Type*) [Field F] [Fintype F]
    [CharP F 5] (hq : 25 ≤ Fintype.card F) (n k : ℕ)
    (hb : 5 ≤ n+1) (hn : n+1 ≤ Fintype.card F)
    (hk : (2*Fintype.card F+1)*Fintype.card F^(n-1) < k)
    (hu : k ≤ (Fintype.card F)^(n+1)) :
    ∃ (a : (Fin (n+1) → F) ⊕ (Fin (n+1) → F)) (w : (wengerGraph n F).Walk a a),
      w.IsCycle ∧ w.length = 2*k := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨ι,d,m,hm,hd,num,tours⟩ := wenger_hamming_cell_tours F 5 (by decide) n hb hn
  obtain ⟨j,hj,size,lo,up⟩ :=
    WGFivAssembly.size (Fintype.card F) n d m k hq hb hm hd num hk hu
  obtain ⟨s,cl,sep,links⟩ := tours j hj
  exact WGFivAssembly.join F ι n (m*5^j) k size lo up s cl sep links
