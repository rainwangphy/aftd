import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013LateMarkerReduction
import AFTD.Kb.Tcs.Op3013ShortTailReduction
import AFTD.Kb.Tcs.Op3013LinearMiddleTailCover
import AFTD.Kb.Tcs.Op3013AnchoredTailAgreement
import AFTD.Kb.Tcs.Op3013EarlyMarkerCover
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013TwoScaleResidual
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013FiniteProgressModel
import AFTD.Kb.Tcs.Op3013ProgressSafetyCover
import AFTD.Kb.Tcs.Op3013ProgressCompositeObstructions
import AFTD.Kb.Tcs.Op3013FullPathLongTailCover
import AFTD.Kb.Tcs.Op3013TwoPassGate
import AFTD.Kb.Tcs.Op3013TowerMarkerReduction
import AFTD.Kb.Tcs.Op3013ExactMissingMarkerCover
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_3013_linear_fractional_width

Topic: automata   Node: 68c986aada57

Provenance: original. Related work: OP-3013, arXiv:2612.05989, Theorem 4.1 and §5. Fractional relaxation of intersection width. Uses the progress, alternating-gate and late-marker reductions in this library. IN-3219, fractional.md, experiment 86967.

There is an absolute positive integer A such that every composite finite language L of index N over a finite alphabet admits a finite family of regular superlanguages of strictly smaller index with nonnegative rational weights of sum at most A N. Each word outside L is rejected by family members of total weight at least one.
-/

namespace GateWidth.Fraction

variable {α : Type}

noncomputable def loss (w : List α) (K : Language α) (a : ℚ) : ℚ := by
  classical
  exact if w ∈ K then 0 else a

lemma loss_nonneg (w : List α) (K : Language α) {a : ℚ} (ha : 0 ≤ a) :
    0 ≤ loss w K a := by
  classical
  by_cases h : w ∈ K <;> simp [loss, h, ha]

def Mass (good : Language α → Prop) (C : ℕ) (P : List α → Prop) : Prop :=
  ∃ ι : Type, ∃ _ : Fintype ι, ∃ K : ι → Language α, ∃ a : ι → ℚ,
    (∀ i, good (K i)) ∧ (∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ (C : ℚ) ∧
      ∀ w, ¬P w → 1 ≤ ∑ i, loss w (K i) (a i)

namespace Mass

variable {good good' : Language α → Prop} {C C' : ℕ} {P Q : List α → Prop}

lemma mono (h : Mass good C P) (bound : C ≤ C') (imp : ∀ w, P w → Q w) :
    Mass good C' Q := by
  obtain ⟨ι, fi, K, a, g, pos, cost, cover⟩ := h
  exact ⟨ι, fi, K, a, g, pos, cost.trans (by exact_mod_cast bound),
    fun w hw => cover w (fun p => hw (imp w p))⟩

lemma weaken (h : Mass good C P) (hg : ∀ K, good K → good' K) :
    Mass good' C P := by
  obtain ⟨ι, fi, K, a, g, pos, cost, cover⟩ := h
  exact ⟨ι, fi, K, a, fun i => hg _ (g i), pos, cost, cover⟩

lemma integral {S : Finset (Language α)} (hc : S.card ≤ C) (hG : ∀ K ∈ S, good K)
    (force : ∀ w, (∀ K ∈ S, w ∈ K) → P w) : Mass good C P := by
  classical
  refine ⟨↥S, inferInstance, fun K => K.val, fun _ => 1, fun K => hG _ K.property,
    fun _ => zero_le_one, ?_, ?_⟩
  · simpa using (show (S.card : ℚ) ≤ (C : ℚ) by exact_mod_cast hc)
  intro w hw
  have hx : ¬∀ K ∈ S, w ∈ K := fun hh => hw (force w hh)
  push Not at hx
  obtain ⟨K, mem, miss⟩ := hx
  have lb := Finset.single_le_sum
    (f := fun i : ↥S => loss w i.val 1)
    (fun i _ => loss_nonneg w i.val zero_le_one)
    (Finset.mem_univ (⟨K, mem⟩ : ↥S))
  simpa only [loss, if_neg miss] using lb

lemma pure (p : ∀ w, P w) : Mass good C P :=
  integral (S := ∅) (by simp) (by simp) fun w _ => p w

lemma joint (h : Mass good C P) (k : Mass good C' Q) :
    Mass good (C+C') (fun w => P w ∧ Q w) := by
  classical
  obtain ⟨ι, fi, K, a, g, pos, cost, cover⟩ := h
  obtain ⟨κ, fj, L, b, g', pos', cost', cover'⟩ := k
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim K L, Sum.elim a b, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact g i
    · exact g' j
  · rintro (i|j)
    · exact pos i
    · exact pos' j
  · rw [Fintype.sum_sum_type, Nat.cast_add]
    exact add_le_add cost cost'
  intro w hw
  rw [Fintype.sum_sum_type]
  by_cases hp : P w
  · exact le_add_of_nonneg_of_le (Finset.sum_nonneg fun i _ => loss_nonneg w (K i) (pos i))
      (cover' w (fun hq => hw ⟨hp, hq⟩))
  · exact le_add_of_le_of_nonneg (cover w hp)
      (Finset.sum_nonneg fun j _ => loss_nonneg w (L j) (pos' j))

lemma ofForces {f : ℕ → α → ℕ} {n d : ℕ} (h : Forces f n d C P) :
    Mass (admissible f n d) C P := by
  obtain ⟨S, hc, hG, force⟩ := h
  exact integral hc hG force

end Mass

end GateWidth.Fraction

namespace GateWidth.Fraction

lemma batch {α ι : Type} [Fintype ι] {f : ℕ → α → ℕ} {n d : ℕ}
    (E B C : ℕ) (Q : ι → List α → Prop) (P : List α → Prop) (ep : 0 < E)
    (cost : Fintype.card ι * B ≤ C * E)
    (tests : ∀ i, Forces f n d B (Q i))
    (hits : ∀ w, ¬ P w → ∃ z : Fin E → ι, Function.Injective z ∧ ∀ i, ¬ Q (z i) w) :
    Mass (admissible f n d) C P := by
  classical
  choose S c a t using tests
  let I := Σ i : ι, ↥(S i)
  let K : I → Language α := fun j => j.2.val
  have card : Fintype.card I ≤ C * E := by
    calc
      Fintype.card I = ∑ i, (S i).card := by simp [I, Fintype.card_sigma]
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum (fun i _ => c i)
      _ ≤ C * E := by simpa using cost
  have pe : (0 : ℚ) < E := by exact_mod_cast ep
  have nn : (0 : ℚ) ≤ 1 / E := by positivity
  refine ⟨I, inferInstance, K, (fun _ => (1 : ℚ) / E), ?_, (fun _ => nn), ?_, ?_⟩
  · exact fun j => a j.1 j.2.val j.2.property
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_div_assoc, mul_one, div_le_iff₀ pe]
    exact_mod_cast card
  intro w bad
  obtain ⟨z, inj, hz⟩ := hits w bad
  have miss (i : Fin E) : ∃ k ∈ S (z i), w ∉ k := by
    by_contra! all
    exact hz i (t (z i) w all)
  choose L mem no using miss
  let pick : Fin E → I := fun i => ⟨z i, ⟨L i, mem i⟩⟩
  have inject : Function.Injective pick := by
    intro i j eq
    exact inj (congrArg (fun u : I => u.1) eq)
  let pay : I → ℚ := fun j => loss w (K j) (1 / E)
  have point (i : Fin E) : pay (pick i) = (1 : ℚ) / E := by
    change loss w (L i) (1 / E) = (1 : ℚ) / E
    simp [loss, no i]
  have pos (j : I) : 0 ≤ pay j := by
    unfold pay loss
    split
    · exact le_rfl
    · exact nn
  change 1 ≤ ∑ j, pay j
  calc
    (1 : ℚ) = ∑ _i : Fin E, (1 : ℚ) / E := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact (mul_div_cancel₀ (1 : ℚ) pe.ne').symm
    _ = ∑ i : Fin E, pay (pick i) := Finset.sum_congr rfl (fun i _ => (point i).symm)
    _ = ∑ j ∈ Finset.univ.image pick, pay j := (Finset.sum_image inject.injOn).symm
    _ ≤ ∑ j, pay j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pos j)

end GateWidth.Fraction

namespace GateWidth.Fraction
open Anchor
variable {α : Type} {f : ℕ → α → ℕ} {t : α → ℕ} {F : α → Prop}
  {n d e r D E : ℕ} {w : List α}
set_option maxHeartbeats 1800000

def pol (F : α → Prop) (c : Fin 2) : α → Prop :=
  if c.val = 0 then F else fun z => ¬ F z

abbrev Pair (E : ℕ) := Fin (3*E+1) × Fin 2 × Fin (E+1)

def column (f : ℕ → α → ℕ) (F : α → Prop) (n d J a : ℕ) (w : List α) :=
  let plan := fun δ b => Plan.mk f (fun _ => True) F n d (d+1) J δ b
  tested (plan 0 3) w ∧ tested (plan (n-J) 2) w ∧
    ∀ k < 2, ∀ b < 2, tested (plan (a+k) b) w

def checks (f : ℕ → α → ℕ) (F : α → Prop) (n d : ℕ) (i : Pair E) :=
  column f (pol F i.2.1) n d (n-i.1.val) i.2.2.val

lemma price (f : ℕ → α → ℕ) (F : α → Prop) (n d J a : ℕ) :
    Forces f n d 6 (column f F n d J a) := by
  let g := fun δ b => Plan.mk f (fun _ => True) F n d (d+1) J δ b
  have r := Forces.ranged 2 (2*1) (fun k w => ∀ b < 2, tested (g (a+k) b) w)
    (fun k _ => Forces.ranged 2 1 (fun b => tested (g (a+k) b))
      (fun b _ => test (g (a+k) b)))
  exact (test (g 0 3)).joint ((test (g (n-J) 2)).joint r)

def pass (f : ℕ → α → ℕ) (F : α → Prop) (n d E : ℕ) (w : List α) :=
  ∀ J, n ≤ J+3*E → J < n → ∀ c : Fin 2, ∃ a, column f (pol F c) n d J a w

lemma first_eq {F : α → Prop} {j p q : ℕ} (a : First w F j p) (b : First w F j q) :
    p=q := by
  rcases lt_trichotomy p q with h|h|h
  · exact False.elim (b.prior p a.lt a.le h a.hit)
  · exact h
  exact False.elim (a.prior q b.lt b.le h b.hit)

lemma opposite (ready : Ready f t w n d e r D) (rd : r < d)
    (room : d+2+4*E ≤ n) (small : e ≤ E)
    (hw : n+D < w.length) (hit : F w[n+D])
    (hu : n+e < w.length) (miss : ¬F w[n+e])
    (all : pass f F n d E w) (z : ℕ) (zz : z < n-E) :
    ∃ (c : Fin 2) (u : ℕ), z < u ∧ u < n+e ∧ First w (pol F c) z u := by
  have len := ready.len
  have eqn := ready.eqn
  have hf := ready.hf
  have wz : z < w.length := by omega
  by_cases same : F w[z]
  · obtain ⟨u,ut,l⟩ := find_first w (fun x => ¬ F x) z (n+e) (by omega) hu miss
    have zu : z < u := by
      have := l.le
      by_contra! bad
      obtain rfl : z=u := by omega
      exact l.hit same
    rcases ut.lt_or_eq with good | last
    · exact ⟨1,u,zu,good,l⟩
    subst u
    let J := n-e
    have hJ : J+e=n := by unfold J; omega
    have F' (j : ℕ) (lo : J ≤ j) (hi : j < n+e) (hj : j < w.length) : F w[j] :=
      Classical.byContradiction fun h => l.prior j hj (by omega) hi h
    obtain ⟨a,ok⟩ := all J (by omega) (by omega) 0
    let g := Plan.mk f (fun _ => True) F n d (d+1) J (n-J) 2
    have val : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
    have init : First w (fun _ => True) (d+1) (d+1) :=
      ⟨le_rfl,by omega,trivial,by intros; omega⟩
    have now : First w F J J :=
      ⟨le_rfl,by omega,F' J le_rfl (by omega) (by omega),by intros; omega⟩
    have front := g.front val ready init (by dsimp [g]; omega) (by dsimp [g]; omega) now
    have slot : J+g.n-g.J=n := by dsimp [g]; omega
    exfalso
    exact g.cross val ready rd rfl now (by dsimp [g]; omega) (by omega)
      (by simpa only [slot] using F' n (by omega) (by omega) (by omega)) hu miss front (ok.2.1 val)
  obtain ⟨u,ut,l⟩ := find_first w F z (n+D) (by omega) hw hit
  refine ⟨0,u,?_,by omega,l⟩
  have := l.le
  by_contra! bad
  obtain rfl : z=u := by omega
  exact same l.hit

lemma direct {J p : ℕ} (ready : Ready f t w n d e r D) (rd : r < d)
    (low : d+1 < J) (high : J < n) (h : First w F J p) (target : p=J+e)
    {a : ℕ} (tests : column f F n d J a w) : False := by
  have len := ready.len
  have hf := ready.hf
  let g := Plan.mk f (fun _ => True) F n d (d+1) J 0 3
  have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  have run := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) h
  have out := g.one run h.lt
  rw [g.release ok _ _ h.hit, if_neg (by dsimp [g]; omega),target] at out
  exact g.coast ok ready rd out (by dsimp [g]; omega) (tests.1 ok)

lemma doubled {z J p u : ℕ} (ready : Ready f t w n d e r D) (rd : r < d)
    (low : d+1+e ≤ J) (high : J < n) (h : First w F J p) (l : First w F z u)
    (before : p < z) (after : z < u) (target : u=J+e) :
    ¬column f F n d J (z-p) w := by
  intro tests
  have len := ready.len
  have hf := ready.hf
  have jp := h.le
  let b := (p-J)%2
  let k := if (u-z)%2=b then 1 else 0
  have par : (u-(p+(z-p+k)))%2 ≠ b := by unfold k; split <;> omega
  have bk : b<2 := by unfold b; omega
  have kk : k<2 := by unfold k; split <;> omega
  let g := Plan.mk f (fun _ => True) F n d (d+1) J (z-p+k) b
  have ok : g.Ok := by constructor <;> dsimp [g] <;> first | exact hf | omega
  have init : First w (fun _ => True) (d+1) (d+1) :=
    ⟨le_rfl,by omega,trivial,by intros; omega⟩
  have front := g.front ok ready init (by dsimp [g]; omega) (by dsimp [g]; omega) h
  have second : First w F (p+g.δ) u :=
    ⟨by dsimp [g]; omega,l.lt,l.hit,
      fun j hj a m => l.prior j hj (by dsimp [g] at a; omega) m⟩
  exact g.two ok ready rd bk h second rfl par target front (tests.2.2 k kk b bk ok)

lemma many (ready : Ready f t w n d e r D) (rd : r < d)
    (room : d+2+4*E ≤ n) (small : e ≤ E)
    (hw : n+D < w.length) (hit : F w[n+D])
    (hu : n+e < w.length) (miss : ¬F w[n+e]) :
    ∃ z : Fin E → Pair E, Function.Injective z ∧ ∀ i, ¬checks f F n d (z i) w := by
  classical
  by_cases all : pass f F n d E w
  swap
  · unfold pass at all
    push Not at all
    obtain ⟨J,lo,hi,c,no⟩ := all
    let a : Fin (3*E+1) := ⟨n-J,by omega⟩
    refine ⟨fun i => (a,c,⟨i.val,by omega⟩),fun i j h => Fin.ext ?_,fun i => ?_⟩
    · exact congrArg (fun x : Pair E => x.2.2.val) h
    · change ¬column f (pol F c) n d (n-(n-J)) i.val w
      rw [show n-(n-J)=J by omega]
      exact no _
  have one (i : Fin E) :
      ∃ q : Pair E, ¬checks f F n d q w ∧
        ∃ p, First w (pol F q.2.1) (n-q.1.val) p ∧ p+q.2.2.val=n-2*E+i.val := by
    let z := n-2*E+i.val
    have lo : n ≤ z+2*E := by unfold z; omega
    obtain ⟨c,u,zu,uu,l⟩ := opposite ready rd room small hw hit hu miss all z
      (by unfold z; omega)
    let J := u-e
    have pos : J+e=u := by unfold J; omega
    have Jn : J < n := by omega
    have nJ : n ≤ J+3*E := by omega
    obtain ⟨p,pu,h⟩ := find_first w (pol F c) J u (by omega) l.lt l.hit
    have jp := h.le
    have pz : p < z := by
      by_contra! bad
      rcases pu.lt_or_eq with lt|same
      · exact l.prior p h.lt bad lt h.hit
      obtain ⟨_,tests⟩ := all J nJ Jn c
      exact direct ready rd (by omega) Jn h (by omega) tests
    let a : Fin (3*E+1) := ⟨n-J,by omega⟩
    let b : Fin (E+1) := ⟨z-p,by omega⟩
    have aeq : n-a.val=J := by dsimp [a]; omega
    refine ⟨(a,c,b),?_,p,?_,?_⟩
    · change ¬column f (pol F c) n d (n-a.val) (z-p) w
      rw [aeq]
      exact doubled ready rd (by omega) Jn h l pz zu pos.symm
    · change First w (pol F c) (n-a.val) p
      rwa [aeq]
    · change p+(z-p)=z
      omega
  choose q bad ident using one
  refine ⟨q,?_,bad⟩
  intro i j eq
  obtain ⟨p,h,hp⟩ := ident i
  obtain ⟨s,k,ks⟩ := ident j
  rw [eq] at h hp
  have := first_eq h k
  apply Fin.ext
  omega

def clean (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E : ℕ) (w : List α) :=
  ∀ e r D, Ready f t w n d e r D → r < d → e ≤ E →
    ∀ hw : n+D < w.length, F w[n+D] → ∀ hu : n+e < w.length, ¬F w[n+e] → False

lemma row (f : ℕ → α → ℕ) (t : α → ℕ) (F : α → Prop) (n d E : ℕ)
    (ep : 0 < E) (room : d+2+4*E ≤ n) :
    Mass (admissible f n d) (96*E) (clean f t F n d E) := by
  refine batch E 6 (96*E) (checks (E:=E) f F n d) _ ep ?_
    (fun i => price _ _ _ _ _ _) ?_
  · simp only [Pair,Fintype.card_prod,Fintype.card_fin]
    nlinarith
  intro w bad
  unfold clean at bad
  push Not at bad
  obtain ⟨e,r,D,ready,rd,small,hw,hit,hu,miss⟩ := bad
  exact many ready rd room small hw hit hu miss.1

end GateWidth.Fraction

namespace GateWidth.Fraction
variable {α : Type}

def Factor (L K : Language α) : Prop :=
  K.IsRegular ∧ myhill_nerode_index K < myhill_nerode_index L ∧ ∀ w ∈ L, w ∈ K

lemma internal {L : Language α} {n d C : ℕ} {f : ℕ → α → ℕ} {F : Set ℕ}
    (hi : myhill_nerode_index L = n+2) (hf : ∀ q a, q+1 ≤ f q a)
    (hF : ∀ i ∈ F, i ≤ n) (hn : n ∈ F)
    (hL : ∀ w, w ∈ L ↔ w.foldl f 0 ∈ F) (comp : is_composite_language L)
    (hd : d < n) (hr : d ∉ F)
    (small : ∀ t : α → ℕ, Mass (admissible f n d) C (Cycle.Narrow f t n d)) :
    Mass (Factor L) (342*n+1+C) (fun w => w ∈ L) := by
  classical
  obtain ⟨hs,_⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  obtain ⟨B,_,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
  have base : Mass (Factor L) (n+1) (fun w => ∀ K ∈ B, w ∈ K) := by
    refine Mass.integral hcard ?_ (fun _ h => h)
    intro K hk
    obtain ⟨reg,idx,acc⟩ := hB K hk
    exact ⟨reg,by omega,fun w hw => acc w ((hL w).mp hw)⟩
  have ex (a : α) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ f (t-1) a ≠ t ∧
      ∀ i, t ≤ i → i < n → f i a = i+1 := by
    let U := (Finset.range n).filter fun i => f i a ≠ i+1
    obtain ⟨i,hi,hs⟩ := hs a
    have hU : U.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hs⟩⟩
    let m := U.max' hU
    have hm : m ∈ U := Finset.max'_mem U hU
    obtain ⟨ht,hn⟩ := Finset.mem_filter.mp hm
    have := Finset.mem_range.mp ht
    refine ⟨m+1,by omega,by omega,by simpa using hn,?_⟩
    intro k hk hkn
    by_contra ne
    have : k ≤ m := Finset.le_max' U k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkn,ne⟩)
    omega
  choose t ht using ex
  have toFactor : ∀ K, admissible f n d K → Factor L K := by
    rintro K ⟨reg,idx,acc⟩
    refine ⟨reg,by omega,?_⟩
    intro w hw
    have hw' := (hL w).mp hw
    exact acc w (hF _ hw') (fun e => hr (e ▸ hw'))
  have rest := (Cycle.long_tail (op_3013_two_pass_gate f t n d hf) hf hd).joint
    ((no_cut f t n d hd hf).joint (large_label f t n d hd))
  have data := ((small t).joint (Mass.ofForces rest)).weaken toFactor
  refine (base.joint data).mono (by omega) ?_
  rintro w ⟨hp,short,long,zero,top⟩
  by_contra hw
  obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
  obtain ⟨e,r,D,h,cut⟩ := prepare f t n d hd hf ht w hl ho
  by_cases h0 : D = 0
  · subst D
    exact zero e r h
  obtain ⟨hw',rt⟩ := cut.resolve_left h0
  have td := top e r D h hw'
  rcases lt_or_ge (d-r) (n-(d+1)) with a|a
  · exact short e r D h ho (by omega) hw' rt td.le a
  exact long e r D h ho (by omega) hw' rt td.le a

lemma lift
    (C : ℕ) (small : ∀ {α : Type} [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ),
      d < n → (∀ q a, q+1 ≤ f q a) →
        Mass (admissible f n d) (C*n) (Cycle.Narrow f t n d)) :
    ∃ A : ℕ, 0 < A ∧ ∀ {α : Type} [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      Mass (Factor L) (A * myhill_nerode_index L) (fun w => w ∈ L) := by
  refine ⟨343+C, by omega, ?_⟩
  intro α _ L fin comp
  classical
  obtain ⟨n,f,F,hi,hf,hF,hn,hL⟩ := op_3013_finite_progress_model L fin comp
  obtain ⟨_,hc⟩ := op_3013_progress_composite_obstructions L f F n hL hf hn hF hi comp
  rw [hi]
  by_cases safe : ∀ i < n, i ∈ F
  · obtain ⟨B,_,hcard,hB,hbad⟩ := op_3013_progress_base_cover f n F hf hn hF
    obtain ⟨i,hni,cut⟩ := hc safe
    obtain ⟨G,hg,hG,hr⟩ := op_3013_progress_safety_cover f n i hf hni cut
    have base : Mass (Factor L) (n+1) (fun w => ∀ K ∈ B, w ∈ K) := by
      refine Mass.integral hcard ?_ (fun _ h => h)
      intro K hk
      obtain ⟨reg,idx,acc⟩ := hB K hk
      exact ⟨reg,by omega,fun w hw => acc w ((hL w).mp hw)⟩
    have extra : Mass (Factor L) n (fun w => ∀ K ∈ G, w ∈ K) := by
      refine Mass.integral hg ?_ (fun _ h => h)
      intro K hk
      obtain ⟨reg,idx,acc⟩ := hG K hk
      exact ⟨reg,by omega,fun w hw => acc w (hF _ ((hL w).mp hw))⟩
    refine (base.joint extra).mono ?_ ?_
    · rw [Nat.add_mul]; omega
    rintro w ⟨hp,hq⟩
    by_contra hw
    obtain ⟨hl,ho⟩ := hbad w (mt (hL w).mpr hw) hp
    obtain ⟨K,hK,miss⟩ := hr w hl fun p h hpn => ho p p h hpn le_rfl (by omega)
    exact miss (hq K hK)
  push Not at safe
  obtain ⟨d,hd,hr⟩ := safe
  refine (internal hi hf hF hn hL comp hd hr (C:=C*n)
    (fun t => small f t n d hd hf)).mono ?_ (fun _ h => h)
  rw [Nat.add_mul,Nat.mul_add C]
  omega

end GateWidth.Fraction

namespace GateWidth.Fraction
open Tower
variable {α : Type}
set_option maxHeartbeats 2000000

lemma budget {good : Language α → Prop} (k : ℕ) (C : ℕ → ℕ) (P : ℕ → List α → Prop)
    (each : ∀ i < k, Mass good (C i) (P i)) :
    Mass good (∑ i ∈ Finset.range k, C i) (fun w => ∀ i < k, P i w) := by
  induction k with
  | zero => exact Mass.pure fun w i h => False.elim (by omega)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    refine ((ih fun i h => each i (by omega)).joint (each k (by omega))).mono le_rfl ?_
    rintro w ⟨prev,last⟩ i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
    · exact prev i h
    exact last

lemma lateMass (f : ℕ → α → ℕ) (t : α → ℕ) (n d : ℕ) (hd : d < n) :
    Mass (admissible f n d) (100000*n)
      (fun w => Cycle.Test f t n d (fun e r _ => r < d ∧ late t w n d e r) w) := by
  let M := n-(d+1)
  let m := Nat.log 2 M
  let P := fun v w => 128 ≤ v → 8*v < m →
    clean f t (mark t d (base m v)) n d (16*cap m v) w
  have mn : d+1+M=n := by unfold M; omega
  have low : 2^m ≤ n := by
    by_cases h : M=0
    · have z : m=0 := by simp [m,h]
      rw [z,pow_zero]
      omega
    exact (Nat.pow_log_le_self 2 h).trans (by omega)
  have each (v : ℕ) (_ : v < m+1) :
      Mass (admissible f n d) (1536*Packed.fee m v) (P v) := by
    by_cases yes : 128 ≤ v ∧ 8*v < m
    swap
    · exact Mass.pure fun _ a b => False.elim (yes ⟨a,b⟩)
    obtain ⟨vh,vm⟩ := yes
    have nz : M≠0 := by
      intro h
      have : m=0 := by simp [m,h]
      omega
    have lt : 128*cap m v ≤ M := by
      unfold cap
      rw [show (128:ℕ)=2^7 by decide, ← pow_add]
      exact (Nat.pow_le_pow_right Nat.zero_lt_two (show 7+(m-2*v) ≤ m by omega)).trans
        (Nat.pow_log_le_self 2 nz)
    have ep : 0 < cap m v := Nat.two_pow_pos _
    have cost : cap m v ≤ Packed.fee m v :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    exact (row f t (mark t d (base m v)) n d (16*cap m v) (by omega)
      (by omega)).mono (by omega) (fun _ h _ _ => h)
  refine (budget (m+1) (fun v => 1536*Packed.fee m v) P each).mono ?_ ?_
  · rw [←Finset.mul_sum]
    have := Packed.sum_fee m
    omega
  rintro w checks e r D ready _ _ hw rt td ⟨rd,_,_,v,hv,hi,sz,_,top,miss,_⟩
  change 8*v < m-Nat.log 2 (d-r) at hi
  change d-r < base m v at sz
  have len := ready.len
  exact checks v (by omega) hv (by omega) e r D ready rd top.le hw
    ⟨by omega,td⟩ (by omega) (miss (by omega))

end GateWidth.Fraction

open GateWidth GateWidth.Fraction in
theorem op_3013_linear_fractional_width :
    ∃ A : ℕ, 0 < A ∧ ∀ {α : Type} [Finite α] (L : Language α),
      (L : Set (List α)).Finite → is_composite_language L →
      Mass (Factor L) (A * myhill_nerode_index L) (fun w => w ∈ L) := by
  obtain ⟨K,_,middle⟩ := op_3013_linear_middle_tail_cover
  apply GateWidth.Fraction.lift (K+100000000000000000000000000993000)
  intro α _ f t n d hd hf
  have rest := ((middle f t n d hd hf).joint (op_3013_early_marker_cover f t n d hd hf)).joint
    (op_3013_late_marker_reduction f t n d hd hf)
  refine ((Mass.ofForces rest).joint (lateMass f t n d hd)).mono ?_ ?_
  · rw [Nat.add_mul]
    omega
  rintro w ⟨⟨⟨mid,easy⟩,reduce⟩,last⟩ e r D ready prep pos hw rt td short
  rcases le_or_gt (n-(d+1)) (4*(d-r)) with large|small
  · exact mid e r D ready prep pos hw rt td ⟨short,large⟩
  by_cases yes : Share.covered t n d w e r
  · exact easy e r D ready prep pos hw rt td yes
  obtain ⟨lt,late⟩ := reduce e r D ready pos hw rt td small yes
  exact last e r D ready prep pos hw rt td ⟨lt.trans_le td,late⟩
