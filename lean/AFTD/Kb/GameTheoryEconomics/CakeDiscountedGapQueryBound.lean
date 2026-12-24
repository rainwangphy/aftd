import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CakeGapCorrect
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveQueryBound
import AFTD.Kb.GameTheoryEconomics.CakeSecretiveQueryCertificate
import AFTD.Kb.GameTheoryEconomics.BoundedEnvyFreeTwoIntervalsThree
import AFTD.Kb.GameTheoryEconomics.RwCakeProtocol
import AFTD.Kb.GameTheoryEconomics.RwCakeQueriesLe
import AFTD.Kb.GameTheoryEconomics.CakePieceValue
import AFTD.Kb.GameTheoryEconomics.IsCakeProfile
import AFTD.Kb.GameTheoryEconomics.Profile

/-!
# cake_discounted_gap_query_bound

Topic: fair_division   Node: 09ac2fbcdddc

Provenance: helper lemma. OP-4191, IN-2663, session 6. Experiments 76259, 76264. Compare Theorem 5 in https://arxiv.org/abs/1811.10859 on approximation with fragmented shares and https://arxiv.org/abs/2311.02075 for four-agent connected approximation. Uses the exact real secretive partition step in cake_secretive_field_partition. No polynomial running time is claimed.

For natural n and positive natural m and any a in Fin n there exists one protocol p on n+1 agents with query bound n+1+(n+2*((n-1)*(m-1))). For every cake profile μ on n+1 agents, every real main-value matrix W and real nonnegative weights g, suppose W i j ≤ W i i for all i,j. Also suppose that for each i in Fin n whose successor's measure differs from that of a.succ, every j distinct from i.succ satisfies W i.succ j + g i.succ times (4/m) ≤ W i.succ i.succ. Then cake_gap_correct W g μ p holds.
-/

set_option maxHeartbeats 1400000
namespace CakeDiscount
open Finset TwoIntervals
open scoped Classical
noncomputable section

abbrev I (n : ℕ) := Fin (n+1)
variable {n m d : ℕ} {a : Fin n}

def tailRows (μ : Profile (n+1)) : Profile n := fun i => μ i.succ

def Space (a : Fin n) (m : ℕ) (μ : Profile (n+1)) (W : I n → I n → ℝ) (g : I n → ℝ) :=
  (∀ i, 0 ≤ g i) ∧ (∀ i j, W i j ≤ W i i) ∧
    ∀ i : Fin n, μ i.succ ≠ μ a.succ → ∀ j, j ≠ i.succ →
      W i.succ j + g i.succ * (4/(m:ℝ)) ≤ W i.succ i.succ

def Win (a : Fin n) (m d : ℕ) (P : Profile (n+1) → Prop) :=
  ∃ p, rw_cake_queries_le d p ∧
    ∀ μ, is_cake_profile μ → P μ → ∀ W g, Space a m μ W g → cake_gap_correct W g μ p

variable {P Q : Profile (n+1) → Prop}
lemma Win.sub (w : Win a m d P) (e : ∀ μ, Q μ → P μ) : Win a m d Q := by
  obtain ⟨p,b,h⟩ := w
  exact ⟨p,b,fun μ hm hq => h _ hm (e _ hq)⟩

lemma answers (S : Finset (I n)) (t : ℕ → ℝ)
    (finish : ∀ r : I n → ℝ, Win a m 0 (fun μ => P μ ∧
      ∀ j ∈ S, val μ 0 (t j,t (j.val+1)) = r j)) : Win a m S.card P := by
  classical
  induction S using Finset.induction_on generalizing P with
  | empty =>
    rw [card_empty]
    exact (finish fun _ => 0).sub (fun _ h => ⟨h,by simp⟩)
  | @insert j S hj ih =>
    have e (v : ℝ) : Win a m S.card (fun μ => P μ ∧ val μ 0 (t j,t (j.val+1)) = v) := by
      apply ih
      intro r
      apply (finish (Function.update r j v)).sub
      rintro μ ⟨⟨h,e⟩,g⟩
      refine ⟨h,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|h'
      · rw [Function.update_self,e]
      rw [Function.update_of_ne (show i ≠ j by rintro rfl; exact hj h')]
      exact g _ h'
    unfold Win at e
    choose q b w using e
    rw [card_insert_of_notMem hj]
    exact ⟨.eval 0 (t j) (t (j.val+1)) q,b,fun μ hm h W g u => w _ μ hm ⟨h,rfl⟩ W g u⟩

lemma promote {s : I n} {f : Fin n → I n} (hf : Function.Injective f)
    (b : ∀ i, f i ≠ s) : ∃ e : I n ≃ I n, e 0 = s ∧ ∀ i, e i.succ = f i := by
  let u : I n → I n := Fin.cases s f
  have z : u 0 = s := by simp [u]
  have t (i : Fin n) : u i.succ = f i := by simp [u]
  have inj : Function.Injective u := by
    intro x y h
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ j => rw [z,t] at h; exact (b _ h.symm).elim
    | succ i =>
      cases y using Fin.cases with
      | zero => rw [z,t] at h; exact (b _ h).elim
      | succ j => rw [t,t] at h; exact congrArg Fin.succ (hf h)
  exact ⟨Equiv.ofBijective u (Finite.injective_iff_bijective.mp inj),z,t⟩

lemma paid (μ : Profile (n+1)) (t : ℕ → ℝ) (e : I n ≃ I n) (i j : I n) :
    cake_piece_value μ (n+1) t e.symm i j =
    val μ i (t (e j),t ((e j).val+1)) := by
  unfold cake_piece_value TwoIntervals.val
  simp [e.symm_apply_eq]

lemma leaf {k : ℕ} {t : ℕ → ℝ} {o : Fin k → Fin n} {R : Profile n → Prop}
    (h : cake_secretive_query_certificate a m (.leaf k t o) R) :
    Win a m (n+1) (fun μ => R (tailRows μ)) := by
  classical
  rw [cake_secretive_query_certificate] at h
  have e : (univ : Finset (I n)).card = n+1 := by simp [I]
  suffices Win a m (univ : Finset (I n)).card (fun μ => R (tailRows μ)) by rwa [e] at this
  apply answers _ t
  intro r
  obtain ⟨s,_,best⟩ := univ.exists_max_image r univ_nonempty
  obtain ⟨f,good⟩ := h s
  by_cases live : ∃ μ, is_cake_profile μ ∧ R (tailRows μ)
  case neg =>
    exact ⟨.leaf 0 t (fun _ => 0),by simp [rw_cake_queries_le],
      fun μ hm p => (live ⟨μ,hm,p.1⟩).elim⟩
  obtain ⟨μ,hm,q⟩ := live
  obtain ⟨_,_,_,_,hf,b,_⟩ := good (tailRows μ) (fun i => hm i.succ) q
  obtain ⟨E,E0,Es⟩ := promote hf b
  refine ⟨.leaf (n+1) t E.symm,by simp [rw_cake_queries_le],?_⟩
  rintro ν hv ⟨q,ans⟩ W g ⟨nn,dom,slack⟩
  obtain ⟨_,tz,to',mon,_,_,ef⟩ := good (tailRows ν) (fun i => hv i.succ) q
  rw [cake_gap_correct]
  refine ⟨rfl,E.symm.bijective,tz,to',mon,fun i j => ?_⟩
  rw [paid,paid]
  cases i using Fin.cases with
  | zero =>
    rw [E0,ans _ (mem_univ _),ans _ (mem_univ _)]
    exact add_le_add (dom _ _) (mul_le_mul_of_nonneg_left (best _ (mem_univ _)) (nn _))
  | succ i =>
    by_cases ne : j=i.succ
    · rw [ne]
    rw [Es]
    obtain ⟨weak,strong⟩ := ef i (E j)
    by_cases id : ν i.succ = ν a.succ
    · exact add_le_add (dom _ _) (mul_le_mul_of_nonneg_left (strong id) (nn _))
    have le : val ν i.succ (t (E j),t ((E j).val+1)) ≤
        val ν i.succ (t (f i),t ((f i).val+1)) + 4/(m:ℝ) := weak
    have s := mul_le_mul_of_nonneg_left le (nn i.succ)
    rw [mul_add] at s
    linarith only [s,slack i id j ne]

lemma lift (p : RwCakeProtocol n) (b : rw_cake_queries_le d p) {R : Profile n → Prop}
    (h : cake_secretive_query_certificate a m p R) :
    Win a m (n+1+d) (fun μ => R (tailRows μ)) := by
  classical
  induction p generalizing R d with
  | leaf k t o =>
    obtain ⟨p,hp,w⟩ := leaf h
    have mono (q : RwCakeProtocol (n+1)) (i j : ℕ) (e : i ≤ j) (q1 : rw_cake_queries_le i q) :
        rw_cake_queries_le j q := by
      induction q generalizing i j with
      | leaf => simp [rw_cake_queries_le]
      | eval _ _ _ _ ih | cut _ _ _ _ ih =>
        cases i <;> cases j <;> simp only [rw_cake_queries_le] at q1 ⊢
        · omega
        exact fun r => ih r _ _ (by omega) (q1 r)
    exact ⟨p,mono _ _ _ (by omega) hp,w⟩
  | eval i x y next ih =>
    cases d with
    | zero => exact (show False from b).elim
    | succ d =>
      rw [cake_secretive_query_certificate] at h
      have u (r) := ih r (b r) (h r)
      unfold Win at u
      choose q hq w using u
      exact ⟨.eval i.succ x y q,hq,fun μ hm r => w _ μ hm ⟨r,rfl⟩⟩
  | cut i x v next ih =>
    cases d with
    | zero => exact (show False from b).elim
    | succ d =>
      rw [cake_secretive_query_certificate] at h
      have u (y) := ih (some y) (b (some y)) (h.1 y)
      unfold Win at u
      choose q hq w using u
      obtain ⟨p,hp,e⟩ := ih none (b none) h.2
      refine ⟨.cut i.succ x v (fun opt => Option.elim opt p q),?_,?_⟩
      · intro opt
        cases opt with
        | none => exact hp
        | some y => exact hq y
      intro μ hm r W g ok
      rw [cake_gap_correct]
      exact ⟨fun y l o v' => w y μ hm ⟨r,l,o,v'⟩ W g ok,
        fun none => e μ hm ⟨r,none⟩ W g ok⟩

end
end CakeDiscount

theorem cake_discounted_gap_query_bound {n m : ℕ} (a : Fin n) (hm : 0 < m) :
    ∃ p : RwCakeProtocol (n+1), rw_cake_queries_le (n+1+(n+2*((n-1)*(m-1)))) p ∧
      ∀ μ, is_cake_profile μ → ∀ (W : Fin (n+1) → Fin (n+1) → ℝ) (g : Fin (n+1) → ℝ),
        (∀ i, 0 ≤ g i) → (∀ i j, W i j ≤ W i i) →
        (∀ i : Fin n, μ i.succ ≠ μ a.succ → ∀ j, j ≠ i.succ →
          W i.succ j + g i.succ * (4/(m:ℝ)) ≤ W i.succ i.succ) →
        cake_gap_correct W g μ p := by
  obtain ⟨p,b,h⟩ := cake_secretive_query_bound a hm
  obtain ⟨q,c,w⟩ := CakeDiscount.lift p b h
  exact ⟨q,c,fun μ hm W g nn le e => w μ hm trivial W g ⟨nn,le,e⟩⟩
