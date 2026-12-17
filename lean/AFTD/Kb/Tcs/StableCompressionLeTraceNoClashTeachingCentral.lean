import AFTD.Prelude
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.ClassCardMulChooseLeOfNoClashTeaching
import AFTD.Kb.Tcs.StableCompressionOfClassCardLtTwoPow
import AFTD.Kb.Tcs.G

/-!
# stable_compression_le_trace_no_clash_teaching_central

Topic: learning   Node: 090721c99b2f

Provenance: helper lemma. OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. Lift the teaching map from the full projection and count incidences at support size 2p. Its cardinality bound is small enough for the existing stable rule construction by halving.

Let X be a finite domain of size n, H a class of binary functions on X, and p,k natural numbers. Assume 2p ≤ n and H has projected no-clash teaching with budget p. If C(n,p) times 2^(2p) is strictly less than 2^(k+1) times C(2p,p), then H has stable sample compression of size k. Projected no-clash teaching with budget p requires, for every coordinate subset separately, an assignment of at most p coordinates to each distinct projected word so that two words disagree on the union of their assignments. A stable learner of size k predicts a total binary function extending each sample consistent with some member of the class. Some subset of at most k labeled examples preserves this prediction under every deletion of other examples. The prediction may lie outside the class.
-/

open Finset

theorem stable_compression_of_no_clash_teaching_layer {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (T : (X → Bool) → Finset X) (p m k : ℕ)
    (hp : p ≤ m) (hm : m ≤ Fintype.card X) (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x)
    (hk : (Fintype.card X).choose p * 2 ^ m < 2 ^ (k+1) * m.choose p) :
    has_stable_sample_compression H k := by
  apply stable_compression_of_class_card_lt_two_pow
  exact lt_of_mul_lt_mul_right
    ((class_card_mul_choose_le_of_no_clash_teaching H T p m hp hm ht hn).trans_lt hk)
    (Nat.zero_le _)

open Finset

theorem stable_compression_le_trace_no_clash_teaching_central {X : Type*} [Fintype X]
    (H : Set (X → Bool)) (p k : ℕ) (hp : 2*p ≤ Fintype.card X)
    (ht : has_trace_no_clash_teaching H p)
    (hk : (Fintype.card X).choose p * 2 ^ (2*p) < 2 ^ (k+1) * (2*p).choose p) :
    has_stable_sample_compression H k := by
  classical
  obtain ⟨T,hT,hN⟩ := ht univ
  let r : (X → Bool) → (↥(univ : Finset X) → Bool) := fun h => (univ : Finset X).restrict h
  refine stable_compression_of_no_clash_teaching_layer H (fun h => (T (r h)).image Subtype.val)
    p (2*p) k (by omega) hp (fun h hh => card_image_le.trans (hT _ ⟨h, hh, rfl⟩)) ?_ hk
  intro g hg h hh hne
  have hr : r g ≠ r h := fun he => hne (funext fun x => congrFun he ⟨x, mem_univ x⟩)
  obtain ⟨x,hx,hd⟩ := hN _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩ hr
  exact ⟨x.val,hx.imp (mem_image_of_mem _) (mem_image_of_mem _),hd⟩
