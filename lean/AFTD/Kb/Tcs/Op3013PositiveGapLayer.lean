import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.Op3013ReflectionDelayCover
import AFTD.Kb.Tcs.Op3013WindowWidth

/-!
# op_3013_positive_gap_layer

Topic: automata   Node: eb352dbcad89

Provenance: helper lemma. Conjectural bottleneck lemma for OP-3013, arXiv:2612.05989 Section 5. One positive gap layer in the grid and reflection argument.

There is an absolute positive natural C such that for every finite alphabet, advancing counter f, states d<n and positive m, with t the one-based last missed step before n of each letter, there are at most C n times the cube of the binary digit count of n regular factors of index at most n+1 containing all words ending at or below n outside d. They jointly exclude the following layer of words. There are natural e,r,D with length n+e+1, r at most d, e+r=d+D and D positive. The first d steps are unit. At zero-based position p, the label t exceeds p+1 or satisfies t+e+1 at most p. After n+D every position i has label at most d+i minus the word length in integer arithmetic. At n+D the label T is below d and the gap T−r lies in the half-open interval from m to 2m.
-/

theorem op_3013_positive_gap_layer :
    ∃ C : ℕ, 0 < C ∧ ∀ (α : Type) [Finite α] (f : ℕ → α → ℕ) (t : α → ℕ)
      (n d m : ℕ), d < n → 0 < m → (∀ q a, q+1 ≤ f q a) →
      (∀ a, 1 ≤ t a ∧ t a ≤ n ∧ f (t a-1) a ≠ t a ∧
        ∀ i, t a ≤ i → i < n → f i a = i+1) →
      ∃ S : Finset (Language α), S.card ≤ C*n*(Nat.log 2 n+1)^3 ∧
        (∀ K ∈ S, K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧
          ∀ w : List α, w.foldl f 0 ≤ n → w.foldl f 0 ≠ d → w ∈ K) ∧
        ∀ w : List α, ∀ e r D : ℕ, GateWidth.Ready f t w n d e r D →
          0 < D → ∀ hw : n+D < w.length, t w[n+D] < d →
          r+m ≤ t w[n+D] → t w[n+D] < r+2*m → ∃ K ∈ S, w ∉ K := by
  refine ⟨100004930, by decide, ?_⟩
  intro α _ f t n d m hd _ hf _
  obtain ⟨S,card,ok,hit⟩ := GateWidth.wlang_all f t n d hd hf
  exact ⟨S,card,ok,fun w e r D h _ hw _ lo _ => hit w e r D h (Or.inr ⟨hw,by omega⟩)⟩
