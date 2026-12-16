import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440PinnedTourLayout
import AFTD.Kb.Tcs.Op3440MixedPermutationCost
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F

/-!
# op3440_equal_tour_contacts

Topic: graphs   Node: 377fe182951f

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1. Parity argument for clean links between tracks of complementary maximum tours, for op3440_detour_cummerbund_common_vertices.

Let p bound simple path lengths and c at least two bound simple cycle lengths. Represent the sites of a pinned pair by disjoint vertex sets, each containing paths between its incident contacts. Realize each track by a path whose interior uses its own private set disjoint from all site sets. At most one track may instead use disjoint free tails with charge equal to their total length plus c minus p. Other tracks are charged their lengths. If charges sum to at least twice c then for every pinned pair the two incidences of each color at each site have identical contacts.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Shade
open SimpleGraph SimpleGraph.Walk Finset Reprice
variable {V E W : Type*} {G : SimpleGraph W} {x y z : W}
    {I : V → Finset E} {p c : ℕ}

structure Pieces (G : SimpleGraph W) (p c : ℕ) (I : V → Finset E) (tip : V → E → W)
    (room : V → Set W) (body : E → Set W) (cut : E → Prop) (cost : E → ℤ) : Prop where
  rooms : ∀ a b, a ≠ b → Disjoint (room a) (room b)
  bodies : ∀ a b, a ≠ b → Disjoint (body a) (body b)
  sep : ∀ a b, Disjoint (room a) (body b)
  gate : ∀ a e, e ∈ I a → tip a e ∈ room a
  connect : ∀ a e f, e ∈ I a → f ∈ I a →
    ∃ q : G.Walk (tip a e) (tip a f), q.IsPath ∧ ∀ z ∈ q.support, z ∈ room a
  once : ∀ a b, cut a → cut b → a = b
  track : ∀ a b e, a ≠ b → e ∈ I a → e ∈ I b →
    Mixed G p c (tip a e) (tip b e) (body e) (cut e) (cost e)

lemma extend {D U : Set W} {cut : Prop} {m : ℤ}
    (h : Mixed G p c x y D cut m) (q : G.Walk y z) (hq : q.IsPath)
    (hu : ∀ v ∈ q.support, v ∈ U) (hs : Disjoint U D) (hx : x ∉ U) :
    Mixed G p c x z (D ∪ (U \ {z})) cut (m + q.length) := by
  have away (v) (hv : v ∈ q.support) : v ∉ D := Set.disjoint_left.mp hs (hu v hv)
  have out (v) (hv : v ∈ q.support) : v = z ∨ v ∈ D ∪ (U \ {z}) := by
    by_cases he : v = z
    · exact .inl he
    exact .inr (.inr ⟨hu _ hv,he⟩)
  have hY := out _ q.start_mem_support
  rcases h with ⟨P,hP,rfl,hD⟩|⟨hcut,u,v,L,R,hL,hR,hd,h1,h2,rfl⟩
  · have hj : (P.append q).IsPath := by
      apply OP3440.join hP hq
      intro v hv hv'
      rcases hD v hv with e|e|e
      · exact (hx (e ▸ hu v hv')).elim
      · exact e
      exact (away v hv' e).elim
    refine .inl ⟨_,hj,by simp,?_⟩
    intro v hv
    rcases (mem_support_append_iff _ _).mp hv with h|h
    · rcases hD _ h with h|rfl|h
      · exact .inl h
      · exact .inr hY
      exact .inr (.inr (.inl h))
    exact .inr (out _ h)
  have hj := OP3440.join hR hq (fun v hv hw => (h2 v hv).resolve_right (away v hw))
  refine .inr ⟨hcut,u,v,L,R.append q,hL,hj,?_,?_,?_,?_⟩
  · intro z hz hw
    rcases (mem_support_append_iff _ _).mp hw with h|h
    · exact hd hz h
    rcases h1 _ hz with e|e
    · exact hx (e ▸ hu _ h)
    exact away _ h e
  · exact fun _ hz => (h1 _ hz).imp_right Or.inl
  · intro w hw
    rcases (mem_support_append_iff _ _).mp hw with h|h
    · rcases h2 _ h with rfl|h
      · exact hY
      exact .inr (.inl h)
    exact out _ h
  rw [length_append,Nat.cast_add]
  omega

end OP3440.Shade

namespace OP3440.Shade
open SimpleGraph SimpleGraph.Walk Finset Reprice
variable {V E W : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {G : SimpleGraph W} {I : V → Finset E} {p c : ℕ} {n : ℕ}
  {tip : V → E → W} {room : V → Set W} {body : E → Set W} {cut : E → Prop} {cost : E → ℤ}
  {A : E → Bool} {d : Bool}
  {x : Fin (n+1) → V} {f : Fin (n+1) → E}

def united (I : V → Finset E) (A : E → Bool) (tip : V → E → W) (d : Bool) :=
  ∀ v, ∀ e ∈ I v, ∀ g ∈ I v, A e = d → A g = d → tip v e = tip v g

lemma unite (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (hc : ∀ v b, (atColor I A v b).card = 2) (h : Circuit I A d x f)
    (hu : ∀ i, tip (x (i+1)) (f i) = tip (x (i+1)) (f (i+1))) : united I A tip d := by
  intro v e he g hg hed hgd
  obtain ⟨i,rfl⟩ := h.covers e hed
  have ex : ∃ k, v = x (k+1) := by
    rcases (end_pair hI (h.start i) (h.last i) (h.ne i) v).mp he with rfl|rfl
    · exact ⟨i-1,by rw [sub_add_cancel]⟩
    exact ⟨i,rfl⟩
  obtain ⟨k,rfl⟩ := ex
  have hd : f k ≠ f (k+1) := h.each.ne (fun e => h.ne k (congrArg x e))
  have eq : atColor I A (x (k+1)) d = {f k,f (k+1)} := by
    symm
    apply eq_of_subset_of_card_le
    · rw [insert_subset_iff,singleton_subset_iff]
      exact ⟨mem_filter.mpr ⟨h.last k,h.color k⟩,mem_filter.mpr ⟨h.start _,h.color _⟩⟩
    rw [hc,card_pair hd]
  have common (a) (ha : a ∈ I (x (k+1))) (hd : A a = d) :
      tip (x (k+1)) a = tip (x (k+1)) (f (k+1)) := by
    have hz : a ∈ atColor I A (x (k+1)) d := mem_filter.mpr ⟨ha,hd⟩
    rw [eq,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact hu k
    rfl
  exact (common _ he hed).trans (common _ hg hgd).symm

lemma bound_color (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (ha : ∀ v b, (atColor I A v b).card = 2) (h : Circuit I A d x f)
    (hc : 2 ≤ c)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (H : Pieces G p c I tip room body cut cost) :
    (∑ e ∈ univ.filter (fun e => A e = d), cost e) ≤ c ∧
      ((∑ e ∈ univ.filter (fun e => A e = d), cost e) = c → united I A tip d) := by
  classical
  let z (i) := tip (x i) (f i)
  have hz (i) : z i ∈ room (x i) := H.gate _ _ (h.start i)
  have hinj : Function.Injective z := by
    intro i k he
    by_contra hn
    exact Set.disjoint_left.mp (H.rooms _ _ (h.distinct.ne hn)) (hz i) (he.symm ▸ hz k)
  choose q hq hsub using fun i => H.connect _ _ _ (h.last i) (h.start (i+1))
  let F i := body (f i) ∪ (room (x (i+1)) \ {z (i+1)})
  let m i : ℤ := cost (f i) + (q i).length
  have hm (i) : Mixed G p c (z i) (z (i+1)) (F i) (cut (f i)) (m i) :=
    extend (H.track _ _ _ (h.ne i) (h.start i) (h.last i)) (q i) (hq i) (hsub i)
      (H.sep _ _) (Set.disjoint_left.mp (H.rooms _ _ (h.ne i)) (hz i))
  have hF (i k) : z i ∉ F k := by
    rintro (hh|⟨hh,hne⟩)
    · exact Set.disjoint_left.mp (H.sep _ _) (hz i) hh
    have ne : i ≠ k+1 := fun eq => hne (congrArg z eq)
    exact Set.disjoint_left.mp (H.rooms _ _ (h.distinct.ne ne)) (hz i) hh
  have hD (i k) (hn : i ≠ k) : Disjoint (F i) (F k) := by
    apply Set.disjoint_left.mpr
    rintro w (h1|⟨h1,_⟩) (h2|⟨h2,_⟩)
    · exact Set.disjoint_left.mp (H.bodies _ _ (h.each.ne hn)) h1 h2
    · exact Set.disjoint_left.mp (H.sep _ _) h2 h1
    · exact Set.disjoint_left.mp (H.sep _ _) h1 h2
    have he : i+1 ≠ k+1 := fun e => hn (add_right_cancel e)
    exact Set.disjoint_left.mp (H.rooms _ _ (h.distinct.ne he)) h1 h2
  have hmax := op3440_mixed_permutation_cost hc hP hC z hinj F hF hD (fun i => cut (f i))
    (fun i k hi hk => h.each (H.once _ _ hi hk)) m hm
  have him : univ.filter (fun e => A e = d) = univ.image f := by
    ext e
    simpa using (show A e = d ↔ ∃ i, f i = e from ⟨h.covers _,by rintro ⟨i,rfl⟩; exact h.color i⟩)
  rw [him,sum_image h.each.injOn]
  unfold m at hmax
  rw [sum_add_distrib] at hmax
  have hn : 0 ≤ ∑ i, ((q i).length : ℤ) := by positivity
  refine ⟨by omega,fun he => unite hI ha h ?_⟩
  intro i
  have hh := single_le_sum (s := univ) (f := fun i => ((q i).length : ℤ))
    (fun _ _ => by positivity) (mem_univ i)
  exact eq_of_length_eq_zero (show (q i).length = 0 by omega)

end OP3440.Shade

open SimpleGraph Finset OP3440.Shade in
theorem op3440_equal_tour_contacts {V E W : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (I : V → Finset E)
    (hI : ∀ e, (univ.filter (fun v => e ∈ I v)).card = 2)
    (r : V) (pin : Bool → E) (hp : ∀ b, pin b ∈ I r)
    (A : E → Bool) (h : OP3440.Shade.pair I r pin A)
    (G : SimpleGraph W) (p c : ℕ) (hc : 2 ≤ c)
    (hP : ∀ a b, ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ p)
    (hC : ∀ a, ∀ Q : G.Walk a a, Q.IsCycle → Q.length ≤ c)
    (tip : V → E → W) (room : V → Set W) (body : E → Set W) (cut : E → Prop) (cost : E → ℤ)
    (H : Pieces G p c I tip room body cut cost) (ht : 2 * (c : ℤ) ≤ ∑ e, cost e) :
    ∀ v, ∀ e ∈ I v, ∀ f ∈ I v, A e = A f → tip v e = tip v f := by
  classical
  let total d := ∑ e ∈ univ.filter (fun e => A e = d), cost e
  have eq : total true + total false = ∑ e, cost e := by
    unfold total
    simpa using sum_filter_add_sum_filter_not (s := univ) (fun e => A e = true) cost
  have low (d) : total d ≤ c ∧ (total d = c → united I A tip d) := by
    obtain ⟨_,_,_,h0⟩ := op3440_pinned_tour_layout I hI r pin hp A h d
    exact bound_color hI h.1.2 h0 hc hP hC H
  have hh : ∀ d, total d = c := by
    have := (low true).1
    have := (low false).1
    intro d
    cases d <;> omega
  intro v e he f hf ha
  exact (low (A f)).2 (hh _) v e he f hf ha rfl
