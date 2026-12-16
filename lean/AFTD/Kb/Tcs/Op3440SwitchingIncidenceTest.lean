import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MatchingSupport
import AFTD.Kb.Tcs.Op3440DisjointLinkParity
import AFTD.Kb.Tcs.Op3440EqualTourContacts
import AFTD.Kb.Tcs.Op3440LinkSignatureExchange
import AFTD.Kb.Tcs.Op3440PinnedTourParity
import AFTD.Kb.Tcs.M

/-!
# op3440_switching_incidence_test

Topic: graphs   Node: c01fb6a0dc81

Provenance: helper lemma. Campaign for OP-3440, arXiv:2612.14683, Conjecture 1 and Section 2. Clean links between tracks of complementary tours for op3440_detour_cummerbund_common_vertices.

Take a nonempty finite set of pairs of distinct tracks with no track in two pairs, in the incidence model of op3440_matching_support. Assume recursive stability for as many steps as there are pairs. There is no Boolean coloring of the track ends satisfying the following conditions. At every site there are two incidences of each color. Tracks outside the chosen pairs keep one color, while both colors occur on each chosen track. For a fixed color, identify sites across each unchosen track of that color and across the two ends of that color of each chosen pair. Every binary labeling of sites respecting these identifications must be constant, for both colors.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Flag
open Finset Net Shade
variable {V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableEq L] {I : V → Finset E} {S : Finset L} {a b : L → E}
    {H : V → E → Bool} {i : L} {s : E → Bool → V}

def used (S : Finset L) (a b : L → E) (e : E) : Prop :=
  ∃ j ∈ S, e = a j ∨ e = b j

structure Choices (S : Finset L) (a b : L → E) : Prop where
  diff : ∀ i ∈ S, a i ≠ b i
  free : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint ({a i,b i} : Set E) {a j,b j}

structure Turn (I : V → Finset E) (S : Finset L) (a b : L → E) (H : V → E → Bool) : Prop where
  degree : ∀ v d, (atColor I (H v) v d).card = 2
  intact : ∀ e, ¬used S a b e → ∀ v w, e ∈ I v → e ∈ I w → H v e = H w e
  both : ∀ e, used S a b e → ∀ d, ∃ v, e ∈ I v ∧ H v e = d
  conn : ∀ (d : Bool) (Z : V → ZMod 2),
    (∀ e, ¬used S a b e → ∀ v w, e ∈ I v → e ∈ I w → H v e = d → Z v = Z w) →
    (∀ i ∈ S, ∀ v w, a i ∈ I v → b i ∈ I w → H v (a i) = d → H w (b i) = d → Z v = Z w) →
    ∀ v w, Z v = Z w

lemma total_zero (hI : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (A : E → Bool) (d : Bool) (B : E → ZMod 2) :
    (∑ v, ∑ e ∈ atColor I A v d, B e) = 0 := by
  have aux (v : V) : (∑ e ∈ atColor I A v d, B e) =
      ∑ e ∈ univ.filter (fun e => A e = d), if e ∈ I v then B e else 0 := by
    simp only [atColor,← sum_filter]
    congr 1
    ext e
    simp [and_comm]
  simp_rw [aux]
  rw [sum_comm]
  apply sum_eq_zero
  intro e _
  rw [← sum_filter,sum_const,hI e,two_nsmul,two_add]

lemma close_pair (hI : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (A : E → Bool) (ha : ∀ v d, (atColor I A v d).card = 2)
    (hc : ∀ (d : Bool) (Z : V → ZMod 2),
      (∀ e, ∀ v w, e ∈ I v → e ∈ I w → A e = d → Z v = Z w) → ∀ v w, Z v = Z w) :
    ∃ p, (∀ d, p d ∈ I r) ∧ OP3440.Shade.pair I r p A := by
  have get (v d) : ∃ e, e ∈ I v ∧ A e = d := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (atColor I A v d).card by rw [ha]; decide)
    exact ⟨e,mem_filter.mp he⟩
  choose p hp hp' using get
  refine ⟨p r,hp r,⟨hp' r,ha⟩,(kernel ..).mpr ?_⟩
  intro B hB
  rw [zero_eq] at hB
  have hz (v d) : (∑ e ∈ atColor I A v d, B e) = 0 := by
    by_cases h : v = r
    swap
    · exact hB.1 v h d
    subst v
    have ht := total_zero hI A d B
    rw [← add_sum_erase _ _ (mem_univ r),sum_eq_zero
      (fun v hv => hB.1 v (mem_erase.mp hv).1 d),add_zero] at ht
    exact ht
  have each (v d e) (he : e ∈ I v) (hd : A e = d) : B e = B (p v d) := by
    by_cases h : e = p v d
    · rw [h]
    have eq : atColor I A v d = {e,p v d} := by
      symm
      apply eq_of_subset_of_card_le
      · rw [insert_subset_iff,singleton_subset_iff]
        exact ⟨mem_filter.mpr ⟨he,hd⟩,mem_filter.mpr ⟨hp _ _,hp' _ _⟩⟩
      rw [ha,card_pair h]
    have ht := hz v d
    rw [eq,sum_pair h] at ht
    exact add_right_cancel (ht.trans (two_add _).symm)
  have same (d v w) : B (p v d) = B (p w d) :=
    hc d (fun v => B (p v d))
      (fun e v w hv hw hd => (each v d _ hv hd).symm.trans (each w d _ hw hd)) _ _
  funext e
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (univ.filter fun v => e ∈ I v).card by rw [hI]; decide)
  exact (each v _ e (mem_filter.mp hv).2 rfl).trans ((same _ _ r).trans (hB.2 _))

lemma terminal (hI : ∀ e, (univ.filter fun v => e ∈ I v).card = 2)
    (r : V) (ht : Turn I ∅ a b H) :
    ∃ p A, (∀ d, p d ∈ I r) ∧ OP3440.Shade.pair I r p A ∧
      ∀ v, ∀ e ∈ I v, A e = H v e := by
  have h0 (e) : ¬used ∅ a b e := by simp [used]
  obtain ⟨s,hs⟩ := ends_of hI
  let A (e) := H (s e false) e
  have eq (v e) (he : e ∈ I v) : A e = H v e :=
    ht.intact e (h0 _) _ _ ((hs.mem _ _).mpr (.inl rfl)) he
  have hd (v d) : (atColor I A v d).card = 2 := by
    rw [← ht.degree v d]
    exact congrArg card (filter_congr fun e he => by rw [eq _ _ he])
  obtain ⟨p,hp,hA⟩ := close_pair hI r A hd (by
    intro d Z hz
    exact ht.conn d Z (fun e _ v w hv hw h => hz e v w hv hw ((eq _ _ hv).trans h))
      (by simp))
  exact ⟨p,A,hp,hA,eq⟩

end OP3440.Flag

namespace OP3440.Flag
open Finset Net Shade
variable {V E L : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    [DecidableEq L] {I : V → Finset E} {S : Finset L} {a b : L → E}
    {H : V → E → Bool} {i : L} {s : E → Bool → V}

def color (H : V → E → Bool) (s : E → Bool → V) {x y : E}
    : V ⊕ Unit → New x y → Bool
  | .inl v, e => H v (back e)
  | .inr _, e => H (s (back e) (side e)) (back e)

lemma old_card (hs : Ends I s) (H : V → E → Bool) {x y : E} (hn : x ≠ y) (v : V) (d : Bool) :
    (atColor (incidence I s x y) (color H s (.inl v)) (.inl v) d).card =
      (atColor I (H v) v d).card := by
  let p := fun _ : Bool => x
  let q := fun _ : Bool => (Sum.inl x : New x y)
  have hd := single_divide hs hn (p := p) (q := q) (fun _ => rfl)
  exact orig_count hd (H v) v d

lemma chooseSide (hs : Ends I s) (e : E) (ht : ∀ d, ∃ v, e ∈ I v ∧ H v e = d)
    (d : Bool) : ∃ k, ∀ l, H (s e l) e = d ↔ l = k := by
  have exists' (d : Bool) : ∃ k, H (s e k) e = d := by
    obtain ⟨v,hv,he⟩ := ht d
    rcases (hs.mem e _).mp hv with rfl|rfl
    · exact ⟨false,he⟩
    exact ⟨true,he⟩
  obtain ⟨k,hk⟩ := exists' d
  obtain ⟨j,hj⟩ := exists' (!d)
  have hn : k ≠ j := fun he => (by decide : ∀ d : Bool, d ≠ !d) d
    (hk.symm.trans ((congrArg (fun x => H (s e x) e) he).trans hj))
  refine ⟨k,fun l => ⟨fun hl => ?_,fun he => he.symm ▸ hk⟩⟩
  have h' : l ≠ j := fun he => (by decide : ∀ d : Bool, d ≠ !d) d
    (hl.symm.trans ((congrArg (fun x => H (s e x) e) he).trans hj))
  exact (by decide : ∀ k j l : Bool, k ≠ j → l ≠ j → l = k) _ _ _ hn h'

lemma new_card (hs : Ends I s) (ht : Turn I S a b H) (hm : Choices S a b) (hi : i ∈ S)
    (d : Bool) :
    (atColor (incidence I s (a i) (b i)) (color H s (.inr ())) (.inr ()) d).card = 2 := by
  let M := atColor (incidence I s (a i) (b i)) (color H s (.inr ())) (.inr ()) d
  have unique (e) (he : e = a i ∨ e = b i) :
      ∃ f, ∀ z : New (a i) (b i), z ∈ M ∧ back z = e ↔ z = f := by
    obtain ⟨k,hk⟩ := chooseSide hs e (ht.both _ ⟨i,hi,he⟩) d
    have mk : ∃ f : New (a i) (b i), back f = e ∧ side f = k := by
      cases k
      · exact ⟨.inl e,rfl,rfl⟩
      exact ⟨.inr ⟨e,by simpa using he⟩,rfl,rfl⟩
    obtain ⟨f,rfl,rfl⟩ := mk
    refine ⟨f,fun z => ⟨fun h => ?_,?_⟩⟩
    · obtain ⟨hz,hb⟩ := h
      have hc : H (s (back z) (side z)) (back z) = d := (mem_filter.mp hz).2
      rw [hb] at hc
      exact same _ _ hb ((hk _).mp hc)
    rintro rfl
    exact ⟨mem_filter.mpr ⟨(fresh _ _).mpr he,(hk _).mpr rfl⟩,rfl⟩
  obtain ⟨e,h1⟩ := unique _ (.inl rfl)
  obtain ⟨f,h2⟩ := unique _ (.inr rfl)
  apply card_eq_two.mpr
  refine ⟨e,f,?_,?_⟩
  · intro he
    subst f
    exact hm.diff i hi (((h1 _).mpr rfl).2.symm.trans ((h2 _).mpr rfl).2)
  ext z
  rw [mem_insert,mem_singleton,← h1,← h2,← and_or_left]
  exact ⟨fun hz => ⟨hz,(fresh _ _).mp (mem_filter.mp hz).1⟩,And.left⟩

variable {a' b' : L → New (a i) (b i)}

lemma absent (hm : Choices S a b) (hi : i ∈ S) {j : L} (hj : j ∈ S.erase i)
    {z : New (a i) (b i)} (hz : back z = a j ∨ back z = b j) :
    ¬(back z = a i ∨ back z = b i) :=
  fun h => Set.disjoint_left.mp (hm.free j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1) hz h

lemma inheritChoice (hm : Choices S a b)
    (ha : ∀ j ∈ S.erase i, back (a' j) = a j) (hb : ∀ j ∈ S.erase i, back (b' j) = b j) :
    Choices (S.erase i) a' b' := by
  refine ⟨fun j hj he => hm.diff _ (mem_erase.mp hj).2
    ((ha _ hj).symm.trans ((congrArg back he).trans (hb _ hj))),?_⟩
  have pr (j) (hj : j ∈ S.erase i) (z) (hz : z ∈ ({a' j,b' j} : Set _)) :
      back z ∈ ({a j,b j} : Set E) := by
    rcases (show z = a' j ∨ z = b' j from hz) with rfl|rfl
    · exact .inl (ha _ hj)
    exact .inr (hb _ hj)
  intro j hj k hk hn
  exact Set.disjoint_left.mpr (fun z h h' =>
    Set.disjoint_left.mp (hm.free j (mem_erase.mp hj).2 k (mem_erase.mp hk).2 hn)
      (pr _ hj z h) (pr _ hk z h'))

lemma carry (hs : Ends I s) (ht : Turn I S a b H) (hm : Choices S a b) (hi : i ∈ S)
    (ha : ∀ j ∈ S.erase i, back (a' j) = a j) (hb : ∀ j ∈ S.erase i, back (b' j) = b j) :
    Turn (incidence I s (a i) (b i)) (S.erase i) a' b' (color H s) := by
  let J := incidence I s (a i) (b i)
  have skipNew (e : New (a i) (b i)) (h : used (S.erase i) a' b' e) :
      ¬(back e = a i ∨ back e = b i) ∧ used S a b (back e) := by
    obtain ⟨j,hj,he⟩ := h
    have hj' : back e = a j ∨ back e = b j := by
      rcases he with rfl|rfl
      · exact .inl (ha _ hj)
      exact .inr (hb _ hj)
    exact ⟨absent hm hi hj hj',_,(mem_erase.mp hj).2,hj'⟩
  have introOld (e : New (a i) (b i)) (he : ¬(back e = a i ∨ back e = b i))
      (v : V) (hv : back e ∈ I v) : e ∈ J (.inl v) :=
    (old _ _).mpr ⟨hv,fun h => (he h).elim⟩
  have unique (e g : New (a i) (b i)) (he : ¬(back e = a i ∨ back e = b i))
      (h : back e = back g) : e = g := by
    have l : side e = false := Bool.eq_false_iff.mpr (fun hh => he (right_mem _ hh))
    have r : side g = false := Bool.eq_false_iff.mpr (fun hh => he (h.symm ▸ right_mem _ hh))
    exact same _ _ h (l.trans r.symm)
  have freshEq (e : New (a i) (b i)) (he : back e = a i ∨ back e = b i)
      (v : V ⊕ Unit) (hv : e ∈ J v) :
      color H s v e = H (s (back e) (side e)) (back e) := by
    rcases v with v|⟨⟩
    · exact congrArg (fun x => H x (back e)) (((old _ _).mp hv).2 he).symm
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · rintro (v|⟨⟩) d
    · rw [old_card hs H (hm.diff i hi)]; exact ht.degree _ _
    exact new_card hs ht hm hi d
  · intro e he v w hv hw
    by_cases h : back e = a i ∨ back e = b i
    · exact (freshEq e h v hv).trans (freshEq e h w hw).symm
    have hh : ¬used S a b (back e) := by
      rintro ⟨j,hj,hj'⟩
      have hj0 : j ∈ S.erase i := mem_erase.mpr ⟨by rintro rfl; contradiction,hj⟩
      refine he ⟨j,hj0,?_⟩
      rcases hj' with h1|h1
      · exact .inl (unique _ _ h (h1.trans (ha _ hj0).symm))
      exact .inr (unique _ _ h (h1.trans (hb _ hj0).symm))
    rcases v with v|⟨⟩
    swap
    · exact (h ((fresh _ _).mp hv)).elim
    rcases w with w|⟨⟩
    swap
    · exact (h ((fresh _ _).mp hw)).elim
    exact ht.intact _ hh _ _ ((old _ _).mp hv).1 ((old _ _).mp hw).1
  · intro e he d
    obtain ⟨v,hv,hc⟩ := ht.both _ (skipNew _ he).2 d
    exact ⟨.inl v,introOld _ (skipNew _ he).1 _ hv,hc⟩
  intro d Z horig hlink
  have between (e) (he : e = a i ∨ e = b i) (v) (hv : e ∈ I v) (hd : H v e = d) :
      Z (.inl v) = Z (.inr ()) := by
    obtain ⟨f,hf,rfl⟩ := lift_old hs (a i) (b i) v hv
    exact horig f (fun h => (skipNew _ h).1 he) _ _ hf ((fresh _ _).mpr he) hd
  have all (v w) : Z (.inl v) = Z (.inl w) := by
    apply ht.conn d (fun v => Z (.inl v)) _ _ v w
    · intro e he v w hv hw hd
      have hn : ¬(e = a i ∨ e = b i) := fun h => he ⟨i,hi,h⟩
      have he' : ¬used (S.erase i) a' b' (.inl e) := fun h => he (skipNew _ h).2
      exact horig _ he' _ _ (introOld (.inl e) hn _ hv) (introOld (.inl e) hn _ hw) hd
    intro j hj v w hv hw hv' hw'
    by_cases he : j = i
    · subst j
      exact (between _ (.inl rfl) _ hv hv').trans (between _ (.inr rfl) _ hw hw').symm
    have hj0 := mem_erase.mpr ⟨he,hj⟩
    have ha' := ha j hj0
    have hb' := hb j hj0
    rw [← ha'] at hv hv'
    rw [← hb'] at hw hw'
    exact hlink j hj0 _ _ (introOld _ (absent hm hi hj0 (.inl ha')) _ hv)
      (introOld _ (absent hm hi hj0 (.inr hb')) _ hw) hv' hw'
  obtain ⟨u,hu,hd⟩ := ht.both (a i) ⟨i,hi,.inl rfl⟩ d
  have sameZ (v : V ⊕ Unit) : Z v = Z (.inl u) := by
    rcases v with v|⟨⟩
    · exact all _ _
    exact (between _ (.inl rfl) _ hu hd).symm
  exact fun v w => (sameZ v).trans (sameZ w).symm

end OP3440.Flag

open OP3440.Flag OP3440.Net Finset in
theorem op3440_switching_incidence_test {V E L : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [DecidableEq L]
    (I : V → Finset E) (S : Finset L) (a b : L → E) (hS : S.Nonempty)
    (hm : Choices S a b) (h : stable S.card I S a b) (H : V → E → Bool) :
    ¬ Turn I S a b H := by
  intro ht
  induction S using Finset.induction_on generalizing V E with
  | empty => simp at hS
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi,stable] at h
    have hi' : i ∈ insert i S := mem_insert_self _ _
    obtain ⟨s,hs,hf,a',b',ha,hb,hst⟩ := h i hi'
    have hc := carry hs ht hm hi' ha hb
    have hc' := inheritChoice hm ha hb
    rw [erase_insert hi] at hc hc' hst
    rcases S.eq_empty_or_nonempty with he|hne
    swap
    · exact ih _ _ _ hne hc' hst _ hc
    subst S
    obtain ⟨p,A,hp,hA,hcA⟩ := terminal (new_ends hs) (.inr ()) hc
    obtain ⟨D,hd⟩ := hf _ _ hp A hA
    have fix (d : Bool) : D (a i) = d := by
      obtain ⟨v,hv,hv'⟩ := ht.both (a i) ⟨i,hi',.inl rfl⟩ d
      obtain ⟨g,hg,hg'⟩ := lift_old hs (a i) (b i) _ hv
      have ht' := hcA _ _ hg
      rw [← hd] at ht'
      change D (back g) = H v (back g) at ht'
      rw [hg'] at ht'
      exact ht'.trans hv'
    exact Bool.false_ne_true ((fix false).symm.trans (fix true))
