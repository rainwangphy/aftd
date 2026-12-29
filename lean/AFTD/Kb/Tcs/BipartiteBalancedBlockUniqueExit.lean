import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# bipartite_balanced_block_unique_exit

Topic: graphs   Node: 9a40fb16d904

Provenance: helper lemma. Cycle partition reduction for OP-3897, arXiv:2612.27174 section 6. The auxiliary definitions encode vertex balance, exact arc coverage and the extremal choices used for the six-cycle reduction.

Let s and t be the endpoints of directed arcs. In a partition of all arcs into the maximum possible number of nonempty blocks that have as many incoming as outgoing arcs at every vertex, two arcs in the same block with equal source must be equal. The partition is written with the indicated block first in a multiset.
-/

namespace SixReduction
open Finset
variable {E V : Type} [DecidableEq E] [DecidableEq V]

def flow (s t : E → V) (B : Finset E) (v : V) : ℤ :=
  ∑ e ∈ B, ((if s e = v then (1 : ℤ) else 0) - (if t e = v then (1 : ℤ) else 0))

def Balanced (s t : E → V) (B : Finset E) := ∀ v, flow s t B v = 0

def occ (P : Multiset (Finset E)) (e : E) : ℕ :=
  (P.map fun B => if e ∈ B then (1 : ℕ) else 0).sum

def Part (s t : E → V) (P : Multiset (Finset E)) : Prop :=
  (∀ e, occ P e = 1) ∧ ∀ B ∈ P, B.Nonempty ∧ Balanced s t B

def squares (P : Multiset (Finset E)) := (P.map fun B => B.card ^ 2).sum

structure Best (s t : E → V) (P : Multiset (Finset E)) : Prop where
  valid : Part s t P
  mx : ∀ Q, Part s t Q → Q.card ≤ P.card
  sq : ∀ Q, Part s t Q → Q.card = P.card → squares Q ≤ squares P
  noSix : ∀ Q, Part s t Q → Q.card = P.card → ∀ B ∈ Q, B.card ≠ 6

structure Board (s t : E → V) (side : V → Bool) : Prop where
  cross : ∀ a, side (s a) ≠ side (t a)
  uniq : ∀ a b, s a = s b → t a = t b → a = b
  noRev : ∀ a b, s a = t b → t a = s b → False
  full : ∀ u v, side u ≠ side v →
    ∃ e, (s e = u ∧ t e = v) ∨ (s e = v ∧ t e = u)

variable {s t : E → V} {side : V → Bool} {P R F : Multiset (Finset E)}
  {B T U : Finset E} {a b c d : E}

lemma Board.rev (G : Board s t side) : Board t s side where
  cross e := (G.cross e).symm
  uniq a b h k := G.uniq a b k h
  noRev a b h k := G.noRev a b k h
  full u v h := by
    obtain ⟨e,he⟩ := G.full u v h
    exact ⟨e, by tauto⟩

lemma Balanced.rev (h : Balanced s t B) : Balanced t s B := by
  intro v
  have e := h v
  unfold flow at e ⊢
  rw [sum_sub_distrib] at e ⊢
  omega

lemma Part.rev (h : Part s t P) : Part t s P :=
  ⟨h.1,fun _ hB => ⟨(h.2 _ hB).1,(h.2 _ hB).2.rev⟩⟩

lemma Best.rev (h : Best s t P) : Best t s P :=
  ⟨h.valid.rev,fun Q hQ => h.mx Q hQ.rev,fun Q hQ => h.sq Q hQ.rev,
    fun Q hQ => h.noSix Q hQ.rev⟩

@[simp] lemma occ_cons (B : Finset E) (P : Multiset (Finset E)) (e : E) :
    occ (B ::ₘ P) e = (if e ∈ B then 1 else 0) + occ P e := by simp [occ]

@[simp] lemma occ_add (P Q : Multiset (Finset E)) (e : E) :
    occ (P + Q) e = occ P e + occ Q e := by simp [occ]

@[simp] lemma squares_cons (B : Finset E) (P : Multiset (Finset E)) :
    squares (B ::ₘ P) = B.card ^ 2 + squares P := by simp [squares]

lemma occ_pos : 0 < occ P a ↔ ∃ B ∈ P, a ∈ B := by
  induction P using Multiset.induction_on with
  | empty => simp [occ]
  | cons T R ih =>
    have e : ∀ p q : ℕ, 0 < p + q ↔ 0 < p ∨ 0 < q := by intros; omega
    rw [occ_cons, e, ih]
    simp only [Multiset.mem_cons]
    split_ifs <;> simp only [Nat.zero_lt_one, lt_self_iff_false, true_or, false_or] <;> grind

lemma separated (h : Part s t (B ::ₘ T ::ₘ R)) : Disjoint B T := by
  refine disjoint_left.mpr fun e hb ht => ?_
  have he := h.1 e
  simp only [occ_cons,if_pos hb,if_pos ht] at he
  omega

lemma exchange {X Y : Finset E} (h : Part s t (B ::ₘ T ::ₘ R))
    (xx : X.Nonempty) (yy : Y.Nonempty) (hx : Balanced s t X) (hy : Balanced s t Y)
    (dis : Disjoint X Y) (cov : X ∪ Y = B ∪ T) : Part s t (X ::ₘ Y ::ₘ R) := by
  constructor
  · intro e
    have h0 := h.1 e
    have h1 : e ∈ X ∪ Y ↔ e ∈ B ∪ T := by rw [cov]
    have h2 : e ∈ X → e ∈ Y → False := fun ha => disjoint_left.mp dis ha
    have h3 : e ∈ B → e ∈ T → False := fun ha => disjoint_left.mp (separated h) ha
    simp only [occ_cons,mem_union] at h0 h1 ⊢
    split_ifs at * <;> grind
  · intro Z hZ
    simp only [Multiset.mem_cons] at hZ
    rcases hZ with rfl|rfl|hr
    · exact ⟨xx,hx⟩
    · exact ⟨yy,hy⟩
    · exact h.2 _ (by simp [hr])

lemma flow_diff (u : U ⊆ B) (s t : E → V) (v : V) :
    flow s t (B \ U) v + flow s t U v = flow s t B v :=
  sum_sdiff u

lemma minimal (h : Part s t (B ::ₘ R))
    (mx : ∀ Q, Part s t Q → Q.card ≤ (B ::ₘ R).card) (sub : U ⊆ B)
    (ne : U.Nonempty) (bal : Balanced s t U) : U = B := by
  by_contra bad
  have rem : (B \ U).Nonempty := sdiff_nonempty.mpr fun h' => bad (Subset.antisymm sub h')
  have hb := (h.2 B (by simp)).2
  have part : Part s t (U ::ₘ (B \ U) ::ₘ R) := by
    constructor
    · intro e
      have he := h.1 e
      have sube : e ∈ U → e ∈ B := fun hu => sub hu
      simp only [occ_cons, mem_sdiff] at he ⊢
      split_ifs at * <;> grind
    · intro X hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with rfl|rfl|hr
      · exact ⟨ne,bal⟩
      · refine ⟨rem,fun v => ?_⟩
        have hh := flow_diff sub s t v
        rw [bal v,hb v] at hh
        omega
      · exact h.2 _ (by simp [hr])
  have hi := mx _ part
  simp at hi

lemma Balanced.next (h : Balanced s t B) (ha : a ∈ B) : ∃ b ∈ B, t a = s b := by
  by_contra! hno
  have e := h (t a)
  unfold flow at e
  rw [sum_sub_distrib] at e
  have hz : (∑ b ∈ B, (if s b = t a then (1 : ℤ) else 0)) = 0 :=
    sum_eq_zero fun b hb => if_neg (Ne.symm (hno b hb))
  have hp : 0 < ∑ b ∈ B, (if t b = t a then (1 : ℤ) else 0) :=
    sum_pos' (fun i _ => by split <;> norm_num) ⟨a,ha,by simp⟩
  omega

lemma findLoop (ne : U.Nonempty) (nxt : ∀ a ∈ U, ∃ b ∈ U, t a = s b) :
    ∃ D ⊆ U, D.Nonempty ∧ Balanced s t D := by
  classical
  obtain ⟨p,hp⟩ := ne
  have choice : ∀ a, ∃ b ∈ U, a ∈ U → t a = s b := by
    intro a
    by_cases ha : a ∈ U
    · obtain ⟨b,hb,eq⟩ := nxt a ha
      exact ⟨b,hb,fun _ => eq⟩
    · exact ⟨p,hp,fun h => (ha h).elim⟩
  choose f hf htf using choice
  let S := U.powerset.filter fun D => D.Nonempty ∧ D.image f ⊆ D
  have hu : U ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),⟨p,hp⟩,
    image_subset_iff.mpr fun a _ => hf a⟩
  obtain ⟨D,hD,small⟩ := exists_min_image S Finset.card ⟨_,hu⟩
  obtain ⟨sub,hn,hs⟩ := mem_filter.mp hD
  have hi : D.image f ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr (hs.trans (mem_powerset.mp sub)),hn.image f,image_subset_image hs⟩
  have eq := eq_of_subset_of_card_le hs (small _ hi)
  have inj := card_image_iff.mp (congrArg Finset.card eq)
  refine ⟨D,mem_powerset.mp sub,hn,fun v => ?_⟩
  unfold flow
  rw [sum_sub_distrib,sub_eq_zero]
  calc
    _ = ∑ b ∈ D.image f, (if s b = v then (1 : ℤ) else 0) := by rw [eq]
    _ = _ := by
      rw [sum_image inj]
      exact sum_congr rfl fun a ha => by rw [htf a (mem_powerset.mp sub ha)]

end SixReduction

open SixReduction Finset in
theorem bipartite_balanced_block_unique_exit {E V : Type} [DecidableEq E] [DecidableEq V]
    {s t : E → V} {B : Finset E} {R : Multiset (Finset E)} {a b : E}
    (h : Part s t (B ::ₘ R))
    (mx : ∀ Q, Part s t Q → Q.card ≤ (B ::ₘ R).card) (ha : a ∈ B) (hb : b ∈ B)
    (same : s a = s b) : a = b := by
  by_contra hne
  have bal := (h.2 B (by simp)).2
  have nxt : ∀ x ∈ B.erase a, ∃ y ∈ B.erase a, t x = s y := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := bal.next (mem_erase.mp hx).2
    by_cases e : y = a
    · exact ⟨b,mem_erase.mpr ⟨Ne.symm hne,hb⟩,eq.trans ((congrArg s e).trans same)⟩
    · exact ⟨y,mem_erase.mpr ⟨e,hy⟩,eq⟩
  obtain ⟨D,sub,hn,hd⟩ := findLoop ⟨b,mem_erase.mpr ⟨Ne.symm hne,hb⟩⟩ nxt
  have eq := minimal h mx (sub.trans (erase_subset _ _)) hn hd
  have hm := sub (eq.symm ▸ ha : a ∈ D)
  exact (mem_erase.mp hm).1 rfl
