import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_split_candidates

Topic: social_choice   Node: 19ed4857d659

Provenance: helper lemma. IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and arXiv:2612.35194 pp. 2 and 19. The decomposition concerns ordinary claims at all sizes, and follows the failure of simultaneous subset budgets in not_ejr_camp_pair_funding.

Let A be an approval profile, S a nonempty set of voters, and D,R disjoint candidate sets. Suppose that for every c in R, the number of its supporters in S times the size of D is at most the number of voters in S who approve nothing in R plus the size of S times the number of candidates in D approved by all those supporters. If feasible A S D and feasible A (residual A S R) R, then feasible A S (D ∪ R). Here residual consists of voters in S approving at least one member of R. Feasibility means nested candidate sets of size at most k witnessing ordinary EJR on the indicated subprofile at every k up to its candidate count.
-/

namespace EJRSplit
open Finset
variable {n m : ℕ}
abbrev Pool (m : ℕ) := Finset (Fin m)

def joint (A : Fin n → Pool m) (G : Pool n) (C : Pool m) :=
  C.filter fun c => ∀ i ∈ G, c ∈ A i

def covers (A : Fin n → Pool m) (S : Pool n) (C : Pool m) (k : ℕ) (W : Pool m) : Prop :=
  ∀ l : ℕ, 1 ≤ l → ∀ G ⊆ S, 0 < G.card → l*S.card ≤ G.card*k → l ≤ (joint A G C).card →
    ∃ i ∈ G, l ≤ (A i ∩ W).card

def feasible (A : Fin n → Pool m) (S : Pool n) (C : Pool m) : Prop :=
  ∃ U : ℕ → Pool m, Monotone U ∧ ∀ k, k ≤ C.card →
    U k ⊆ C ∧ (U k).card ≤ k ∧ covers A S C k (U k)

def support (A : Fin n → Pool m) (S : Pool n) (c : Fin m) :=
  S.filter fun i => c ∈ A i

def residual (A : Fin n → Pool m) (S : Pool n) (C : Pool m) :=
  S.filter fun i => ∃ c ∈ C, c ∈ A i

def earlier (A : Fin n → Pool m) (S : Pool n) (D : Pool m) (c : Fin m) :=
  joint A (support A S c) D

def separates (A : Fin n → Pool m) (S : Pool n) (D R : Pool m) : Prop :=
  ∀ c ∈ R, (support A S c).card * D.card ≤
    S.card - (residual A S R).card + (earlier A S D c).card * S.card

lemma joins {A : Fin n → Pool m} {S G : Pool n} {D R : Pool m}
    (sep : separates A S D R) (sub : G ⊆ S) (ex : 0 < (joint A G R).card) :
    G ⊆ residual A S R ∧
    G.card * D.card ≤ S.card - (residual A S R).card + (joint A G D).card * S.card := by
  obtain ⟨c,hc⟩ := card_pos.mp ex
  obtain ⟨cr,app⟩ := mem_filter.mp hc
  have sc : G ⊆ support A S c := fun i hi => mem_filter.mpr ⟨sub hi,app i hi⟩
  have earlier_le : earlier A S D c ⊆ joint A G D := by
    intro a ha
    obtain ⟨ad,all⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨ad,fun i gi => all i (sc gi)⟩
  exact ⟨fun i gi => mem_filter.mpr ⟨sub gi,c,cr,app i gi⟩,
    (Nat.mul_le_mul_right _ (card_le_card sc)).trans ((sep c cr).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card earlier_le)) _))⟩

lemma transfer {s a g l r d k : ℕ} (ps : 0 < s) (ag : a ≤ s) (rl : r < l)
    (claim : l*s ≤ g*k) (gap : g*d ≤ s - a + r*s) :
    d ≤ k ∧ (l-r)*a ≤ g*(k-d) := by
  have gl : g*d ≤ l*s := by
    have h := Nat.mul_le_mul_right s rl
    rw [Nat.succ_mul] at h
    omega
  have pg : 0 < g := Nat.pos_of_mul_pos_right ((Nat.mul_pos (show 0 < l by omega) ps).trans_le claim)
  have dk : d ≤ k := le_of_mul_le_mul_left (gl.trans claim) pg
  refine ⟨dk,?_⟩
  rw [Nat.mul_sub]
  have e := Nat.mul_le_mul_right (s-a) (show 1 ≤ l-r by omega)
  rw [one_mul,Nat.mul_sub,Nat.sub_mul,Nat.sub_mul] at e
  have rl1 := Nat.mul_le_mul_right s rl.le
  have rl2 := Nat.mul_le_mul_right a rl.le
  have as1 := Nat.mul_le_mul_left (l-r) ag
  rw [Nat.sub_mul,Nat.sub_mul] at as1
  rw [Nat.sub_mul]
  omega

lemma split_card {A : Fin n → Pool m} {G : Pool n} {D R : Pool m}
    (dis : Disjoint D R) : (joint A G (D ∪ R)).card =
    (joint A G D).card + (joint A G R).card := by
  unfold joint
  rw [filter_union,card_union_of_disjoint]
  exact dis.mono (filter_subset _ _) (filter_subset _ _)

lemma credit {A : Fin n → Pool m} {G : Pool n} {D V : Pool m} {i : Fin n}
    (dis : Disjoint D V) (gi : i ∈ G) :
    (joint A G D).card + (A i ∩ V).card ≤ (A i ∩ (D ∪ V)).card := by
  have sub : joint A G D ⊆ A i ∩ D := by
    intro c hc
    obtain ⟨cd,all⟩ := mem_filter.mp hc
    exact mem_inter.mpr ⟨all i gi,cd⟩
  rw [inter_union_distrib_left,card_union_of_disjoint (dis.mono inter_subset_right inter_subset_right)]
  exact Nat.add_le_add_right (card_le_card sub) _

lemma remainder {A : Fin n → Pool m} {G : Pool n} {D R : Pool m} {S : Pool n} {k l : ℕ}
    (ps : 0 < S.card) (sep : separates A S D R) (dis : Disjoint D R) (g : G ⊆ S)
    (cl : l*S.card ≤ G.card*k) (common : l ≤ (joint A G (D ∪ R)).card)
    (late : (joint A G D).card < l) :
    D.card ≤ k ∧ G ⊆ residual A S R ∧
    (l-(joint A G D).card)*(residual A S R).card ≤ G.card*(k-D.card) ∧
    l-(joint A G D).card ≤ (joint A G R).card := by
  rw [split_card dis] at common
  obtain ⟨sub,gap⟩ := joins sep g (by omega)
  obtain ⟨dk,h⟩ := transfer ps (card_le_card (filter_subset _ _)) late cl gap
  exact ⟨dk,sub,h,by omega⟩

end EJRSplit

open EJRSplit Finset

theorem ejr_split_candidates {n m : ℕ} {A : Fin n → Pool m} {S : Pool n} {D R : Pool m}
    (ps : 0 < S.card) (dis : Disjoint D R) (sep : separates A S D R)
    (front : feasible A S D) (back : feasible A (residual A S R) R) :
    feasible A S (D ∪ R) := by
  obtain ⟨U,mu,u⟩ := front
  obtain ⟨V,mv,v⟩ := back
  let W (k : ℕ) := if k < D.card then U k else D ∪ V (k-D.card)
  refine ⟨W,?_,?_⟩
  · intro j k h
    dsimp [W]
    split_ifs with a b b
    · exact mu h
    · exact (u j a.le).1.trans subset_union_left
    · omega
    · exact union_subset_union (Subset.rfl) (mv (Nat.sub_le_sub_right h _))
  intro k hk
  rw [card_union_of_disjoint dis] at hk
  dsimp [W]
  split_ifs with h
  · obtain ⟨sub,sz,ok⟩ := u k h.le
    refine ⟨sub.trans subset_union_left,sz,?_⟩
    intro l pl G g pg cl common
    apply ok l pl G g pg cl
    by_contra! late
    exact h.not_ge (remainder ps sep dis g cl common late).1
  obtain ⟨sub,sz,ok⟩ := v (k-D.card) (by omega)
  have dv := dis.mono (Subset.rfl) sub
  refine ⟨union_subset_union (Subset.rfl) sub,?_,?_⟩
  · rw [card_union_of_disjoint dv]
    omega
  intro l pl G g pg cl common
  by_cases late : (joint A G D).card < l
  · obtain ⟨_,gr,due,many⟩ := remainder ps sep dis g cl common late
    obtain ⟨i,gi,hit⟩ := ok _ (by omega) G gr pg due many
    have c := credit (A:=A) dv gi
    exact ⟨i,gi,by omega⟩
  obtain ⟨i,gi⟩ := card_pos.mp pg
  have c := credit (A:=A) dv gi
  exact ⟨i,gi,by omega⟩
