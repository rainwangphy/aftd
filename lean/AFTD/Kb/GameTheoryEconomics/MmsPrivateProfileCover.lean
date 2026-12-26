import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsPrivatePairContactReserve
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerMatching
import AFTD.Kb.GameTheoryEconomics.MmsPrivateBlockerCover
import AFTD.Kb.GameTheoryEconomics.MmsPrivateSaturatedStar
import AFTD.Kb.GameTheoryEconomics.MmsPrivateParallelGrants
import AFTD.Kb.GameTheoryEconomics.MmsPrivateCoordinatedCuts

/-!
# mms_private_profile_cover

Topic: fair_division   Node: e0a0bd32419e

Provenance: helper lemma. Helper for the private advance choice problem mms_private_many_contact_reserve, OP-4106 IN-2739. See state/campaigns/subadditive_half_mms/session10.md.

Fix types of fixed players, labels, goods and tests, all with decidable equality. The players, labels and tests are finite and there are at least two more tests than players. Each player x has a finite class C x, a monotone self-dual rule W x on it, and a winning subset P x missing every other class. Players have Boolean colors and classes within each color are pairwise disjoint. A label e has an extra part p e and a disjoint private part Q e, both finite, and a monotone self-dual rule Z e on their union winning on Q e. Each Q e misses every fixed class. Extra parts are pairwise disjoint and avoid all P x. For each e fix a row E e of pairwise disjoint finite tests that blocks e. This means no test in the row has two allocations, each consisting of pairwise disjoint wins for the players and e, whose occupied unions have disjoint traces on that test. A set H is active at x for e if adding P x restricted to either of two distinct tests of E e gives x a win. Write F e x for strength, meaning every cut of p e into two complementary pieces has an active side. Take any finite set of plans with decidable equality and a guest a. To each plan t assign a set M t of doubled players containing all true-color players strong at a, and for each color b a finite set A b t avoiding p a and every fixed private part. Write K b for the union of A b t over all t. On the class of any true-color player outside M t the two unions must be disjoint. Assume that for each t after discarding at most |M t| tests, for each remaining test in E a every x in M t has two wins S,T in its class with disjoint traces on that test. Both wins must avoid A of the opposite color in that plan. The whole of T and the tested part of S must lie in P x union A of the player's color in that plan. If the player has true color, the intersection of p a with S must be inactive at x for a. Then each t can be assigned to a player outside M t so that whenever t and u are assigned the same player y (even if t equals u), the sets A of the color opposite y in these plans meet inside its class.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 2000
namespace MmsParallel
open MmsPins Finset
open scoped Classical
noncomputable section
variable {ι β α τ δ : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
variable [Fintype ι] [Fintype τ] [Fintype δ] [DecidableEq δ]
variable {B : Board ι β α} {a e : β} {x y : ι} {E : β → τ → Finset α}
variable {i j : τ} {Z K : Bool → Finset α} {b : Bool}
variable {F : Bool → δ → Finset α} {s : Bool → δ}

-- An ordinary player can be different in different profiles. Red must
-- not reclaim the test where both lists can release the same good.
lemma flexible (m : Menu B a F) (dis : B.c x = true → Disjoint (B.C x ∩ whole F true) (whole F false))
    (p : ¬ lost B E a x F (s (!B.c x)) i) :
    ∃ U H, Good B E a (take F s) (whole F) i x U H := by
  obtain ⟨D,h⟩ := not_forall.mp p
  obtain ⟨ok,no⟩ := Classical.not_imp.mp h
  let S := B.C x \ cut B E a x F (s (!B.c x)) D i
  let U := S ∪ B.P x
  have w : B.W x S := reduce (B.dual x) no
  have sub : U ⊆ B.C x := union_subset sdiff_subset (B.own x).1
  have away : Disjoint U (take F s (!B.c x)) := by
    have l := m.stay (!B.c x) (s (!B.c x)) x
    simp only [U,S,take,cut,disjoint_left,mem_union,mem_sdiff] at l ⊢
    grind
  have k : Disjoint (S ∩ E a i) (B.P x) := by
    have l : Disjoint (whole F (!B.c x)) (B.P x) := by
      refine disjoint_left.mpr ?_
      intro z r g
      obtain ⟨t,_,u⟩ := mem_biUnion.mp r
      exact disjoint_left.mp (m.stay _ t x) u g
    have v := B.stay a x
    have g : arm B a x ⊆ B.p a := by unfold arm; split <;> simp
    simp only [S,cut,disjoint_left,subset_iff,mem_union,mem_sdiff,mem_inter] at g v l ⊢
    grind
  cases c : B.c x
  · let H := S ∩ E a i ∪ B.P x
    have play : choices (B.W x) U H (E a i) (B.c x) := by
      rw [c]
      refine ⟨fun t => if t then B.P x else S,?_,?_,?_,?_,?_⟩
      · rintro (_|_)
        · exact w
        exact (B.own x).2
      · rintro (_|_)
        · exact subset_union_left
        exact subset_union_right
      · rintro (_|_) t
        · exact (t rfl).elim
        exact subset_union_right
      · exact subset_union_left
      exact k
    refine ⟨U,H,play,sub,union_subset_union inter_subset_left Subset.rfl,away,
      by simp [c],fun _ => ?_⟩
    have v := m.clear true
    have g := B.stay a x
    simp only [H,S,cut,arm,c,Bool.false_eq_true,↓reduceIte,Bool.not_false,subset_iff,
      disjoint_left,mem_union,mem_inter,mem_sdiff] at v g ⊢
    grind
  · have play : choices (B.W x) U (B.P x) (E a i) (B.c x) := by
      rw [c]
      exact single (B.own x).2 w subset_union_right subset_union_left k (by simp)
    refine ⟨U,B.P x,play,sub,subset_union_right,away,
      fun _ => ⟨subset_union_left,?_,?_⟩,by simp [c]⟩
    · intro u
      apply ok c
      refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ u
      intro z _ v
      have l := B.stay a x
      simp only [S,U,cut,arm,c,↓reduceIte,disjoint_left,mem_union,mem_inter,mem_sdiff] at v l ⊢
      grind
    have d := dis c
    have z := m.clear true
    have r : Disjoint (whole F true) (B.P x) := by
      refine disjoint_left.mpr ?_
      intro l p q
      obtain ⟨t,_,k⟩ := mem_biUnion.mp p
      exact disjoint_left.mp (m.stay _ _ _) k q
    simp only [S,U,cut,arm,c,↓reduceIte,Bool.not_true,subset_iff,disjoint_left,mem_inter,
      mem_sdiff,mem_union] at d z r ⊢
    grind

def packet (B : Board ι β α) (E : β → τ → Finset α) (a : β)
    (F : Bool → δ → Finset α) (t : δ) (x : ι) (i : τ) :=
  ∃ S T, S ⊆ B.C x ∧ T ⊆ B.C x ∧ B.W x S ∧ B.W x T ∧ Disjoint (S ∩ E a i) T ∧
    Disjoint (S ∪ T) (F (!B.c x) t) ∧
    T ∪ (S ∩ E a i) ⊆ B.P x ∪ F (B.c x) t ∧
    (B.c x = true → ¬ hot (B.W x) (B.p a ∩ S) (B.P x) (E a))

lemma packetGood (m : Menu B a F) {t : δ} (h : packet B E a F t x i) :
    ∃ U H, Good B E a (take F (fun _ => t)) (whole F) i x U H := by
  obtain ⟨S,T,sc,tc,u,w,sep,d,sub,z⟩ := h
  have clear : Disjoint (T ∪ (S ∩ E a i)) (B.p a) :=
    (disjoint_union_left.mpr ⟨(B.stay a x).symm,m.out _ _⟩).mono_left sub
  have ch : choices (B.W x) (S ∪ T) (T ∪ (S ∩ E a i)) (E a i) (B.c x) := by
    refine ⟨fun b => if b = B.c x then S else T,?_,?_,?_,?_,?_⟩
    · intro b
      dsimp only
      split <;> assumption
    · intro b
      dsimp only
      split
      · exact subset_union_left
      exact subset_union_right
    · intro b n
      dsimp only
      rw [if_neg n]
      exact subset_union_left
    · dsimp only
      split
      · exact subset_union_right
      exact inter_subset_left.trans subset_union_left
    cases B.c x <;> simp [disjoint_left,mem_inter] at sep ⊢ <;> grind
  refine ⟨_,_,ch,union_subset sc tc,union_subset subset_union_right
    (inter_subset_left.trans subset_union_left),d,?_,?_⟩
  · intro c
    have ss := sub
    rw [c] at ss
    refine ⟨ss,?_,?_⟩
    · intro l
      apply z c
      refine project (B:=B) (E:=E) (a:=a) (x:=x) ?_ l
      simp only [disjoint_left,mem_inter,mem_union] at clear ⊢
      grind
    unfold take
    simp only [subset_iff,mem_inter,mem_union] at ss ⊢
    grind
  intro c
  rw [c] at sub
  exact ⟨sub.trans subset_union_left,clear⟩

variable {M : δ → Finset ι}

lemma profileHit (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (m : Menu B a F) (t : δ)
    (safe : ∀ x ∉ M t, B.c x = true → Disjoint (B.C x ∩ whole F true) (whole F false))
    (p : ∃ L : Finset τ, L.card ≤ (M t).card ∧ ∀ i ∉ L, ∀ x ∈ M t, packet B E a F t x i) :
    ∃ x ∉ M t, ∃ i j, i ≠ j ∧ lost B E a x F t i ∧ lost B E a x F t j := by
  obtain ⟨L,count,h⟩ := p
  by_contra no
  obtain ⟨U,cost,r⟩ := leave (univ \ M t) (fun x => lost B E a x F t)
    (fun x mx i j g v => Classical.byContradiction fun n => no ⟨x,(mem_sdiff.mp mx).2,i,j,n,g,v⟩)
  have l : (L ∪ U).card < (univ : Finset τ).card := by
    have u := card_union_le L U
    have v := card_le_univ (M t)
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at cost
    rw [card_univ]
    omega
  obtain ⟨i,_,n⟩ := not_subset.mp (show ¬ univ ⊆ L ∪ U from fun s => l.not_ge (card_le_card s))
  rw [mem_union,not_or] at n
  apply run (Z:=take F (fun _ => t)) (K:=whole F) (i:=i) size ds bad
  intro x
  by_cases y : x ∈ M t
  · exact packetGood m (h i n.1 x y)
  exact flexible (s:=fun _ => t) m (safe x y) (r i n.2 x (mem_sdiff.mpr ⟨mem_univ _,y⟩))

lemma profiles (size : Fintype.card ι + 2 ≤ Fintype.card τ)
    (ds : ∀ e, Pairwise fun i j => Disjoint (E e i) (E e j))
    (bad : ¬ works B a (E a)) (m : Menu B a F)
    (core : ∀ t x, B.c x = true → strong B E a x → x ∈ M t)
    (safe : ∀ t, ∀ x ∉ M t, B.c x = true → Disjoint (B.C x ∩ whole F true) (whole F false))
    (p : ∀ t, ∃ L : Finset τ, L.card ≤ (M t).card ∧ ∀ i ∉ L, ∀ x ∈ M t, packet B E a F t x i) :
    ∃ g : δ → ι, (∀ t, g t ∉ M t) ∧ ∀ t u, g t = g u →
      ¬ Disjoint (F (!B.c (g t)) t ∩ B.C (g t)) (F (!B.c (g t)) u) := by
  choose g out pay using fun t => profileHit (M:=M) size ds bad m t (safe t) (p t)
  refine ⟨g,out,?_⟩
  intro t u eq d
  have h (c : B.c (g t) = true) : ¬ strong B E a (g t) :=
    fun w => out t (core t _ c w)
  obtain ⟨i,j,n,v,w⟩ := pay t
  obtain ⟨k,_,_,q,_⟩ := pay u
  rw [← eq] at q
  exact n ((loss m (ds a) h d v q).trans (loss m (ds a) h d w q).symm)

end
end MmsParallel

theorem mms_private_profile_cover {ι β α τ δ : Type} [DecidableEq δ] [Fintype δ]
    [DecidableEq α] [DecidableEq ι] [DecidableEq β] [DecidableEq τ]
    [Fintype ι] [Fintype β] [Fintype τ]
    (C P : ι → Finset α) (W : ι → Finset α → Prop) (c : ι → Bool)
    (p : β → Finset α) (Q : β → Finset α) (Z : β → Finset α → Prop)
    (E : β → τ → Finset α) :
    Fintype.card ι + 2 ≤ Fintype.card τ →
    (∀ x, mms_self_dual (C x) (W x)) →
    (∀ x, P x ⊆ C x ∧ W x (P x)) →
    (Pairwise fun x y => Disjoint (P x) (C y)) →
    (∀ x y, x ≠ y → c x = c y → Disjoint (C x) (C y)) →
    (Pairwise fun e f => Disjoint (p e) (p f)) →
    (∀ e x, Disjoint (p e) (P x)) → (∀ e, Disjoint (p e) (Q e)) →
    (∀ e x, Disjoint (Q e) (C x)) →
    (∀ e, mms_self_dual (p e ∪ Q e) (Z e)) → (∀ e, Z e (Q e)) →
    (∀ e, Pairwise fun i j => Disjoint (E e i) (E e j)) →
    (∀ e, ¬ ∃ (j : τ) (S T : Option ι → Finset α),
        (∀ x, W x (S (some x)) ∧ W x (T (some x))) ∧ Z e (S none) ∧ Z e (T none) ∧
        (Pairwise fun x y => Disjoint (S x) (S y)) ∧
        (Pairwise fun x y => Disjoint (T x) (T y)) ∧
        Disjoint ((Finset.univ.biUnion S) ∩ E e j) (Finset.univ.biUnion T)) →
    let active := fun (e : β) (x : ι) (L : Finset α) =>
      ∃ i j, i ≠ j ∧ W x (L ∪ (P x ∩ E e i)) ∧ W x (L ∪ (P x ∩ E e j))
    let F := fun (e : β) (x : ι) =>
      ∀ H : Finset α, active e x (p e ∩ H) ∨ active e x (p e \ H)
    ∀ (a : β) (M : δ → Finset ι) (A : Bool → δ → Finset α),
      (∀ b t, Disjoint (A b t) (p a)) →
      (∀ b t x, Disjoint (A b t) (P x)) →
      (∀ t x, c x = true → F a x → x ∈ M t) →
      (∀ t, ∀ x ∉ M t, c x = true →
        Disjoint (C x ∩ Finset.univ.biUnion (A true)) (Finset.univ.biUnion (A false))) →
      (∀ t, ∃ L : Finset τ, L.card ≤ (M t).card ∧ ∀ i ∉ L, ∀ x ∈ M t,
        ∃ S T, S ⊆ C x ∧ T ⊆ C x ∧ W x S ∧ W x T ∧ Disjoint (S ∩ E a i) T ∧
          Disjoint (S ∪ T) (A (!c x) t) ∧
          T ∪ (S ∩ E a i) ⊆ P x ∪ A (c x) t ∧
          (c x = true → ¬ active a x (p a ∩ S))) →
      ∃ g : δ → ι, (∀ t, g t ∉ M t) ∧ ∀ t u, g t = g u →
        ¬ Disjoint (A (!c (g t)) t ∩ C (g t)) (A (!c (g t)) u) := by
  intro size dual own apart paint sep stay pq free guest ready ds bad
  let B : MmsPins.Board ι β α :=
    ⟨C,P,W,c,p,fun _ => ∅,Q,Z,dual,own,apart,paint,sep,stay,pq,free,guest,ready⟩
  dsimp only
  intro a M A avoid stay' core safe p
  exact MmsParallel.profiles (B:=B) (M:=M) (F:=A) size ds (bad a)
    ⟨avoid,stay'⟩ core safe p
