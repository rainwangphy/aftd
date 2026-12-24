import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentTwoPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsTwoPrivateCenter
import AFTD.Kb.GameTheoryEconomics.MmsFourTraceCut
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_adjacent_changed_private_reserve

Topic: fair_division   Node: b6040591f727

Provenance: helper lemma. Adjacency transfer for OP-4106, IN-2706. See state/campaigns/subadditive_half_mms/session7.md. Extends the method of mms_adjacent_two_private_reserve to a different pair of private classes.

On any type with decidable equality, two fixed classes with monotone self-dual rules X,Y and two disjoint alternatives with monotone self-dual rules Z₀,Z₁ are given. X wins on the private part of its class in both triples. In the first triple Y and Z₀ win on their private parts too. In the second Z₁ wins on its private part, and Y can win outside X and outside Z₁, possibly with different wins. One of the two triples then works against every four pairwise disjoint test sets. There are a test and two realizations, each consisting of three disjoint wins for the three rules, whose occupied unions have intersection missing that test.
-/

namespace MmsChanging
open Finset MmsAnchor MmsCycle
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α}
variable {A B H K : Finset α} {i j k l : Fin 4}

lemma original (g : Blocked x y z D) :
    mms_self_dual (center x y z) (fun H => mark x y z D (center x y z ∩ H)) := by
  constructor
  · intro S T h w
    exact w.grow (inter_subset_inter Subset.rfl h)
  intro H
  dsimp only
  rw [show center x y z ∩ (center x y z \ H) = center x y z \ H by
    exact inter_eq_right.mpr sdiff_subset]
  constructor
  · intro p q
    refine no_two g inter_subset_left sdiff_subset p q ?_
    simp only [disjoint_left,mem_sdiff,mem_inter]
    grind
  exact (seed g H).resolve_right

lemma merge (g : Blocked x y z D)
    (a : x.W A) (b : x.W B) (e : A ⊆ x.C) (f : B ⊆ x.C)
    (s : H ⊆ center x y z) (t : K ⊆ center x y z)
    (c : mark x y z D H) (d : mark x y z D K)
    (l : Disjoint A H) (m : Disjoint B K)
    (n : Disjoint ((A ∪ H) ∩ D i) (B ∪ K)) : False := by
  obtain ⟨p,pi,v⟩ := core_jump g s c i
  obtain ⟨q,qi,w⟩ := core_jump g.spin (spin_center t) (core_step g t d) i
  have dp := g.dis pi
  have dq := g.dis qi
  obtain ⟨_,v₀,w₀⟩ := g.clean
  apply g.meet i _ _ _ _ _ _ ⟨a,v,w₀,?_,?_,?_⟩ ⟨b,v₀,w,?_,?_,?_⟩
  all_goals
    simp only [disjoint_left,subset_iff,center,own,mem_sdiff,mem_inter,mem_union]
      at dp dq l m e f s t n ⊢
    grind

lemma four (g : Blocked x y z D) (h : Held x u y E) (zu : Disjoint z.C u.C)
    (small : ∀ j, ¬ u.W (E j)) : False := by
  let V : Player α := ⟨center x u y,fun H => flag x u E (center x u y ∩ H),h.project⟩
  obtain ⟨k,a⟩ : ∃ k, ∀ i, i ≠ k → ¬ V.W (D i) := by
    by_cases no : ∃ k, V.W (D k)
    · obtain ⟨k,q⟩ := no
      exact ⟨k,fun i ik b => clash V b q (g.dis ik)⟩
    exact ⟨0,fun i _ b => no ⟨i,b⟩⟩
  let L : Bool → Fin 4 := fun b => if b then 1 else 0
  let R : Bool → Fin 4 := fun b => if b then 3 else 2
  have sep : ∀ b c, L b ≠ R c := by unfold L R; decide
  have dis : Pairwise fun i j => Disjoint (D (k.succAbove i)) (D (k.succAbove j)) :=
    fun _ _ ij => g.dis (Fin.succAbove_right_injective.ne ij)
  have supply (i : Fin 3) (b : Fin 4) :
      ∃ T, (x.W T ∧ T ⊆ x.C) ∧ T ∩ center x y z ⊆ E b ∧
        T ∩ D (k.succAbove i) ⊆ E b := by
    let j := k.succAbove i
    have r := (h.split (D j)).resolve_left (a j (Fin.succAbove_ne k i))
    have p := (h.witness sdiff_subset r).1 b (small b)
    refine ⟨_,⟨(mms_self_dual_local x.dual _).mpr p,inter_subset_left⟩,?_,?_⟩
    all_goals
      simp only [center,disjoint_left,subset_iff,mem_inter,mem_union,mem_sdiff,j] at zu ⊢
      grind
  have hl : Disjoint (E (L false)) (E (L true)) := h.dis (by decide)
  have hr : Disjoint (E (R false)) (E (R true)) := h.dis (by decide)
  obtain ⟨i,S,T,U,W,⟨p,es⟩,⟨q,et⟩,v,w,d,e,r⟩ :=
    mms_four_trace_cut (center x y z) _ (fun S => x.W S ∧ S ⊆ x.C)
      (fun i => D (k.succAbove i)) (fun b => E (L b)) (fun b => E (R b))
      (original g) dis hl hr (fun b c => h.dis (sep b c)) (by
        intro i b c
        obtain ⟨S,p,q,l⟩ := supply i (L b)
        obtain ⟨T,f,v,m⟩ := supply i (R c)
        refine ⟨S,T,p,f,q,v,?_⟩
        have t := h.dis (sep b c)
        simp only [disjoint_left,subset_iff,mem_inter] at t l m ⊢
        grind)
  refine merge (i:=k.succAbove i) g p q es et inter_subset_left inter_subset_left v w
    (d.mono_right inter_subset_right) (e.mono_right inter_subset_right) ?_
  simp only [disjoint_left,mem_union,mem_inter] at r ⊢
  grind

end
end MmsChanging



namespace MmsChanging
open Finset MmsAnchor MmsCycle
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α}
variable {A B H K : Finset α} {i j k l : Fin 4}

lemma matching (h : Held x u y E) (a : u.W (E l)) (n : j ≠ l) : ¬ x.W (E j) := by
  have f : flag x u E (center x u y ∩ E l) := by
    apply (h.split (E l)).resolve_right
    intro t
    obtain ⟨k,kl,_,b⟩ := two_safe x h.dis l l
    apply clash u a ((h.witness sdiff_subset t).2 k b)
    have d := h.dis kl
    simp only [disjoint_left,mem_sdiff,mem_union] at d ⊢
    grind
  have m := h.dis n
  obtain ⟨k,kj,_,c⟩ := two_safe u h.dis j j
  have d := h.dis kj
  intro b
  apply clash x b ((h.witness inter_subset_left f).1 k c)
  simp only [disjoint_left,mem_sdiff,mem_union,mem_inter] at m d ⊢
  grind

lemma three (g : Blocked y x z D) (h : Held x u y E) (zu : Disjoint z.C u.C)
    (a : u.W (E l)) : False := by
  have ex : ∀ l : Fin 4, ∃ j k r : Fin 4, j ≠ l ∧ k ≠ l ∧ r ≠ l ∧
      j ≠ k ∧ j ≠ r ∧ k ≠ r := by decide
  obtain ⟨j,k,r,jl,kl,rl,jk,jr,kr⟩ := ex l
  let V : Player α := ⟨center y x z, fun H => mark y x z D (center y x z ∩ H),original g⟩
  obtain ⟨p,_,_,b⟩ := two_safe V g.dis 0 0
  obtain ⟨q,qp,_,c⟩ := two_safe V g.dis p p
  have m := h.dis jl
  have w : y.W ((u.C \ (u.C \ E l)) ∪ (E j \ x.C)) := by
    refine (h.flip.cut (matching h a jl) (u.C \ E l)).resolve_left ?_
    intro v
    apply clash u a v
    simp only [disjoint_left,mem_union,mem_sdiff] at m ⊢
    grind
  let T := fun i => D i ∩ (E l ∪ E j)
  have force (i t : Fin 4) (v : ¬ V.W (D i)) (tl : t ≠ l) (jt : j ≠ t) :
      u.W (T i ∪ (E t \ x.C)) := by
    by_contra no
    have z₀ := (h.flip.cut (matching h a tl) (T i)).resolve_left no
    have w₁ := (mms_self_dual_local y.dual _).mpr w
    have w₂ := (mms_self_dual_local y.dual _).mpr z₀
    have e := h.dis tl
    have f := h.dis jt
    have r₀ := (seed g (D i)).resolve_left v
    refine locking (i:=i) g sdiff_subset r₀ ?_ w₁ w₂ inter_subset_left inter_subset_left ?_ ?_ ?_
    all_goals
      simp only [disjoint_left,center,T,mem_inter,mem_sdiff,mem_union] at zu e f ⊢
      grind
  have e := h.dis kl
  have f := h.dis rl
  have g₁ := h.dis jk
  have g₂ := h.dis jr
  have n := h.dis kr
  have t := g.dis qp
  apply clash u (force p k b kl jk) (force q r c rl jr)
  simp only [T,disjoint_left,mem_inter,mem_sdiff,mem_union] at e f g₁ g₂ n t ⊢
  grind

lemma step (g : Blocked x y z D) (h : Held x u y E) (zu : Disjoint z.C u.C) : False := by
  by_cases q : ∃ i, u.W (E i)
  · obtain ⟨i,v⟩ := q
    exact three g.turn h zu v
  exact four g h zu (fun i v => q ⟨i,v⟩)

end
end MmsChanging



open MmsAnchor MmsCycle

theorem mms_adjacent_changed_private_reserve {α : Type} [DecidableEq α]
    (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint (C false) (C true) →
    (∀ t, X (A \ (B ∪ C t))) → Y (B \ (C false ∪ A)) →
    Z false (C false \ (A ∪ B)) →
    Z true (C true \ (A ∪ B)) → Y (B \ A) → Y (B \ C true) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  intro a b c sep win v p t₀ q r
  let x : Player α := ⟨A,X,a⟩
  let y : Player α := ⟨B,Y,b⟩
  let z (t) : Player α := ⟨C t,Z t,c t⟩
  by_contra bad
  have ex (t) : ∃ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ j S T U L M N, pack x y (z t) S T U → pack x y (z t) L M N →
        ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
    have no : ¬ ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
        ∃ j S T U L M N, pack x y (z t) S T U ∧ pack x y (z t) L M N ∧
          Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) :=
      fun g => bad ⟨t,g⟩
    obtain ⟨D,u⟩ := not_forall.mp no
    exact ⟨D,(_root_.not_imp.mp u).1,fun j S T U L M N v w f =>
      (_root_.not_imp.mp u).2 ⟨j,S,T,U,L,M,N,v,w,f⟩⟩
  obtain ⟨D,d,m⟩ := ex false
  obtain ⟨E,e,n⟩ := ex true
  have h : Blocked x y (z false) D := ⟨⟨win false,v,p⟩,d,m⟩
  have g : Held x (z true) y E := by
    refine ⟨?_,?_,q,r,e,?_⟩
    · simpa only [own,x,y,z,Finset.union_comm] using win true
    · simpa only [own,x,y,z,Finset.union_comm] using t₀
    rintro j S T U L M N ⟨s,t,u,f₁,f₂,f₃⟩ ⟨l,m,w,g₁,g₂,g₃⟩ v₀
    apply n j S U T L N M ⟨s,u,t,f₃.symm,f₂.symm,f₁.symm⟩ ⟨l,w,m,g₃.symm,g₂.symm,g₁.symm⟩
    rwa [show S ∪ U ∪ T = S ∪ T ∪ U by ac_rfl,show L ∪ N ∪ M = L ∪ M ∪ N by ac_rfl]
  exact MmsChanging.step h g sep
