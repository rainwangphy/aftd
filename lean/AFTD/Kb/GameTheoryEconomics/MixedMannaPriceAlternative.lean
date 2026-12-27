import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceRegular
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceColoring
import AFTD.Kb.GameTheoryEconomics.MixedMannaSupportedIsEfficient
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceCellReduction
import AFTD.Kb.GameTheoryEconomics.MixedMannaPriceSquare
import AFTD.Kb.GameTheoryEconomics.MixedMannaOppositeViolations
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaThreeOfCyclicEscape
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaOneChoreType
import AFTD.Kb.GameTheoryEconomics.Ef1PoMixedMannaNonnegative
import AFTD.Kb.GameTheoryEconomics.AllocationBundle

/-!
# mixed_manna_price_alternative

Topic: fair_division   Node: 57a3195a59ee

Provenance: original. Related work: OP-13, arXiv:1807.10684. Structural alternative for three agents in view of the four-item failure of EF1 with fractional efficiency in arXiv:2607.17811, Theorem 4.3.

For every number m and every table of real additive values for three agents on m items at least one of the following holds. First possibility, there exist a strictly positive weight per agent and a complete EF1 allocation in which every item goes to a maximizer of weight times value. Second possibility, there exist a strictly positive weight per agent and a permutation of the agents such that the following entire configuration exists for the table obtained by multiplying each row by its own weight and then permuting the rows. Four complete allocations, indexed by bits a,b, give every item to a maximizing agent. Two distinct items g,c go respectively to 0 when a=1 and 1 when b=1, otherwise to 2. All remaining items have the same owner throughout. Agent 2 values g positively and c negatively. An arrow denotes strict envy persisting under deletion of any one item in either bundle. In 00 there is an arrow from 0 to 1, in 01 one toward 2, and in 10 one from 2. In addition, 11 has an arrow from 1 to 0, or 11 has 1 to 2 and 10 has 2 to 0, or 11 has 2 to 0 and 01 has 1 to 2.
-/

set_option maxHeartbeats 2400000
namespace MannaMesh
open Finset MixedManna MannaSplit

theorem one_rank {m : ℕ} (v : Table m) (S T : Alloc m → I)
    (bad : ∀ A, supports v A → MannaSplit.fails v A (S A) (T A))
    (R : Reln m) (ex : ∀ x, ∃ i, R x i) (hd : ¬ double R)
    (w : Point) (hw : ∀ i, 0 < w i) (opt : best v w R) : oneRank S T R := by
  choose B hB using ex
  let u := rescale v w (Equiv.refl I)
  have fail (A : Alloc m) (ha : fits R A) : fails u A (S A) (T A) :=
    pull_bad v w (Equiv.refl I) hw A (S A) (T A) (bad A (hasWeights v w R A hw opt ha))
  have top (A : Alloc m) (ha : fits R A) (x : Fin m) (i : I) : u i x ≤ u (A x) x :=
    opt x (A x) (ha x) i
  have fixed (A : Alloc m) (ha : fits R A) (x : Fin m) (h : ¬ changes R x) : A x = B x := by
    by_contra ne
    exact h ⟨A x,B x,ha x,hB x,ne⟩
  by_cases h : ∃ g, changes R g
  · obtain ⟨g,hg⟩ := h
    refine ⟨fun i => value (mute u g) B i i,?_⟩
    intro A ha
    have stable (i : I) : value (mute u g) B i i = value (mute u g) A i i := by
      simp only [value,allocation_bundle,sum_filter]
      apply sum_congr rfl
      intro x _
      by_cases hx : x = g
      · simp [mute,hx]
      rw [fixed A ha x (fun hc => hd ⟨x,g,hx,hc,hg⟩)]
    have adjust (i : I) :
        (if A g = i then u i g else 0) = (if A g = i then u (A g) g else 0) := by
      split
      · next e => rw [e]
      rfl
    change value (mute u g) B (S A) (S A) < value (mute u g) B (T A) (T A)
    rw [stable,stable,mute_value,mute_value,adjust,adjust]
    exact MannaWindow.cut u A _ _ (fail A ha) g (top A ha)
  refine ⟨fun i => value u B i i,?_⟩
  intro A ha
  have eq : A = B := funext fun x => fixed A ha x (fun hc => h ⟨x,hc⟩)
  subst A
  refine (fail B hB).1.trans_le (sum_le_sum ?_)
  intro x hx
  have e : B x = T B := (mem_filter.mp hx).2
  simpa only [e] using top B hB x (S B)

end MannaMesh
namespace MannaMesh

theorem ordered_shape {m : ℕ} (v : Table m) (w : Point) (R : Reln m)
    (hf : forest R) (hd : double R) :
    ∃ (g c : Fin m) (e : Equiv.Perm I), g ≠ c ∧
      (∀ i, R g i ↔ i = e 0 ∨ i = e 2) ∧ (∀ i, R c i ↔ i = e 1 ∨ i = e 2) ∧
      (∀ x, x ≠ g → x ≠ c → ¬ changes R x) ∧
      rescale v w e 2 c ≤ rescale v w e 2 g := by
  obtain ⟨g,c,e,gc,G,C,h⟩ := shape R hf hd
  rcases le_total (rescale v w e 2 c) (rescale v w e 2 g) with hle|hle
  · exact ⟨g,c,e,gc,G,C,h,hle⟩
  exact ⟨c,g,(Equiv.swap 0 1).trans e,gc.symm,C,G,fun x xc xg => h x xg xc,hle⟩

theorem square_rainbow (t : Bool → Bool → I)
    (hit : ∀ i : I, ∃ a b d f : Bool, (a = d ∨ b = f) ∧ MannaPrice.tri i (t a b) (t d f)) :
    MannaWindow.rainbow t := by
  have diag (p q : Bool) :
      MannaPrice.tri (t p q) (t (!p) (!q)) (t p (!q)) ∨
      MannaPrice.tri (t p q) (t (!p) (!q)) (t (!p) q) := by
    obtain ⟨a,b,d,f,adj,u,v,w⟩ := hit (t p q)
    have alt : ∀ x y : Bool, x = y ∨ x = !y := by decide
    have A := alt a p
    have B := alt b q
    have D := alt d p
    have F := alt f q
    unfold MannaPrice.tri
    grind only
  exact ⟨diag false false,diag false true⟩

theorem unsafe_rainbow {m : ℕ} (T : Alloc m → I) (R : Reln m)
    (e : Equiv.Perm I) (g c : Fin m) (X : Bool → Bool → Alloc m)
    (gc : g ≠ c) (gg : ∀ a b, X a b g = e (if a then 0 else 2))
    (cc : ∀ a b, X a b c = e (if b then 1 else 2))
    (cover : ∀ A, fits R A → ∃ a b, A = X a b)
    (no : ∀ i, ¬ safe T R i) : MannaWindow.rainbow (fun a b => e.symm (T (X a b))) := by
  apply square_rainbow
  intro i
  have wrong := no (e i)
  unfold safe at wrong
  push Not at wrong
  obtain ⟨A,B,ha,hb,adj,tri⟩ := wrong
  obtain ⟨a,b,rfl⟩ := cover A ha
  obtain ⟨d,f,rfl⟩ := cover B hb
  refine ⟨a,b,d,f,?_,?_⟩
  · by_contra! ne
    have n0 : ∀ x y : Bool, x ≠ y → (if x then 0 else 2 : I) ≠ (if y then 0 else 2) := by
      decide
    have n1 : ∀ x y : Bool, x ≠ y → (if x then 1 else 2 : I) ≠ (if y then 1 else 2) := by
      decide
    exact gc (adj g c (by rw [gg,gg]; exact e.injective.ne (n0 a d ne.1))
      (by rw [cc,cc]; exact e.injective.ne (n1 b f ne.2)))
  have tr : MannaPrice.tri (e.symm (e i)) (e.symm (T (X a b))) (e.symm (T (X d f))) :=
    ⟨e.symm.injective.ne tri.1,e.symm.injective.ne tri.2.1,e.symm.injective.ne tri.2.2⟩
  simpa only [Equiv.symm_apply_apply] using tr

theorem safe_double {m : ℕ} (v : Table m) (noSquare : ¬ mixedSquare v)
    (S T : Alloc m → I)
    (bad : ∀ A, supports v A → MannaSplit.fails v A (S A) (T A))
    (R : Reln m) (ex : ∀ x, ∃ i, R x i) (hf : forest R) (hd : double R)
    (w : Point) (hw : ∀ i, 0 < w i) (opt : best v w R) : ∃ i, safe T R i := by
  by_contra! no
  obtain ⟨g,c,e,gc,G,C,singles,order⟩ := ordered_shape v w R hf hd
  choose f h using ex
  let X : Bool → Bool → Alloc m := fun a b x =>
    if x = g then e (if a then 0 else 2) else if x = c then e (if b then 1 else 2) else f x
  have gg (a b : Bool) : X a b g = e (if a then 0 else 2) := by simp [X]
  have cc (a b : Bool) : X a b c = e (if b then 1 else 2) := by simp [X,gc.symm]
  have xx (a b : Bool) (x : Fin m) (hg : x ≠ g) (hc : x ≠ c) :
      X a b x = f x := by simp [X,hg,hc]
  have fit (a b : Bool) : fits R (X a b) := by
    intro x
    by_cases hg : x = g
    · subst x
      rw [gg,G]
      cases a <;> simp
    by_cases hc : x = c
    · subst x
      rw [cc,C]
      cases b <;> simp
    rw [xx a b x hg hc]
    exact h x
  have cover (A : Alloc m) (ha : fits R A) : ∃ a b, A = X a b := by
    have ag : ∃ a : Bool, A g = e (if a then 0 else 2) := by
      rcases (G _).mp (ha g) with H|H
      · exact ⟨true,H⟩
      exact ⟨false,H⟩
    have ac : ∃ b : Bool, A c = e (if b then 1 else 2) := by
      rcases (C _).mp (ha c) with H|H
      · exact ⟨true,H⟩
      exact ⟨false,H⟩
    obtain ⟨a,ga⟩ := ag
    obtain ⟨b,ca⟩ := ac
    refine ⟨a,b,?_⟩
    funext x
    by_cases hg : x = g
    · rw [hg,gg,ga]
    by_cases hc : x = c
    · rw [hc,cc,ca]
    exact Classical.byContradiction fun ne => singles x hg hc ⟨_,_,ha x,fit a b x,ne⟩
  have cell : MannaWindow.cell (rescale v w e) g c (fun a b => pull e (X a b)) := by
    refine ⟨gc,?_,?_,?_,?_⟩
    · intro a b
      simp [pull,gg]
    · intro a b
      simp [pull,cc]
    · intro a b x hg hc
      simp only [pull,Function.comp_apply,xx _ _ x hg hc]
    intro a b x i
    simp only [pull,rescale,Function.comp_apply,Equiv.apply_symm_apply]
    exact opt x _ (fit a b x) (e i)
  have tri := unsafe_rainbow T R e g c X gc gg cc cover no
  have failures (a b : Bool) := pull_bad v w e hw (X a b) _ _
    (bad _ (hasWeights v w R _ hw opt (fit a b)))
  obtain ⟨hg,hc,pat⟩ := mixed_manna_price_cell_reduction m (rescale v w e) g c
    (fun a b => pull e (X a b)) cell order (fun a b => e.symm (S (X a b)))
    (fun a b => e.symm (T (X a b))) failures tri
  exact noSquare ⟨w,e,g,c,_,hw,cell,hg,hc,pat⟩
end MannaMesh
open MannaMesh MixedManna

theorem mixed_manna_price_alternative (m : ℕ) (v : Fin 3 → Fin m → ℝ) :
    (∃ A, MixedManna.fair v A ∧ MannaMesh.supports v A) ∨ MannaMesh.mixedSquare v := by
  classical
  by_cases hn : ∃ A, fair v A ∧ supports v A
  · exact Or.inl hn
  right
  by_contra noSquare
  obtain ⟨S,T,bad⟩ := labels v hn
  obtain ⟨D,d,F,h⟩ := mixed_manna_price_regular m v
  have hd := h.2.1
  have pos : 0 < d/4 := by positivity
  have usable (s : Point) (hs' : simplex D s) :
      forest (near F (d/4) s) ∧
      ∃ w : Point, (∀ i, 0 < w i) ∧ best v w (near F (d/4) s) := by
    obtain ⟨tree,_,w,hw,top⟩ := h.2.2.2.1 s (in_box hs')
    have sub := subGraph (D:=D) (expand F s s hd (fun i => by simp [pos.le]))
    exact ⟨sub.1 tree,w,hw,sub.2.2 _ _ top⟩
  let L := fun R : Reln m => if e : ∃ i, safe T R i then e.choose else (0:I)
  apply mixed_manna_price_coloring v F h S T _ _ L
  · intro s hs' h2
    obtain ⟨tree,w,hw,top⟩ := usable s hs'
    have e := safe_double v noSquare S T bad _ (MannaMesh.nonempty F s pos) tree h2 w hw top
    simpa only [L,dif_pos e] using e.choose_spec
  · intro s hs'
    obtain ⟨_,w,hw,top⟩ := usable s hs'
    exact bad _ (hasWeights v w _ _ hw top (inside F s pos))
  · intro s hs' h2
    obtain ⟨_,w,hw,top⟩ := usable s hs'
    exact one_rank v S T bad _ (MannaMesh.nonempty F s pos) h2 w hw top
