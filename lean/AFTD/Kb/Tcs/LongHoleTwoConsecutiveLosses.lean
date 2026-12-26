import AFTD.Prelude
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard

/-!
# long_hole_two_consecutive_losses

Topic: graphs   Node: 58064217e75d

Provenance: helper lemma. OP-4150, arXiv:2001.00477 Conjecture 0.1. Uses the walk method in https://hexagonmath.org/pdf/2612.03129v1, section 2, and the AFTD OP-606 pursuit method.

In a finite connected graph with no induced cycle of order at least c+4, if c positive cops lack a winning strategy there is an induced cycle of order c+3 on which they lose both at robber 0 versus sites 2 through c+1 and at robber 1 versus sites 3 through c+2.
-/

namespace LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {c D : ℕ}
def near (G : SimpleGraph V) (x y : V) : Prop := x = y ∨ G.Adj x y
theorem flip {x y : V} (h : near G x y) : near G y x :=
  h.imp Eq.symm SimpleGraph.Adj.symm

def line (G : SimpleGraph V) (w : ℕ → V) : Prop := ∀ i, near G (w i) (w (i+1))
def lost (G : SimpleGraph V) (c D : ℕ) (w : ℕ → V) (a : ℕ) : Prop :=
  ¬ CopsCanWinFrom G c (fun i => w (a+D+i.val)) (w a)

theorem start (hc : G.Connected) (hl : ¬ HasCopWinStrategy G c) :
    ∃ D : ℕ, ∃ w : ℕ → V, line G w ∧ lost G c D w 0 := by
  let v := hc.nonempty.some
  obtain ⟨r,hr⟩ : ∃ r, ¬ CopsCanWinFrom G c (fun _ => v) r := by
    by_contra! full
    exact hl ⟨_,full⟩
  obtain ⟨p⟩ := hc r v
  refine ⟨p.length,p.getVert,?_,?_⟩
  · intro i
    rcases lt_or_ge i p.length with hi|hi
    · exact .inr (p.adj_getVert_succ hi)
    · exact .inl ((p.getVert_of_length_le hi).trans (p.getVert_of_length_le (by omega)).symm)
  · have e : (fun i : Fin c => p.getVert (0+p.length+i.val)) = (fun _ => v) :=
      funext fun _ => p.getVert_of_length_le (by omega)
    unfold lost
    rwa [e,p.getVert_zero]

theorem run (pos : 0 < D) {w : ℕ → V} (hw : line G w) (l : lost G c D w 0) (n : ℕ) :
    ∃ z : ℕ → V, line G z ∧ ∀ a ≤ n, lost G c D z a := by
  induction n with
  | zero =>
    refine ⟨w,hw,fun a ha => ?_⟩
    rwa [show a=0 by omega]
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain _|d := D
    · omega
    let C := fun i : Fin c => u (d+i.val)
    have ex : ∃ r, near G r (u 0) ∧ ¬ CopsCanWinFrom G c C r := by
      by_contra! full
      refine h 0 (by omega) (.step _ _ C ?_ ?_)
      · intro i
        rw [show 0+(d+1)+i.val = d+i.val+1 by omega]
        exact (hu (d+i.val)).imp_right SimpleGraph.Adj.symm
      · intro r hr
        exact full r (hr.imp_right SimpleGraph.Adj.symm)
    obtain ⟨r,hr,loss⟩ := ex
    let z : ℕ → V := fun i => Nat.casesOn i r u
    refine ⟨z,?_,?_⟩
    · rintro (_|i)
      · exact hr
      · exact hu i
    rintro (_|a) ha
    · have e : (fun i : Fin c => z (0+(d+1)+i.val)) = C := by
        funext i
        rw [show 0+(d+1)+i.val = d+i.val+1 by omega]
      unfold lost
      rw [e]
      exact loss
    · have e : (fun i : Fin c => z (a+1+(d+1)+i.val)) = (fun i => u (a+(d+1)+i.val)) := by
        funext i
        rw [show a+1+(d+1)+i.val = a+(d+1)+i.val+1 by omega]
      unfold lost
      rw [e]
      exact h a (by omega)

theorem short {w : ℕ → V} (hw : line G w) (a : ℕ) (l : lost G c D w a)
    (minimal : ∀ d < D, ¬∃ z : ℕ → V, line G z ∧ lost G c d z 0)
    (j : ℕ) (lo : 2 ≤ j) (hi : j < D+c) : ¬ near G (w a) (w (a+j)) := by
  intro edge
  by_cases dj : D ≤ j
  · apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨j-D,by omega⟩,?_⟩
    dsimp
    rw [show a+D+(j-D)=a+j by omega]
    exact flip edge
  let z : ℕ → V := fun i => if i=0 then w a else w (a+j+(i-1))
  apply minimal (D-j+1) (by omega)
  refine ⟨z,?_,?_⟩
  · intro i
    by_cases e : i=0
    · subst i
      simpa [z] using edge
    simp only [z,if_neg e,if_neg (Nat.succ_ne_zero i)]
    rw [show a+j+(i+1-1) = a+j+(i-1)+1 by omega]
    exact hw _
  · have e : (fun i : Fin c => z (0+(D-j+1)+i.val)) = (fun i => w (a+D+i.val)) := by
      funext i
      unfold z
      rw [if_neg (by omega),show a+j+(0+(D-j+1)+i.val-1)=a+D+i.val by omega]
    unfold lost
    rw [e]
    exact l

theorem turn [Fintype V] (w : ℕ → V) :
    ∃ g : ℕ, 2 ≤ g ∧ ∃ a, a+g ≤ 2*Fintype.card V ∧ near G (w a) (w (a+g)) := by
  let f : Fin (Fintype.card V+1) → V := fun i => w (2*i.val)
  have hn : ¬ Function.Injective f := by
    intro hf
    have card := Fintype.card_le_of_injective f hf
    rw [Fintype.card_fin] at card
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i,j,h,ne⟩ := hn
  have aux (i j : Fin (Fintype.card V+1)) (lt : i < j) (e : f i = f j) :
      ∃ g : ℕ, 2 ≤ g ∧ ∃ a, a+g ≤ 2*Fintype.card V ∧ near G (w a) (w (a+g)) := by
    have : i.val < j.val := lt
    refine ⟨2*j.val-2*i.val,by omega,2*i.val,by omega,.inl ?_⟩
    rw [show 2*i.val+(2*j.val-2*i.val) = 2*j.val by omega]
    exact e
  rcases lt_or_gt_of_ne ne with h'|h'
  · exact aux i j h' h
  · exact aux j i h' h.symm

theorem close {w : ℕ → V} {a g : ℕ} (hw : line G w) (hg : 3 ≤ g)
    (edge : near G (w a) (w (a+g)))
    (mn : ∀ i j, i+2 ≤ j → j ≤ g → j < i+g → ¬ near G (w (a+i)) (w (a+j))) :
    ∃ f : SimpleGraph.cycleGraph (g+1) ↪g G, ∀ i, f i = w (a+i.val) := by
  have step (i : ℕ) (h : i < g) : G.Adj (w (a+i)) (w (a+(i+1))) := by
    have p : near G (w (a+i)) (w (a+(i+1))) := by rw [← Nat.add_assoc]; exact hw _
    refine Or.resolve_left p ?_
    intro e
    by_cases k : i+2 ≤ g
    · apply mn i (i+2) le_rfl k (by omega)
      rw [e, show a+(i+2)=a+(i+1)+1 by omega]
      exact hw _
    · apply mn (i-1) (i+1) (by omega) (by omega) (by omega)
      rw [← e, show a+i=a+(i-1)+1 by omega]
      exact hw _
  have wrap : G.Adj (w (a+0)) (w (a+g)) := by
    rw [Nat.add_zero]
    refine Or.resolve_left edge ?_
    intro e
    apply mn 1 g (by omega) le_rfl (by omega)
    rw [← e]
    exact flip (hw _)
  have up (i j : ℕ) (lt : i<j) (bd : j≤g) :
      w (a+i) ≠ w (a+j) ∧ (G.Adj (w (a+i)) (w (a+j)) ↔ i+1=j ∨ (i=0 ∧ j=g)) := by
    by_cases h : i+1=j
    · subst j
      exact ⟨(step i (by omega)).ne,iff_of_true (step i (by omega)) (.inl rfl)⟩
    by_cases e : i=0 ∧ j=g
    · obtain ⟨rfl,rfl⟩ := e
      exact ⟨wrap.ne,iff_of_true wrap (by omega)⟩
    have no := mn i j (by omega) bd (by omega)
    exact ⟨fun eq => no (.inl eq), iff_of_false (fun adj => no (.inr adj)) (by tauto)⟩
  let f : Fin (g+1) → V := fun i => w (a+i.val)
  have inj : Function.Injective f := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact ((up _ _ h (by omega)).1 e).elim
    · exact Fin.ext h
    · exact ((up _ _ h (by omega)).1 e.symm).elim
  have rel (i j : Fin (g+1)) : G.Adj (f i) (f j) ↔ (SimpleGraph.cycleGraph (g+1)).Adj i j := by
    rw [Op606Canonical.cycle_nat]
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (up _ _ h (by omega)).2.trans (by simp only [Ne,Fin.ext_iff]; omega)
    · have eq := Fin.ext h
      subst j
      exact iff_of_false (G.loopless.irrefl _) (by omega)
    · rw [G.adj_comm]
      exact (up _ _ h (by omega)).2.trans (by simp only [Ne,Fin.ext_iff]; omega)
  exact ⟨{ toFun := f, inj' := inj, map_rel_iff' := by intros; apply rel },fun _ => rfl⟩

end LongHoleTrace

theorem long_hole_two_consecutive_losses {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (c : ℕ) (pc : 1 ≤ c)
    (hh : ¬ HasHoleOfLengthAtLeast G (c+4)) (hl : ¬ HasCopWinStrategy G c) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
      (¬CopsCanWinFrom G c (fun i => f ⟨2+i.val,by omega⟩) (f ⟨0,by omega⟩)) ∧
      (¬CopsCanWinFrom G c (fun i => f ⟨3+i.val,by omega⟩) (f ⟨1,by omega⟩)) := by
  classical
  have ex := LongHoleTrace.start hc hl
  let D := Nat.find ex
  have mn : ∀ d < D, ¬∃ z : ℕ → V, LongHoleTrace.line G z ∧ LongHoleTrace.lost G c d z 0 :=
    fun _ h => Nat.find_min ex h
  obtain ⟨w,hw,l⟩ : ∃ w, LongHoleTrace.line G w ∧ LongHoleTrace.lost G c D w 0 := Nat.find_spec ex
  have two : 2 ≤ D := by
    by_contra! h
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨0,by omega⟩,?_⟩
    dsimp
    rcases (by omega : D=0 ∨ D=1) with e|e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact LongHoleTrace.flip (hw 0)
  obtain ⟨z,hz,loss⟩ := LongHoleTrace.run (by omega : 0<D) hw l (2*Fintype.card V)
  have pair := LongHoleTrace.turn (G:=G) z
  let g := Nat.find pair
  have spec : 2 ≤ g ∧ ∃ a, a+g ≤ 2*Fintype.card V ∧ LongHoleTrace.near G (z a) (z (a+g)) := Nat.find_spec pair
  obtain ⟨lo,a,b,e⟩ := spec
  have bd : D+c ≤ g := le_of_not_gt fun h => LongHoleTrace.short hz a (loss a (by omega)) mn g lo h e
  have best (i j : ℕ) (ij : i+2 ≤ j) (jg : j ≤ g) (lt : j < i+g) :
      ¬LongHoleTrace.near G (z (a+i)) (z (a+j)) := by
    intro bad
    apply Nat.find_min pair (show j-i<g by omega)
    exact ⟨by omega,a+i,by omega,by rw [show a+i+(j-i)=a+j by omega]; exact bad⟩
  have ub : g < c+3 := by
    by_contra! high
    obtain ⟨f,_⟩ := LongHoleTrace.close hz (g := g) (by omega) e best
    exact hh ⟨g+1,by omega,by omega,⟨f⟩⟩
  have de : D=2 := by omega
  have ge : g=c+2 := by omega
  rw [ge] at e best
  rw [de] at loss
  obtain ⟨f,hf⟩ := LongHoleTrace.close hz (g := c+2) (by omega) e best
  refine ⟨f,?_,?_⟩
  · simp only [hf, Nat.add_zero, ← Nat.add_assoc]
    exact loss a (by omega)
  · simp only [hf, ← Nat.add_assoc]
    have l1 := loss (a+1) (by omega)
    unfold LongHoleTrace.lost at l1
    rw [show a+1+2=a+3 by omega] at l1
    exact l1
