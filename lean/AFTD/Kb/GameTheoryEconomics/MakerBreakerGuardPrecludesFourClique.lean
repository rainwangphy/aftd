import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerPriorityProductBound

/-!
# maker_breaker_guard_precludes_four_clique

Topic: combinatorial_games   Node: ac3f6a163fb4

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

Suppose every four-cycle in Maker edges M has at least one diagonal outside the union of M with the free edges F, as expressed by guardFour. Then the graph on Maker edges is four-clique-free.
-/

namespace CliqueBreaker
open Finset
variable {n : ℕ}

def simple (P : Edges n) : Prop := ∀ a b, s(a,b) ∈ P → a ≠ b

def guardFour (M F : Edges n) : Prop :=
  ∀ a b c d, s(a,b) ∈ M → s(a,d) ∈ M → s(c,b) ∈ M → s(c,d) ∈ M →
    s(a,c) ∈ M ∪ F → s(b,d) ∈ M ∪ F → False

def cover (M F' : Edges n) (e : Sym2 (Fin n)) : Prop :=
  ∀ a b x y, s(a,b) = e → s(a,x) ∈ M → s(b,y) ∈ M → s(a,y) ∉ F'

lemma flip {P : Edges n} {a b : Fin n} (h : s(a,b) ∈ P) : s(b,a) ∈ P := by
  rw [Sym2.eq_swap]; exact h

lemma shrink {M F F' : Edges n} {e : Sym2 (Fin n)} (he : e ∈ F) (hs : F' ⊆ F.erase e) :
    insert e M ∪ F' ⊆ M ∪ F := by
  intro f h
  rcases mem_union.mp h with ha|ha
  · rcases mem_insert.mp ha with rfl|hb
    · exact mem_union_right _ he
    · exact mem_union_left _ hb
  · exact mem_union_right _ (mem_erase.mp (hs ha)).2

lemma corner {M F F' : Edges n} {e : Sym2 (Fin n)}
    (hc : simple (M ∪ F)) (hg : guardFour M F)
    (he : e ∈ F) (cov : cover M F' e)
    (a b c d : Fin n) (ab : s(a,b)=e)
    (ad : s(a,d) ∈ insert e M) (cb : s(c,b) ∈ insert e M)
    (cd : s(c,d) ∈ M ∪ F) (ac : s(a,c) ∈ insert e M ∪ F')
    (bd : s(b,d) ∈ insert e M ∪ F') (hac : a ≠ c) (hbd : b ≠ d) : False := by
  subst e
  have ad' : s(a,d) ∈ M := (mem_insert.mp ad).resolve_left (by
    simp only [Sym2.eq_iff]; grind)
  have cb' : s(c,b) ∈ M := (mem_insert.mp cb).resolve_left (by
    simp only [Sym2.eq_iff]; grind)
  have ac' := (mem_union.mp ac).resolve_right (cov a b d c rfl ad' (flip cb'))
  have bd' := (mem_union.mp bd).resolve_right (cov b a c d Sym2.eq_swap (flip cb') ad')
  have hcb := hc _ _ (mem_union_left F cb')
  have had := hc _ _ (mem_union_left F ad')
  exact hg a c b d ((mem_insert.mp ac').resolve_left (by simp only [Sym2.eq_iff]; grind))
    ad' (flip cb') ((mem_insert.mp bd').resolve_left (by simp only [Sym2.eq_iff]; grind))
    (mem_union_right M he) cd

lemma guardStep {M F F' : Edges n} {e : Sym2 (Fin n)}
    (hc : simple (M ∪ F)) (hg : guardFour M F)
    (he : e ∈ F) (hs : F' ⊆ F.erase e) (cov : cover M F' e) :
    guardFour (insert e M) F' := by
  intro a b c d ab ad cb cd ac bd
  have sub := shrink (M:=M) he hs
  have hac := hc _ _ (sub ac)
  have hbd := hc _ _ (sub bd)
  have cor := corner hc hg he cov
  rcases mem_insert.mp ab with ha|ha
  · exact cor a b c d ha ad cb (sub (mem_union_left _ cd)) ac bd hac hbd
  rcases mem_insert.mp ad with hd|hd
  · exact cor a d c b hd ab cd (sub (mem_union_left _ cb)) ac (flip bd) hac hbd.symm
  rcases mem_insert.mp cb with hb|hb
  · exact cor c b a d hb cd ab (sub (mem_union_left _ ad)) (flip ac) bd hac.symm hbd
  rcases mem_insert.mp cd with hk|hk
  · exact cor c d a b hk cb ad (sub (mem_union_left _ ab)) (flip ac) (flip bd) hac.symm hbd.symm
  exact hg a b c d ha hd hb hk (sub ac) (sub bd)
end CliqueBreaker

open CliqueBreaker Finset in
theorem maker_breaker_guard_precludes_four_clique {n : ℕ} {M F : Edges n} (hg : guardFour M F) :
    (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).CliqueFree 4 := by
  intro t ht
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp ht.card_eq
  have link (x y : Fin n) (hx : x ∈ ({a,b,c,d} : Finset (Fin n)))
      (hy : y ∈ ({a,b,c,d} : Finset (Fin n))) (ne : x ≠ y) : s(x,y) ∈ M :=
    ((SimpleGraph.fromEdgeSet_adj _).mp (ht.isClique hx hy ne)).1
  exact hg a b c d (link _ _ (by simp) (by simp) ab) (link _ _ (by simp) (by simp) ad)
    (flip (link _ _ (by simp) (by simp) bc)) (link _ _ (by simp) (by simp) cd)
    (mem_union_left _ (link _ _ (by simp) (by simp) ac))
    (mem_union_left _ (link _ _ (by simp) (by simp) bd))
