import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MakerBreakerPrioritySet
import AFTD.Kb.GameTheoryEconomics.MakerBreakerPriorityProductBound
import AFTD.Kb.GameTheoryEconomics.MakerBreakerGuardPrecludesFourClique
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.C

/-!
# maker_breaker_four_clique_reply

Topic: combinatorial_games   Node: 6b3746473541

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

From a loopless board with the degree-product and four-cycle invariants, if the positive subbudget b satisfies 3b≤t and four times the current Maker degree sum is at most b squared, any free Maker edge admits a legal Breaker response preserving both invariants. The response takes t edges or all that remain if fewer are available.
-/

namespace CliqueBreaker
open Finset
variable {n : ℕ}

def fan (x : Fin n) (A : Finset (Fin n)) : Edges n := A.image fun y => s(x,y)

lemma pay (M F F' : Edges n) (b : ℕ) (u v x y : Fin n)
    (sub : F' ⊆ F.erase s(u,v)) (hy : s(x,y) ∈ F')
    (S : Finset (Fin n)) (hs : S ⊆ near (F.erase s(u,v)) x)
    (er : ∀ w ∈ S, s(x,w) ∉ F')
    (best : ∀ w ∈ near (F.erase s(u,v)) x, w ∉ S → b * deg M w ≤ ∑ z ∈ S, deg M z) :
    load M F x + b * deg M y ≤ load (insert s(u,v) M) F' x := by
  let A := univ.filter (fun w => s(x,w) ∉ F)
  have dis : Disjoint A S := by
    apply disjoint_left.mpr
    intro w hw hws
    exact (mem_filter.mp hw).2 (mem_erase.mp ((mem_near ..).mp (hs hws))).2
  have le : A ∪ S ⊆ univ.filter (fun w => s(x,w) ∉ F') := by
    intro w hw
    refine mem_filter.mpr ⟨mem_univ w,?_⟩
    rcases mem_union.mp hw with h1|h1
    · exact fun e => (mem_filter.mp h1).2 (mem_erase.mp (sub e)).2
    · exact er w h1
  have bp := best y ((mem_near ..).mpr (sub hy)) (fun h1 => er y h1 hy)
  calc
    _ ≤ (∑ w ∈ A, deg M w) + ∑ w ∈ S, deg M w := Nat.add_le_add_left bp _
    _ = ∑ w ∈ A ∪ S, deg M w := (sum_union dis).symm
    _ ≤ ∑ w ∈ A ∪ S, deg (insert s(u,v) M) w :=
      sum_le_sum fun w _ => mono (subset_insert _ _) w
    _ ≤ _ := sum_le_sum_of_subset le

lemma loadMono (M F F' : Edges n) (u v x : Fin n) (sub : F' ⊆ F) :
    load M F x ≤ load (insert s(u,v) M) F' x := by
  unfold load
  apply le_trans (sum_le_sum (s:=_) (fun w _ => mono (subset_insert s(u,v) M) w))
  apply sum_le_sum_of_subset
  intro w hw
  exact mem_filter.mpr ⟨mem_univ w, fun e => (mem_filter.mp hw).2 (sub e)⟩

end CliqueBreaker

namespace CliqueBreaker
open Finset
variable {n : ℕ}
lemma control {M F F' : Edges n} {b : ℕ} {u v : Fin n}
    (hc : ctrl b M F) (sub : F' ⊆ F.erase s(u,v))
    (diag : ∀ x y, s(x,y) ∈ F → x ≠ y)
    (budget : ∀ x y, s(x,y) ∈ F' → (x=u ∨ x=v) →
      load M F x + b * deg M y ≤ load (insert s(u,v) M) F' x) :
    ctrl b (insert s(u,v) M) F' := by
  intro x y hy
  have back : s(y,x) ∈ F' := by rw [Sym2.eq_swap]; exact hy
  obtain ⟨hne,old⟩ := mem_erase.mp (sub hy)
  have xy := diag _ _ old
  have h := hc x y old
  have sub' := sub.trans (erase_subset s(u,v) F)
  have ix := loadMono M F F' u v x sub'
  have iy := loadMono M F F' u v y sub'
  have lim := Nat.mul_le_mul (Nat.mul_le_mul_left b (inc M u v x)) (inc M u v y)
  by_cases a : x=u ∨ x=v
  · have z : ¬ (y=u ∨ y=v) := by
      simp only [ne_eq,Sym2.eq_iff] at hne
      grind
    rw [if_pos a,if_neg z,add_zero] at lim
    linarith only [h,lim,iy,budget x y hy a]
  rw [if_neg a,add_zero] at lim
  by_cases c : y=u ∨ y=v
  · rw [if_pos c] at lim
    linarith only [h,lim,ix,budget y x back c]
  rw [if_neg c,add_zero] at lim
  exact lim.trans (h.trans (Nat.add_le_add ix iy))

end CliqueBreaker

namespace CliqueBreaker
open Finset
variable {n : ℕ}

lemma inFan {A : Finset (Fin n)} {y : Fin n} (x : Fin n) (h : y ∈ A) :
    s(x,y) ∈ fan x A := mem_image.mpr ⟨y,h,rfl⟩

def block (M : Edges n) (u v : Fin n) : Edges n :=
  if 0 < deg M u ∧ 0 < deg M v then fan u (near M v) ∪ fan v (near M u) else ∅

lemma cost (M : Edges n) (u v : Fin n) :
    (block M u v).card ≤ 2 * deg M u * deg M v := by
  unfold block
  split
  · next h =>
    have ha := Nat.mul_le_mul_left (deg M u) h.2
    have hb := Nat.mul_le_mul_right (deg M v) h.1
    apply le_trans (card_union_le _ _)
    have hu : (fan u (near M v)).card ≤ deg M v := card_image_le
    have hv : (fan v (near M u)).card ≤ deg M u := card_image_le
    nlinarith only [hu,hv,ha,hb]
  · simp

lemma blocks {M F' : Edges n} {u v : Fin n}
    (h : ∀ z ∈ block M u v, z ∉ F') : cover M F' s(u,v) := by
  intro a b x y he ha hb
  have pa : 0 < deg M a := card_pos.mpr ⟨x,(mem_near ..).mpr ha⟩
  have pb : 0 < deg M b := card_pos.mpr ⟨y,(mem_near ..).mpr hb⟩
  apply h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [block,if_pos ⟨pa,pb⟩]
    exact mem_union_left _ (inFan _ ((mem_near ..).mpr hb))
  · rw [block,if_pos ⟨pb,pa⟩]
    exact mem_union_right _ (inFan _ ((mem_near ..).mpr hb))

lemma supply (P A : Edges n) (t : ℕ) (h : P.card ≤ t) :
    ∃ R ⊆ A, R.card = min t A.card ∧ ∀ z ∈ P, z ∉ A \ R := by
  have hk : (P ∩ A).card ≤ min t A.card := le_min
    ((card_le_card (inter_subset_left ..)).trans h) (card_le_card (inter_subset_right ..))
  obtain ⟨R,sub,hr,hc⟩ := exists_subsuperset_card_eq (show P ∩ A ⊆ A from inter_subset_right) hk (min_le_right _ _)
  exact ⟨R,hr,hc,fun z hz h' => (mem_sdiff.mp h').2 (sub (mem_inter.mpr ⟨hz,(mem_sdiff.mp h').1⟩))⟩
end CliqueBreaker

open CliqueBreaker Finset in
theorem maker_breaker_four_clique_reply {n : ℕ} {M F : Edges n} {u v : Fin n} {t b : ℕ}
    (hb : 0 < b) (ht : 3*b ≤ t) (hg : guardFour M F)
    (hc : ctrl b M F) (hs : 4 * (∑ w, deg M w) ≤ b^2)
    (hd : simple (M ∪ F)) (he : s(u,v) ∈ F) :
    ∃ R ⊆ F.erase s(u,v), R.card = min t (F.erase s(u,v)).card ∧
      ctrl b (insert s(u,v) M) (F.erase s(u,v) \ R) ∧
      guardFour (insert s(u,v) M) (F.erase s(u,v) \ R) := by
  let A := F.erase s(u,v)
  obtain ⟨S,hS,bS,pS⟩ := maker_breaker_priority_set (near A u) (deg M) b
  obtain ⟨T,hT,bT,pT⟩ := maker_breaker_priority_set (near A v) (deg M) b
  let P := (fan u S ∪ fan v T) ∪ block M u v
  have bp : P.card ≤ t := by
    have cs : (fan u S).card ≤ S.card := card_image_le
    have ct : (fan v T).card ≤ T.card := card_image_le
    have cd := (cost M u v).trans (maker_breaker_priority_product_bound hb hc hs he)
    unfold P
    exact (card_union_le _ _).trans
      ((Nat.add_le_add (card_union_le _ _) cd).trans (by omega))
  obtain ⟨R,hr,ht',er⟩ := supply P A t bp
  refine ⟨R,hr,ht',?_,guardStep hd hg he sdiff_subset
    (blocks (fun z hz => er z (mem_union_right _ hz)))⟩
  apply control hc sdiff_subset (fun x y h => hd x y (mem_union_right _ h))
  intro x y h hx
  rcases hx with rfl|rfl
  · exact pay _ _ _ _ _ _ _ _ sdiff_subset h S hS
      (fun w hw => er _ (mem_union_left _ (mem_union_left _ (inFan _ hw)))) pS
  · exact pay _ _ _ _ _ _ _ _ sdiff_subset h T hT
      (fun w hw => er _ (mem_union_left _ (mem_union_right _ (inFan _ hw)))) pT
