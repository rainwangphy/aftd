import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440IndependentAttachmentPacking
import AFTD.Kb.Tcs.Op3440TwoFixedPathsLinearIntersection
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440ShortCyclesTwoVertexCut
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Support

/-!
# op3440_two_fixed_paths_run_product

Topic: graphs   Node: d7ca8c9cfc8e

Provenance: original. Related work: Original partial result for OP-3440, arXiv:2612.14683, Conjecture 1. Refines the interval-pair separator using op3440_independent_attachment_packing. The labels are defined in op3440_two_fixed_paths_linear_intersection.

In a finite simple k-connected graph, k ≥ 2, let P and R be paths of maximum length between their respective prescribed pairs of distinct endpoints. Let S be their set of common vertices and assume |S| < k. Let u and v count the nonempty maximal consecutive runs of vertices outside S on P and on R respectively, including runs at the ends. Equivalently each count is the number of distinct counts of preceding common vertices among the vertices outside S on the respective path. Then 2k ≤ |S|+1+min(u,v)+2uv.
-/

namespace OP3440.Fans.Strong
open SimpleGraph SimpleGraph.Walk Finset Rect Linear
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableEq V] {a b c d x y : V}
  {P : G.Walk a b} {R : G.Walk c d} {k n m r : ℕ} {S A I : Finset V}

def runsOff (P : G.Walk a b) (S : Finset V) : Finset ℕ :=
  (P.support.toFinset \ S).image (label P S)

omit [Fintype V] in
lemma indep_size (r : R.IsPath) (hs : ∀ v ∈ S, v ∈ R.support) (hi : I ⊆ S)
    (h : ∀ u ∈ I, ∀ v ∈ I, pos R v ≠ pos R u + 1) :
    I.card ≤ (S.card + (runsOff R S).card + 1) / 2 := by
  let f := fun x => R.getVert (pos R x + 1)
  have hf (x) (hx : x ∈ I.erase d) : pos R (f x) = pos R x + 1 := by
    obtain ⟨hn,hx⟩ := mem_erase.mp hx
    have hx' := hs _ (hi hx)
    have hn' : pos R x ≠ pos R d := fun e => hn (idx hx' R.end_mem_support e)
    rw [pos_last r] at hn'
    have := pos_bound R hx'
    exact (pos_get r _).trans (min_eq_left (by omega))
  have hin : Set.InjOn f ↑(I.erase d) := by
    intro x hx y hy he
    have h1 := hf _ hx
    rw [he,hf _ hy] at h1
    exact idx (hs _ (hi (mem_erase.mp hx).2)) (hs _ (hi (mem_erase.mp hy).2)) (by omega)
  let J := (I.erase d).image f
  have hsep : J ∩ S ⊆ S \ I := by
    intro v hv
    obtain ⟨hv1,hv2⟩ := mem_inter.mp hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv1
    exact mem_sdiff.mpr ⟨hv2,fun h' => h _ (mem_erase.mp hx).2 _ h' (hf _ hx)⟩
  have hj (x) (hx : x ∈ J) : x ∈ R.support := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact R.getVert_mem_support _
  have he (x) (hx : x ∈ J) : ∃ u ∈ S, pos R x = pos R u + 1 := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    exact ⟨u,hi (mem_erase.mp hu).2,hf _ hu⟩
  have gap (x) (hx : x ∈ J \ S) (y) (hy : y ∈ J \ S) (hl : label R S x = label R S y) :
      ¬pos R x < pos R y := by
    intro hlt
    obtain ⟨hx,hxs⟩ := mem_sdiff.mp hx
    obtain ⟨hy,hys⟩ := mem_sdiff.mp hy
    obtain ⟨u,hu,h1⟩ := he _ hy
    have lx := label_site S (hj _ hx) hxs
    have ly := label_site S (hj _ hy) hys
    rw [← hl] at ly
    exact (lx.between ly r (hs _ hu) (by omega) (by omega)).out hu
  have inj : Set.InjOn (label R S) ↑(J \ S) := by
    intro x hx y hy hl
    have := gap x hx y hy hl
    have := gap y hy x hx hl.symm
    exact idx (hj _ (mem_sdiff.mp hx).1) (hj _ (mem_sdiff.mp hy).1) (by omega)
  have h1 : (J \ S).card ≤ (runsOff R S).card := by
    rw [← card_image_of_injOn inj]
    apply card_le_card
    exact image_mono (label R S) (fun v hv => mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (hj v (mem_sdiff.mp hv).1),(mem_sdiff.mp hv).2⟩)
  have h2 := card_le_card hsep
  rw [card_sdiff_of_subset hi] at h2
  have h3 := card_sdiff_add_card_inter J S
  have h4 : J.card = (I.erase d).card := card_image_of_injOn hin
  have h5 := card_le_card hi
  have h6 : I.card ≤ (I.erase d).card + 1 := by
    by_cases h' : d ∈ I
    · rw [card_erase_of_mem h']; omega
    rw [erase_eq_of_notMem h']; omega
  omega

lemma runs_bound_one (hG : simple_graph_is_k_connected G k) (hk : 2 ≤ k)
    (h : Long P) (r : Long R) (hn : a ≠ b) (hn' : c ≠ d)
    (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (ht : S.card < k) :
    2*k ≤ S.card + 1 + (runsOff R S).card + 2*((runsOff P S).card * (runsOff R S).card) := by
  let n := (S.card + (runsOff R S).card + 1) / 2
  have hw : ∀ v ∈ S, v ∈ R.support := fun _ hh => ((hs _).mp hh).2
  obtain ⟨x,y,q,hq,hd⟩ := heavy_links (n := n) hG hk h r hn hn' hs ht
    (fun _ hi hi' => indep_size r.1 hw hi hi')
  let f := fun i => (label P S (x i),label R S (y i))
  have hx (i) := label_site S (hq i).1 (hq i).2.2.1
  have hy (i) := label_site S (hq i).2.1 (hq i).2.2.2.1
  have hin : Function.Injective f := by
    intro i j he
    by_contra hn
    have h1 : label P S (x i) = label P S (x j) := congrArg Prod.fst he
    have h2 : label R S (y i) = label R S (y j) := congrArg Prod.snd he
    exact no_two h.1 h.2 r.1 r.2 (fun _ hp hr => (hs _).mpr ⟨hp,hr⟩)
      (hx i).in_zone (h1.symm ▸ (hx j).in_zone)
      (hy i).in_zone (h2.symm ▸ (hy j).in_zone)
      (p := q i) (q := q j) (hq i).2.2.2.2 (hq j).2.2.2.2 (hd i j hn)
      (fun he => (hx i).out ((hs _).mpr ⟨(hx i).mem,he.symm ▸ (hy i).mem⟩))
  have hfin : univ.image f ⊆ runsOff P S ×ˢ runsOff R S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (hx i).mem,(hx i).out⟩),mem_image_of_mem _ (mem_sdiff.mpr
      ⟨List.mem_toFinset.mpr (hy i).mem,(hy i).out⟩)⟩
  have hh := card_le_card hfin
  rw [card_image_of_injective _ hin,card_univ,Fintype.card_fin,card_product] at hh
  unfold n at hh
  omega
end OP3440.Fans.Strong

theorem op3440_two_fixed_paths_run_product {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {a b c d : V} (ha : a ≠ b) (hc : c ≠ d)
    (P : G.Walk a b) (hP : P.IsPath) (hm : ∀ Q : G.Walk a b, Q.IsPath → Q.length ≤ P.length)
    (R : G.Walk c d) (hR : R.IsPath) (hn : ∀ Q : G.Walk c d, Q.IsPath → Q.length ≤ R.length)
    (S : Finset V) (hs : ∀ v, v ∈ S ↔ v ∈ P.support ∧ v ∈ R.support) (ht : S.card < k) :
    let u := ((P.support.toFinset \ S).image (OP3440.Linear.label P S)).card
    let v := ((R.support.toFinset \ S).image (OP3440.Linear.label R S)).card
    2*k ≤ S.card + 1 + min u v + 2*(u*v) := by
  let u := (OP3440.Fans.Strong.runsOff P S).card
  let v := (OP3440.Fans.Strong.runsOff R S).card
  change 2*k ≤ S.card + 1 + min u v + 2*(u*v)
  have h1 : 2*k ≤ S.card+1+v+2*(u*v) :=
    OP3440.Fans.Strong.runs_bound_one hG hk ⟨hP,hm⟩ ⟨hR,hn⟩ ha hc hs ht
  have h2 : 2*k ≤ S.card+1+u+2*(v*u) :=
    OP3440.Fans.Strong.runs_bound_one hG hk ⟨hR,hn⟩ ⟨hP,hm⟩ hc ha
      (fun x => (hs x).trans and_comm) ht
  rw [Nat.mul_comm v u] at h2
  omega
