import AFTD.Prelude
import AFTD.Kb.Tcs.TwoConnectedMarkedConnectedSetBalancedGapBound
import AFTD.Kb.Tcs.ConnectedVertexSubsetCountThroughSetOfCard
import AFTD.Kb.Tcs.F

/-!
# two_connected_marked_connected_sets_each_order_lower_bound

Topic: graphs   Node: 386d43ca11c8

Provenance: helper lemma. Multiroot block estimate for arXiv:2612.00029, Conjectures 1 and 51, sections 8.3 and 8.4. The classical st-numbering theorem is proved here from vertex-deletion connectivity.

For each deletion size d from 1 to n, at least max(0,n-l*d) connected induced vertex sets of size n-d contain a prescribed l-element nonempty marked set in a two-connected n-vertex graph.
-/

section
namespace BipolarCut1491
variable {V : Type*} [Fintype V] [DecidableEq V]
theorem removed_card {G : SimpleGraph V} {s t : V} (b : Layout G s t (Fintype.card V))
    {a d : ℕ} (h : a+d ≤ Fintype.card V) : (cutout b.rank a d).card=Fintype.card V-d := by
  classical
  let f := fun v : V => (⟨b.rank v,b.bound v⟩ : Fin (Fintype.card V))
  have fs : Function.Surjective f := by
    intro i
    obtain ⟨v,hv⟩ := b.surj i.val i.isLt
    exact ⟨v,Fin.ext hv⟩
  have fi : Function.Injective f := ((Fintype.bijective_iff_surjective_and_card f).2 ⟨fs,by simp⟩).1
  let D := Finset.univ.filter (fun v => a ≤ b.rank v ∧ b.rank v < a+d)
  have heq : cutout b.rank a d=Dᶜ := by ext; simp [D]; omega
  have hn : D.card=(Finset.Ico a (a+d)).card := by
    apply Finset.card_bij (fun v _ => b.rank v)
    · intro v hv; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hv).2
    · intro x hx y hy eq; exact fi (Fin.ext eq)
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hi
      obtain ⟨v,hv⟩ := b.surj i (by omega)
      exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [hv] using And.intro h1 h2⟩,hv⟩
  rw [heq,Finset.card_compl,hn]
  simp

theorem layout_by_size {G : SimpleGraph V} {s t : V} (b : Layout G s t (Fintype.card V))
    (he : G.Adj s t) (S : Finset V) (hs : s∈S) (d : ℕ) (hpos : 0 < d) (hd : d ≤ Fintype.card V) :
    Fintype.card V-S.card*d ≤ connected_vertex_subset_count_through_set_of_card G S (Fintype.card V-d) := by
  classical
  let A := starts b.rank S s (Fintype.card V) d
  let F := fun a => cutout b.rank a d
  let Y := Finset.univ.filter (fun T : Finset V => T.card=Fintype.card V-d ∧ S⊆T ∧
    (G.induce (T:Set V)).Connected)
  have hinj : Set.InjOn F (A:Set ℕ) := by
    intro a ha x hx eq
    exact (cutout_inj b hpos hpos (starts_spec b.zero hd ha).2.1 (starts_spec b.zero hd hx).2.1 eq).1
  have hs' : A.image F⊆Y := by
    intro T hT
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨h1,h2,h3⟩ := starts_spec b.zero hd ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,removed_card b h2,h3,interval_conn b he h1 hpos h2⟩
  have hcard := Finset.card_le_card hs'
  rw [Finset.card_image_of_injOn hinj] at hcard
  have hY : connected_vertex_subset_count_through_set_of_card G S (Fintype.card V-d)=Y.card := by
    unfold connected_vertex_subset_count_through_set_of_card
    apply congrArg Finset.card
    ext T; simp [Y]
  rw [hY]
  exact (starts_bound _ _ _ hs _ _ hd).trans hcard

theorem by_size {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hsize : 3 ≤ Fintype.card V)
    (hG : G.Connected) (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty) (d : ℕ) (hpos : 0 < d) (hd : d ≤ Fintype.card V) :
    Fintype.card V-S.card*d ≤ connected_vertex_subset_count_through_set_of_card G S (Fintype.card V-d) := by
  classical
  obtain ⟨s,hs⟩ := hs
  obtain ⟨u,v,huv⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card V)
  have other : ∃v : V,s≠v := by
    by_cases h : s=u
    · exact ⟨v,h ▸ huv⟩
    · exact ⟨u,h⟩
  obtain ⟨v,hv⟩ := other
  obtain ⟨w⟩ := hG s v
  have nb : ∃t,G.Adj s t := by
    cases w with
    | nil => exact (hv rfl).elim
    | cons e _ => exact ⟨_,e⟩
  obtain ⟨t,ht⟩ := nb
  have hdel' (v : V) : Conn G ({v}ᶜ : Finset V) := by
    have heq : (({v}ᶜ : Finset V) : Set V)=({v}ᶜ : Set V) := by ext; simp
    change (G.induce _).Connected
    rw [heq]; exact hdel v
  obtain ⟨b⟩ := layout_exists G hdel' s t (G.ne_of_adj ht)
  exact layout_by_size b ht S hs d hpos hd
end BipolarCut1491
end

theorem two_connected_marked_connected_sets_each_order_lower_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hsize : 3 ≤ Fintype.card V)
    (hG : G.Connected) (hdel : ∀v:V,(G.induce ({v}ᶜ : Set V)).Connected)
    (S : Finset V) (hs : S.Nonempty) (d : ℕ) (hpos : 0 < d) (hd : d ≤ Fintype.card V) :
    Fintype.card V-S.card*d ≤ connected_vertex_subset_count_through_set_of_card G S (Fintype.card V-d) := by exact BipolarCut1491.by_size G hsize hG hdel S hs d hpos hd
