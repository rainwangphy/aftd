import AFTD.Prelude
import AFTD.Kb.Tcs.ListPartitionNum
import AFTD.Kb.Tcs.CliqueChainGraph
import AFTD.Kb.Tcs.IsDiamondFree
import AFTD.Kb.Tcs.FiveCliqueChainBranchingTwoList
import AFTD.Kb.Tcs.IsListKrColorable

/-!
# square_diamond_five_clique_chain_c5_free_list_partition

Topic: graphs   Node: a0af2b88f9e6

Provenance: formalization of a published result. Source: arXiv:2612.04413, Theorem 11, special case k = 5 and r ≥ 3.

For every finite nonempty simple graph G and every integer r at least 3, if G has no induced diamond, no induced cycle of length 4 or 5, and no induced chain of five r-cliques, then its list r-clique-free partition number equals the ceiling of its clique number divided by (r - 1).
-/

open Finset SimpleGraph
namespace FiveChain
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
  {F : Finset (Finset V)} {r q : ℕ}
set_option maxHeartbeats 800000

def Fits (r : ℕ) (A : Finset V) (c : V → ℕ) := ∀ z, (A.filter (fun v => c v=z)).card < r

omit [Fintype V] [DecidableEq V] in
private lemma capacity (A : Finset V) (c : V → ℕ) (L : Finset ℕ) (h : A.card < L.card*(r-1)) :
    ∃ z ∈ L, (A.filter (fun v => c v=z)).card < r-1 := by
  by_contra! no
  have t := sum_le_sum no
  rw [sum_const,smul_eq_mul,sum_card_fiberwise_eq_card_filter] at t
  exact (not_le.mpr h) (t.trans (card_filter_le _ _))

omit [Fintype V] in
private lemma extendLists (L : V → Finset ℕ) (T : Finset V) (sub : T ⊆ A)
    (c : V → ℕ) (mem : ∀ x, c x ∈ L x) (ok : Fits r (A \ T) c)
    (bound : ∀ x, A.card ≤ (L x).card*(r-1)) :
    ∃ d : V → ℕ, (∀ x, d x ∈ L x) ∧ Fits r A d ∧ ∀ x ∉ T, d x = c x := by
  classical
  induction T using Finset.strongInductionOn generalizing c with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with e|ne
    · exact ⟨c,mem,by simpa [e] using ok,fun _ _ => rfl⟩
    obtain ⟨x,hx⟩ := ne
    let B := A \ T
    have strict : B ⊂ A := ⟨sdiff_subset,fun rev => (mem_sdiff.mp (rev (sub hx))).2 hx⟩
    obtain ⟨z,hz,slack⟩ := capacity B c (L x) ((card_lt_card strict).trans_le (bound x))
    let b := Function.update c x z
    have mb (y) : b y ∈ L y := by
      by_cases yx : y=x
      · subst y; simpa [b] using hz
      simpa [b,yx] using mem y
    have step : Fits r (A \ T.erase x) b := by
      intro v
      have e : A \ T.erase x = insert x B := by
        ext y
        simp only [B,mem_sdiff,mem_erase,mem_insert]
        have := sub hx
        grind
      have bx : x ∉ B := fun p => (mem_sdiff.mp p).2 hx
      have filt : B.filter (fun y => b y=v) = B.filter (fun y => c y=v) := by
        apply filter_congr
        intro y hy
        simp [b,show y ≠ x from fun e => bx (e ▸ hy)]
      rw [e,filter_insert,filt,show b x=z from Function.update_self ..]
      split
      next eq =>
        subst v
        rw [card_insert_of_notMem (fun p => bx (mem_filter.mp p).1)]
        omega
      exact ok v
    obtain ⟨d,md,fd,eq⟩ := ih _ (erase_ssubset hx) ((erase_subset x T).trans sub) b mb step
    refine ⟨d,md,fd,?_⟩
    intro y hy
    rw [eq y (fun p => hy (mem_erase.mp p).2)]
    exact Function.update_of_ne (fun (e : y=x) => hy (e.symm ▸ hx)) _ _

lemma Setup.paint (h : Setup G r F) (large : ∀ A ∈ F, A.card ≤ q*(r-1))
    (L : V → Finset ℕ) (sz : ∀ x, q ≤ (L x).card) (pos : 0 < q) :
    ∃ c : V → ℕ, (∀ x, c x ∈ L x) ∧ ∀ A ∈ F, Fits r A c := by
  classical
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    have hr := h.hr
    rcases F.eq_empty_or_nonempty with eq|ne
    · choose c mc using fun x => card_pos.mp (pos.trans_le (sz x))
      exact ⟨c,mc,by simp [eq]⟩
    by_cases br : Branching F
    · have u := fun A m => h.uniform br (A:=A) m
      have two : 2 ≤ q := by
        obtain ⟨A,m⟩ := ne
        have b := large _ m
        rw [u _ m] at b
        by_contra! k
        have p := Nat.mul_le_mul_right (r-1) (show q ≤ 1 by omega)
        rw [one_mul] at p
        omega
      obtain ⟨_,c,mc,cc⟩ := five_clique_chain_branching_two_list G r hr h.short.diamond
        h.short.square h.short.pent h.forbidden F h.size (fun A m => (h.block A m).edge)
        (fun A m x hx y hy ne z => (h.block A m).close hx hy ne (z:=z)) br L
        (fun x => two.trans (sz x))
      refine ⟨c,mc,?_⟩
      intro A m z
      obtain ⟨x,hx,y,hy,d⟩ := cc A m
      rw [← u A m]
      refine card_lt_card ⟨filter_subset _ _,fun bad => d ?_⟩
      exact (mem_filter.mp (bad hx)).2.trans (mem_filter.mp (bad hy)).2.symm
    unfold Branching at br
    push Not at br
    obtain ⟨A,m,x,leaf⟩ := br
    have sub := erase_subset A F
    obtain ⟨c,mc,cc⟩ := ih _ (erase_ssubset m) (h.sub sub) (fun B b => large _ (sub b))
    have fits : Fits r (A \ A.erase x) c := by
      intro z
      have small : A \ A.erase x ⊆ {x} := by
        intro y yx
        simp only [mem_sdiff,mem_erase] at yx
        exact mem_singleton.mpr (by grind)
      exact (card_le_card ((filter_subset _ _).trans small)).trans_lt (by simp; omega)
    obtain ⟨d,md,fd,eq⟩ := extendLists L _ (erase_subset x A) c mc fits
      (fun y => (large _ m).trans (Nat.mul_le_mul_right _ (sz y)))
    refine ⟨d,md,?_⟩
    intro B b
    by_cases e : B=A
    · exact e.symm ▸ fd
    intro z
    have f : B.filter (fun y => d y=z) = B.filter (fun y => c y=z) := by
      apply filter_congr
      intro y hy
      have p : y ∉ A.erase x := by
        intro u
        obtain ⟨ne,ya⟩ := mem_erase.mp u
        exact leaf y ya ne B b (Ne.symm e) hy
      rw [eq y p]
    rw [f]
    exact cc B (mem_erase.mpr ⟨e,b⟩) z

private lemma enlarge (h : Short G) (s : Finset V) (cl : G.IsClique (s : Set V)) :
    ∃ A : Finset V, s ⊆ A ∧ Block G A := by
  classical
  let W := univ.filter (fun A : Finset V => s ⊆ A ∧ G.IsClique (A : Set V))
  have live : W.Nonempty := ⟨s,mem_filter.mpr ⟨mem_univ _,by rfl,cl⟩⟩
  obtain ⟨A,m,high⟩ := exists_max_image W card live
  obtain ⟨_,sa,ca⟩ := mem_filter.mp m
  refine ⟨A,sa,⟨ca,?_⟩⟩
  intro x hx y hy xy z zx zy
  by_contra za
  have all (v) (hv : v ∈ A) : G.Adj z v := by
    by_cases eq : v=x
    · exact eq.symm ▸ zx
    by_cases e : v=y
    · exact e.symm ▸ zy
    by_contra bad
    exact xy (h.unique ⟨fun (u : z=v) => za (u.symm ▸ hv),bad⟩ zx (ca hv hx eq) zy (ca hv hy e))
  have good : G.IsClique (↑(insert z A) : Set V) := by
    intro u hu v hv uv
    rcases mem_insert.mp hu with rfl|uA <;> rcases mem_insert.mp hv with rfl|vA
    · exact (uv rfl).elim
    · exact all _ vA
    · exact (all _ uA).symm
    exact ca uA vA uv
  have le := high _ (mem_filter.mpr ⟨mem_univ _,sa.trans (subset_insert _ _),good⟩)
  rw [card_insert_of_notMem za] at le
  omega

omit [Fintype V] [DecidableEq V] in
private lemma bounded [Finite V] (G : SimpleGraph V) (hr : 3 ≤ r) (upper : IsListKrColorable G r q) :
    (G.cliqueNum + (r-1) - 1)/(r-1) ≤ listPartitionNum G r := by
  let k := listPartitionNum G r
  have good : IsListKrColorable G r k := Nat.sInf_mem
    (show {n | IsListKrColorable G r n}.Nonempty from ⟨q,upper⟩)
  obtain ⟨c,mc,avoid⟩ := good (fun _ => range k) (by simp)
  obtain ⟨s,cl,sz⟩ := G.exists_isNClique_cliqueNum
  have le (z : ℕ) (_ : z ∈ range k) : (s.filter (fun v => c v=z)).card ≤ r-1 := by
    by_contra! bad
    obtain ⟨t,sub,ct⟩ := exists_subset_card_eq (show r ≤ (s.filter (fun v => c v=z)).card by omega)
    exact avoid z (t:=t) (fun _ hv => (mem_filter.mp (sub hv)).2)
      ⟨cl.subset (show (t:Set V) ⊆ (s:Set V) from fun _ hv => (mem_filter.mp (sub hv)).1),ct⟩
  have h := sum_le_sum le
  rw [sum_card_fiberwise_eq_card_filter,filter_true_of_mem (fun x _ => mc x),sz,
    sum_const,smul_eq_mul,card_range] at h
  change _ ≤ k
  apply Nat.lt_succ_iff.mp
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul]
  omega
end FiveChain

open FiveChain

theorem square_diamond_five_clique_chain_c5_free_list_partition {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (r : ℕ) (hr : 3 ≤ r) (hd : is_diamond_free G) (hs : ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 4) G) (hp : ¬ SimpleGraph.IsIndContained (SimpleGraph.cycleGraph 5) G) (hc : ¬ SimpleGraph.IsIndContained (cliqueChainGraph 5 r) G) : listPartitionNum G r = (G.cliqueNum + (r - 1) - 1) / (r - 1) := by
  classical
  let q := (G.cliqueNum + (r-1) - 1)/(r-1)
  have size : G.cliqueNum ≤ q*(r-1) := by
    have h : (G.cliqueNum + (r-1) - 1)/(r-1) < q+1 := Nat.lt_succ_self _
    rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul] at h
    omega
  have pos : 0 < q := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have h : G.IsClique (↑({v} : Finset V) : Set V) := by simp
    have e := h.card_le_cliqueNum
    rw [card_singleton] at e
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no,zero_mul] at size
    omega
  let F := univ.filter (fun A : Finset V => Block G A ∧ r ≤ A.card)
  have g : Short G := ⟨hd,hs,hp⟩
  have cfg : Setup G r F := ⟨g,hc,hr,fun _ m => (mem_filter.mp m).2.1,
    fun _ m => (mem_filter.mp m).2.2⟩
  have top (A : Finset V) (m : A ∈ F) : A.card ≤ q*(r-1) := by
    have p : G.IsClique (A : Set V) := (cfg.block _ m).edge
    exact p.card_le_cliqueNum.trans size
  have upper : IsListKrColorable G r q := by
    intro L sz
    obtain ⟨c,mc,h⟩ := cfg.paint top L sz pos
    refine ⟨c,mc,?_⟩
    intro z t sub ht
    obtain ⟨A,ta,ba⟩ := enlarge g t ht.isClique
    have m : A ∈ F := mem_filter.mpr ⟨mem_univ _,ba,ht.card_eq ▸ card_le_card ta⟩
    have small := h A m z
    have le : t ⊆ A.filter (fun v => c v=z) := fun _ hv => mem_filter.mpr ⟨ta hv,sub hv⟩
    exact (not_lt_of_ge (ht.card_eq ▸ card_le_card le)) small
  exact le_antisymm (Nat.sInf_le (s:={n | IsListKrColorable G r n}) upper)
    (bounded G hr upper)
