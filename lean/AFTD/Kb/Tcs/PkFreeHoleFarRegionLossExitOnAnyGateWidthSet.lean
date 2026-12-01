import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleDominatedRegionLossExitOnAnyFourSites
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.M

/-!
# pk_free_hole_far_region_loss_exit_on_any_gate_width_set

Topic: graphs   Node: ec0a01a1a214

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1. Strengthens the maximum-gap guard handoff to arbitrary sets of the given width.

Let R be a connected far region at an induced k-cycle in a connected graph without an induced path on k vertices. Every gate leaving R has a cycle contact. Let a be one such gate. After a rotation all its contacts lie among the first w cycle sites, and it touches the last of these, where w is at least four. If the usual k−3 consecutive cops can lose against a robber in R, every prescribed set of w cycle sites contains all the cycle contacts of another gate z different from and nonadjacent to a.
-/

namespace Op606Width

theorem query {V : Type*} {G : SimpleGraph V} {k d : Nat} [NeZero k] (hk : 6≤k)
    (hc : G.Connected) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected)
    (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ z, Op606Gap.gate G R z → ∃ i, G.Adj z (f i))
    (P : SimpleGraph.pathGraph (d+1) ↪g G)
    (apart : ∀ x∈R, ∀ i, x≠P i) (past : ∀ x∈R, ∀ i, i≠0 → ¬G.Adj x (P i))
    (meet : ∃ x∈R, G.Adj (P 0) x) (touch : ∃ i, G.Adj (P 0) (f i))
    (W : Finset (Fin k)) (four : 4≤W.card) (total : d+W.card=k+1)
    (r : V) (hr : r∈R) (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) :
    ∃ q, Op606Gap.gate G R q ∧ q≠P 0 ∧ ¬G.Adj (P 0) q ∧ ∀ i, G.Adj q (f i) → i∈W := by
  classical
  obtain ⟨S,sub,card⟩:=Finset.exists_subset_card_eq four
  obtain ⟨s,C,move,⟨b,atTip⟩,sites⟩:=Op606FourSites.deploy hk f (P 0) touch S card
  let F : Finset (Fin k):=Wᶜ
  have select (j : ↥F) : ∃ i, C i=f j.val := by
    apply sites
    exact fun h => (Finset.mem_compl.mp j.property) (sub h)
  choose pick place using select
  have inj : Function.Injective pick := by
    intro i j eq
    apply Subtype.ext
    exact f.injective ((place i).symm.trans ((congrArg C eq).trans (place j)))
  let fixed:=Finset.univ.image pick
  let M:=fixedᶜ
  have count : M.card=W.card-3 := by
    have fc : F.card=k-W.card := by simp [F,Finset.card_compl]
    have len : fixed.card=F.card := by
      simpa [fixed,Finset.card_image_of_injective _ inj]
    have wk : W.card≤k := by simpa using Finset.card_le_univ W
    simp only [M,Finset.card_compl,Fintype.card_fin,len,fc]
    omega
  have mobile : b∈M := by
    rw [show M=fixedᶜ by rfl,Finset.mem_compl]
    intro h
    obtain ⟨j,_,eq⟩:=Finset.mem_image.mp h
    obtain ⟨x,hx,e⟩:=meet
    have same : P 0=f j.val := atTip.symm.trans ((congrArg C eq).symm.trans (place j))
    exact (far x hx j.val).2 (same ▸ e.symm)
  by_contra no
  have cover (x) (hx : x∈R) (z) (e : G.Adj x z) (out : z∉R) :
      ∃ i, (i∉M ∨ i=b) ∧ (C i=z ∨ G.Adj (C i) z) := by
    by_cases tipCovers : P 0=z ∨ G.Adj (P 0) z
    · exact ⟨b,.inr rfl,by simpa only [atTip] using tipCovers⟩
    push_neg at tipCovers
    by_contra! bad
    apply no
    refine ⟨z,⟨out,x,hx,e⟩,Ne.symm tipCovers.1,tipCovers.2,?_⟩
    intro i hit
    by_contra outside
    let j : ↥F:=⟨i,Finset.mem_compl.mpr outside⟩
    have inF : pick j∈fixed := Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
    have notM : pick j∉M := fun hm => (Finset.mem_compl.mp hm) inF
    exact (bad (pick j) (.inl notM)).2 ((place j) ▸ hit.symm)
  have win : ∀ x∈R, CopsCanWinFrom G (k-3) C x := by
    apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P R conn C M ⟨b,mobile⟩ (by omega)
      apart past meet
    · intro x hx z e out
      obtain ⟨i,hi,v⟩:=cover x hx z e out
      rcases hi with fixed|rfl
      · exact .inl ⟨i,fixed,v⟩
      · exact .inr (atTip ▸ v)
    · exact .inr ⟨b,mobile,.inl atTip.symm,cover⟩
  apply lose
  apply Op606Gap.bring hk hp f R far boundary s.val _ r hr
  rw [Op606Gap.orientation,Op606FourSites.phase_eq hk s]
  intro x hx
  apply CopsCanWinFrom.step _ _ C move
  intro z step
  by_cases hz : z∈R
  · exact win z hz
  obtain ⟨i,_,h⟩:=cover x hx z (step.resolve_left (fun eq => hz (eq ▸ hx))) hz
  exact Op606Rotation.covered_win ⟨i,h⟩

end Op606Width

namespace Op606Width

theorem component_step {V : Type*} (G : SimpleGraph V) {k : Nat} (hk : 6≤k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (R : Set V)
    (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i)) (a : V) (out : a∉R)
    (touch : ∃ i, G.Adj a (f i)) (inside : ∀ i, G.Adj a (f i) → i.val<5)
    (u v w : V) (hu : u∈R) (hv : v∈R) (hw : w∈R) (au : G.Adj a u)
    (av : ¬G.Adj a v) (aw : ¬G.Adj a w) (uv : G.Adj u v) (vw : G.Adj v w) : G.Adj u w := by
  by_contra uw
  have wu : w≠u := by rintro rfl; exact aw au
  have wa : w≠a := by rintro rfl; exact out hw
  have va : v≠a := by rintro rfl; exact out hv
  have ua:=au.symm
  have vu:=uv.symm
  have wv:=vw.symm
  have wa' : ¬G.Adj w a := fun e => aw e.symm
  have va' : ¬G.Adj v a := fun e => av e.symm
  have wu' : ¬G.Adj w u := fun e => uw e.symm
  let P : SimpleGraph.pathGraph 4 ↪g G := {
    toFun:=![w,v,u,a]
    inj':=by
      intro i j eq
      have := au.ne
      have := uv.ne
      have := vw.ne
      fin_cases i <;> fin_cases j <;> simp_all
    map_rel_iff':=by
      intro i j
      change G.Adj (![w,v,u,a] i) (![w,v,u,a] j) ↔ _
      fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj] }
  have apart (i : Fin 4) (j : Fin k) : P i≠f j := by
    fin_cases i
    · exact (far w hw j).1
    · exact (far v hv j).1
    · exact (far u hu j).1
    · exact fun eq => (far u hu j).2 (eq ▸ au.symm)
  have onlyEnd (i : Fin 4) (j : Fin k) (e : G.Adj (P i) (f j)) : i=3 := by
    fin_cases i
    · exact ((far w hw j).2 e).elim
    · exact ((far v hv j).2 e).elim
    · exact ((far u hu j).2 e).elim
    · rfl
  obtain ⟨j,hj,e⟩:=pk_free_hole_tail_attachment_outside_short_arc G (by decide : 0<4)
    (by omega) hp f P apart 3 (by decide) onlyEnd touch
  exact (not_lt_of_ge hj) (inside j e)

end Op606Width

theorem pk_free_hole_five_site_gate_missing_components_are_modules {V : Type*} (G : SimpleGraph V)
    {k : Nat} (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (a : V) (out : a∉R) (touch : ∃ i, G.Adj a (f i)) (inside : ∀ i, G.Adj a (f i) → i.val<5)
    (D : Set V) (sub : D⊆R) (conn : (G.induce D).Preconnected) (miss : ∀ x∈D, ¬G.Adj a x)
    (u : V) (hu : u∈R) (au : G.Adj a u) (meet : ∃ v∈D, G.Adj u v) : ∀ w∈D, G.Adj u w := by
  have pass {v w : D} (p : (G.induce D).Walk v w) : G.Adj u v.val → G.Adj u w.val := by
    induction p with
    | nil => exact id
    | @cons x y z e tail ih =>
      intro ux
      apply ih
      exact Op606Width.component_step G hk hp f R far a out touch inside u x.val y.val hu
        (sub x.property) (sub y.property) au (miss _ x.property) (miss _ y.property) ux e
  obtain ⟨v,hv,uv⟩:=meet
  intro w hw
  exact pass ((conn ⟨v,hv⟩ ⟨w,hw⟩).some) uv

theorem pk_free_hole_far_region_loss_exit_on_any_gate_width_set {V : Type*}
    (G : SimpleGraph V) (hc : G.Connected) {k p q : Nat} [NeZero k] (hk : 6≤k)
    (pos : 0<p) (size : p+q+3=k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (conn : (G.induce R).Preconnected) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ z, Op606Gap.gate G R z → ∃ j, G.Adj z (f j))
    (m : Nat) (a : V) (gate : Op606Gap.gate G R a)
    (hit : Op606Gap.hits (Op606Gap.orientation f m) (p+2) a)
    (miss : ¬Op606Gap.hits (Op606Gap.orientation f m) (p+3) a)
    (W : Finset (Fin k)) (ws : W.card=p+3) (r : V) (hr : r∈R)
    (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r) :
    ∃ z, Op606Gap.gate G R z ∧ z≠a ∧ ¬G.Adj a z ∧ ∀ i, G.Adj z (f i) → i∈W := by
  let g:=Op606Gap.orientation f m
  let F:=Op606Gap.arc size g
  have far' (x) (hx : x∈R) (i) := far x hx (Op606Gap.site size i + Op606Rotation.phase k m)
  obtain ⟨x,hx,edge⟩:=gate.2
  have apart (i) : a≠F i := fun eq => (far' x hx i).2 (eq ▸ edge)
  have link (i) : G.Adj a (F i) ↔ i=0 := by
    constructor
    · intro e
      by_contra hn
      have hi : i.val≠0 := fun v => hn (Fin.ext v)
      exact miss ⟨Op606Gap.site size i,by dsimp [Op606Gap.site]; omega,e⟩
    · rintro rfl
      obtain ⟨j,hj,e⟩:=hit
      have bound : j.val<p+3 := by by_contra! bad; exact miss ⟨j,bad,e⟩
      have eq : j=Op606Gap.site size 0 := Fin.ext (by dsimp [Op606Gap.site]; omega)
      change G.Adj a (g (Op606Gap.site size 0))
      simpa only [eq] using e
  let P:=Op606Train.grow F a apart link
  apply Op606Width.query hk hc hp f R conn far boundary P _ _ ⟨x,hx,edge.symm⟩
    (boundary a gate) W (by omega) (by omega) r hr lose
  · intro y hy i
    refine Fin.cases ?_ (fun j => ?_) i
    · change y≠a
      exact fun eq => gate.1 (eq ▸ hy)
    · exact (far' y hy j).1
  · intro y hy i
    exact Fin.cases (fun hn => (hn rfl).elim) (fun j _ => (far' y hy j).2) i
