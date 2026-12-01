import AFTD.Prelude
import AFTD.Kb.Tcs.CopWinOfGuardHandoffToInducedPrefix
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopWinFromGuardedRegionWithInducedPrefix
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom

/-!
# pk_free_hole_maximum_gap_guard_handoff

Topic: graphs   Node: 514f042dfc61

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For a connected deep region at an induced k-cycle, let q be the greatest number of consecutive sites an exit can miss. If some run of q sites meets every exit, or the exits missing a selected maximum run have a dominating member among them, k minus three cops win from the original consecutive placement. The degree of freedom in the two orientations permits the useful path and the guard block to be chosen separately.
-/

namespace Op606Gap

def gate {V : Type*} (G : SimpleGraph V) (D : Set V) (a : V) : Prop :=
  a∉D ∧ ∃ x∈D, G.Adj x a

def orientation {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k]
    (f : SimpleGraph.cycleGraph k ↪g G) (n : ℕ) := Op606Rotation.turn f (Op606Rotation.phase k n)

def hits {V : Type*} {G : SimpleGraph V} {k : ℕ} (g : SimpleGraph.cycleGraph k ↪g G)
    (lo : ℕ) (z : V) := ∃ j : Fin k, lo≤j.val ∧ G.Adj z (g j)

private theorem arc_adj {k : ℕ} (a b : Fin k) (h₁ : a.val+1 < k+b.val) (h₂ : b.val+1 < k+a.val) :
    (SimpleGraph.cycleGraph k).Adj a b ↔ a.val+1=b.val ∨ b.val+1=a.val := by
  rw [SimpleGraph.cycleGraph_adj']
  rcases lt_trichotomy a b with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h,Fin.sub_val_of_le h.le]
    have ha : a.val < b.val := h
    omega
  · simp [Fin.sub_val_of_le (le_refl a)]
  · rw [Fin.sub_val_of_le h.le,Fin.coe_sub_iff_lt.mpr h]
    have hb : b.val < a.val := h
    omega

def site {p q k : ℕ} (total : p+q+3=k) (i : Fin (q+1)) : Fin k :=
  ⟨p+2+i.val,by have := i.isLt; omega⟩

def arc {V : Type*} {G : SimpleGraph V} {p q k : ℕ} (total : p+q+3=k)
    (g : SimpleGraph.cycleGraph k ↪g G) : SimpleGraph.pathGraph (q+1) ↪g G where
  toFun i := g (site total i)
  inj' := by
    intro i j h
    have eq := congrArg Fin.val (g.injective h)
    change p+2+i.val=p+2+j.val at eq
    exact Fin.ext (by omega)
  map_rel_iff' := by
    intro i j
    change G.Adj (g (site total i)) (g (site total j)) ↔ _
    rw [g.map_rel_iff,arc_adj,SimpleGraph.pathGraph_adj] <;>
      dsimp [site] <;> have := i.isLt <;> have := j.isLt <;> omega

def mobile (p k : ℕ) : Finset (Fin (k-3)) := Finset.univ.filter fun i => i.val<p

theorem count {p k : ℕ} (le : p≤k-3) : (mobile p k).card=p := by
  let e : ↥(mobile p k) ≃ Fin p := {
    toFun := fun i => ⟨i.val.val,(Finset.mem_filter.mp i.property).2⟩
    invFun := fun j => ⟨⟨j.val,by have := j.isLt; omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  simpa using Fintype.card_congr e

theorem fixed_hit {V : Type*} {G : SimpleGraph V} {k p : ℕ} (g : SimpleGraph.cycleGraph k ↪g G)
    {z : V} (h : hits g (p+3) z) :
    ∃ i∉mobile p k, Op606Rotation.block g i=z ∨ G.Adj (Op606Rotation.block g i) z := by
  obtain ⟨j,hj,ha⟩ := h
  let i : Fin (k-3) := ⟨j.val-3,by have := j.isLt; omega⟩
  have hi : p ≤ i.val := by dsimp [i]; omega
  have eq : (⟨i.val+3,by have := i.isLt; omega⟩ : Fin k)=j :=
    Fin.ext (by change j.val-3+3=j.val; omega)
  exact ⟨i,by simp [mobile,hi],.inr (by simpa only [Op606Rotation.block,eq] using ha.symm)⟩

theorem bring {V : Type*} {G : SimpleGraph V} {k : ℕ} [NeZero k] (hk : 6≤k) (hp : IsPkFree G k)
    (f : SimpleGraph.cycleGraph k ↪g G) (D : Set V) (far : ∀ r∈D, ∀ j, r≠f j ∧ ¬G.Adj r (f j))
    (boundary : ∀ z, gate G D z → ∃ j, G.Adj z (f j)) (s : ℕ)
    (win : ∀ r∈D, CopsCanWinFrom G (k-3) (Op606Rotation.block (orientation f s)) r) :
    ∀ r∈D, CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  let C (n : ℕ) := Op606Rotation.block (Op606Rotation.turn f (Op606Rotation.phase k n))
  have step (n : ℕ) (j : Fin (k-3)) : G.Adj (C n j) (C (n+1) j) := by
    let u : Fin k := ⟨j.val+3,by have := j.isLt; omega⟩
    change G.Adj (f (u+Op606Rotation.phase k n)) (f (u+(Op606Rotation.phase k n+1)))
    rw [f.map_rel_iff, SimpleGraph.cycleGraph_adj',←add_assoc]
    right
    rw [add_sub_cancel_left,Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  have back (m : ℕ) : ∀ n, n+m=s → ∀ r ∈ D, CopsCanWinFrom G (k-3) (C n) r := by
    induction m with
    | zero =>
      intro n hn
      have h : n=s := by omega
      subst n
      exact win
    | succ m ih =>
      intro n hn r hr
      apply CopsCanWinFrom.step _ _ (C (n+1)) (fun j => .inr (step n j))
      intro z hz
      by_cases h : z ∈ D
      · exact ih (n+1) (by omega) z h
      · have e := hz.resolve_left (fun he => h (he ▸ hr))
        obtain ⟨j,hj⟩ := boundary z ⟨h,r,hr,e⟩
        let t : Fin k := Op606Rotation.phase k (n+1)
        have cov := Op606Rotation.boundary_cover hk hp (Op606Rotation.turn f t)
          (fun j => far r hr (j+t)) e ⟨j-t,by change G.Adj z (f (j-t+t)); simpa using hj⟩
        exact Op606Rotation.covered_win (cov.imp (fun _ h => Or.inr h))
  have c0 : C 0 = Op606Rotation.block f := by
    funext j
    change f (_+(0:Fin k)) = _
    simp [Op606Rotation.block]
  simpa only [c0] using back s 0 (by omega)

end Op606Gap

theorem pk_free_hole_maximum_gap_guard_handoff {V : Type*} (G : SimpleGraph V) (hc : G.Connected)
    {k p q : ℕ} [NeZero k] (hk : 6≤k) (pos : 0<p) (size : p+q+3=k)
    (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G) (D : Set V)
    (conn : (G.induce D).Preconnected) (far : ∀ x∈D, ∀ j, x≠f j ∧ ¬G.Adj x (f j))
    (wide : ∀ n z, Op606Gap.gate G D z → Op606Gap.hits (Op606Gap.orientation f n) (p+2) z)
    (n m : ℕ) (a : V) (ha : Op606Gap.gate G D a)
    (miss : ¬Op606Gap.hits (Op606Gap.orientation f m) (p+3) a)
    (choice : (∀ z, Op606Gap.gate G D z → Op606Gap.hits (Op606Gap.orientation f n) (p+3) z) ∨
      n=m ∧ ∀ z, Op606Gap.gate G D z → ¬Op606Gap.hits (Op606Gap.orientation f n) (p+3) z →
        a=z ∨ G.Adj a z) :
    ∀ r∈D, CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  let g := Op606Gap.orientation f m
  let h := Op606Gap.orientation f n
  let F := Op606Gap.arc size g
  have far' (x) (hx : x∈D) (i) := far x hx (Op606Gap.site size i + Op606Rotation.phase k m)
  obtain ⟨x,hx,edge⟩ := ha.2
  have apart (i) : a≠F i := fun eq => (far' x hx i).2 (eq ▸ edge)
  have link (i) : G.Adj a (F i) ↔ i=0 := by
    constructor
    · intro e
      by_contra hn
      have hi : i.val≠0 := fun v => hn (Fin.ext v)
      exact miss ⟨Op606Gap.site size i,by dsimp [Op606Gap.site]; omega,e⟩
    · rintro rfl
      obtain ⟨j,hj,e⟩ := wide m a ha
      have bound : j.val<p+3 := by by_contra! bad; exact miss ⟨j,bad,e⟩
      have eq : j=Op606Gap.site size 0 := Fin.ext (by dsimp [Op606Gap.site]; omega)
      change G.Adj a (g (Op606Gap.site size 0))
      exact eq ▸ e
  let P := Op606Train.grow F a apart link
  let M := Op606Gap.mobile p k
  have card : M.card=p := Op606Gap.count (by omega)
  have hm : M.Nonempty := Finset.card_pos.mp (by omega)
  have contact (z) (hz : Op606Gap.gate G D z) : ∃ j, G.Adj z (f j) := by
    obtain ⟨j,_,hj⟩ := wide n z hz
    exact ⟨j+Op606Rotation.phase k n,hj⟩
  apply Op606Gap.bring hk hp f D far contact n
  apply cop_win_of_guard_handoff_to_induced_prefix G hc hp P D conn (Op606Rotation.block h) M hm (by omega)
  · intro y hy i
    refine Fin.cases ?_ (fun j => ?_) i
    · change y≠a
      exact fun eq => ha.1 (eq ▸ hy)
    · exact (far' y hy j).1
  · intro y hy i
    exact Fin.cases (fun hn => (hn rfl).elim) (fun j _ => (far' y hy j).2) i
  · exact ⟨x,hx,edge.symm⟩
  · intro r hr z e nz
    have hz : Op606Gap.gate G D z := ⟨nz,r,hr,e⟩
    by_cases hit : Op606Gap.hits h (p+3) z
    · exact .inl (Op606Gap.fixed_hit h hit)
    · rcases choice with yes|⟨_,yes⟩
      · exact (hit (yes z hz)).elim
      · exact .inr (yes z hz hit)
  · rcases choice with direct|⟨eq,_⟩
    · exact .inl (fun r hr z e nz => Op606Gap.fixed_hit h (direct z ⟨nz,r,hr,e⟩))
    · subst n
      let b : Fin (k-3) := ⟨p-1,by omega⟩
      have bm : b∈M := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp [b]; omega⟩
      have place : Op606Rotation.block h b=F 0 := by
        apply g.injective.eq_iff.mpr
        exact Fin.ext (by change p-1+3=p+2+0; omega)
      refine .inr ⟨b,bm,.inr (place ▸ ((link 0).mpr rfl).symm),?_⟩
      intro r hr z e nz
      obtain ⟨j,hj,adj⟩ := wide m z ⟨nz,r,hr,e⟩
      by_cases later : p+3≤j.val
      · obtain ⟨i,hi,cov⟩ := Op606Gap.fixed_hit h ⟨j,later,adj⟩
        exact ⟨i,.inl hi,cov⟩
      · have eq : Op606Gap.site size 0=j := Fin.ext (by dsimp [Op606Gap.site]; omega)
        exact ⟨b,.inr rfl,.inr (by rw [place]; change G.Adj (g (Op606Gap.site size 0)) z; rw [eq]; exact adj.symm)⟩
