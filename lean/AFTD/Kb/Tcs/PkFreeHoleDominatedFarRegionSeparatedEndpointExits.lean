import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberSeparatedEndpointExits
import AFTD.Kb.Tcs.PkFreeHoleFourSiteGateComplete
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_dominated_far_region_separated_endpoint_exits

Topic: graphs   Node: 2fa6fed66ab8

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

Let the robber occupy a connected far region of an induced k-hole which has a dominating vertex and whose boundary touches the hole. Starting with k minus three cops on consecutive sites, capture follows if no edge joins a neighbor of the starting robber private to the first occupied site to one private to the last. The dominating vertex may lie outside the region. An endpoint-private boundary gate automatically dominates the entire far region.
-/

namespace Op606Independent

theorem endpoint_complete {V : Type*} (G : SimpleGraph V) {n : ℕ} (hp : IsPkFree G (n+5))
    (f : SimpleGraph.cycleGraph (n+5) ↪g G) (D : Set V) (conn : (G.induce D).Preconnected)
    (far : ∀ x∈D, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (s : Fin (n+2)) (endpt : s.val=0 ∨ s.val=n+1) (y : V) (meet : ∃ x∈D, G.Adj x y)
    (yc : ∀ i : Fin (n+2), G.Adj y (occupiedPath f i) ↔ i=s) :
    ∀ x∈D, G.Adj y x := by
  obtain ⟨x,hx,xy⟩ := meet
  have out (i) : y≠f i := fun eq => (far x hx i).2 (eq ▸ xy)
  let v : Fin (n+5) := ⟨s.val+3,by have:=s.isLt; omega⟩
  have touch : G.Adj y (f v) := (yc s).mpr rfl
  have only (t : Fin (n+5)) (high : 3≤t.val) (adj : G.Adj y (f t)) : t=v := by
    let i : Fin (n+2) := ⟨t.val-3,by have:=t.isLt; omega⟩
    have e : (⟨i.val+3,by have:=i.isLt; omega⟩ : Fin (n+5))=t := Fin.ext (by dsimp [i]; omega)
    have h : G.Adj y (occupiedPath f i) := by change G.Adj y (f _); rw [e]; exact adj
    have z:=congrArg Fin.val ((yc i).mp h)
    apply Fin.ext; dsimp [v,i] at z ⊢; omega
  rcases endpt with front|back
  · apply pk_free_hole_four_site_gate_complete G (by omega) hp f D conn far y out ⟨v,touch⟩ _ ⟨x,hx,xy.symm⟩
    intro j h
    by_contra! bad
    have e:=congrArg Fin.val (only j (by omega) h)
    dsimp [v] at e; omega
  let rot := Op606Rotation.turn f (⟨n+4,by omega⟩ : Fin (n+5))
  let last : Fin (n+5) := ⟨n+4,by omega⟩
  have asLast : v=last := Fin.ext (by dsimp [v,last]; omega)
  have rf (j) : rot j=f (j+last) := rfl
  apply pk_free_hole_four_site_gate_complete G (by omega) hp rot D conn
    (fun x hx j => far x hx (j+last)) y (fun j => out (j+last))
    ⟨0,by rw [rf,zero_add,←asLast]; exact touch⟩ _ ⟨x,hx,xy.symm⟩
  intro j adj
  by_contra! bad
  have modEq : (j+last).val=j.val-1 := by
    rw [Fin.val_add]; change (j.val+(n+4))%(n+5)=j.val-1
    have h : j.val+(n+4)=(j.val-1)+(n+5) := by omega
    rw [h,Nat.add_mod_right,Nat.mod_eq_of_lt (by have:=j.isLt; omega)]
  have eq := congrArg Fin.val ((only (j+last) (by omega) adj).trans asLast)
  change (j+last).val=n+4 at eq
  have := j.isLt; omega

end Op606Independent

theorem pk_free_hole_dominated_far_region_separated_endpoint_exits {V : Type*} (G : SimpleGraph V)
    (hc : G.Connected) (k : ℕ) (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (D : Set V) (conn : (G.induce D).Preconnected) (far : ∀ x∈D, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ x∈D, ∀ y, G.Adj x y → y∉D → ∃ i, G.Adj y (f i))
    (d : V) (dom : ∀ x∈D, d=x ∨ G.Adj d x) (r : V) (rd : r∈D)
    (sep : ∀ x y, G.Adj r x → G.Adj r y →
      (∀ i, G.Adj x (Op606Rotation.block f i) ↔ i.val=0) →
      (∀ i, G.Adj y (Op606Rotation.block f i) ↔ i.val+1=k-3) → ¬G.Adj x y) :
    CopsCanWinFrom G (k-3) (Op606Rotation.block f) r := by
  obtain ⟨n,eq⟩ : ∃ n, k=n+5 := ⟨k-5,by omega⟩
  subst k
  apply Op606Independent.from_region G hc n hp (Op606Independent.occupiedPath f) r (fun t => far r rd _) D rd d dom
  · intro x hx z xz zo
    obtain ⟨i,h⟩ := Op606Rotation.boundary_cover hk hp f (far x hx) xz (boundary x hx z xz zo)
    exact ⟨i,h.symm⟩
  · exact Op606Independent.endpoint_complete G hp f D conn far
  · intro x y rx ry px py
    apply sep x y rx ry px
    intro i; exact (py i).trans (by omega)
