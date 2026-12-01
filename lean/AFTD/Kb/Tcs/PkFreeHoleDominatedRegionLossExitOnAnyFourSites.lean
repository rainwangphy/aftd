import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleSingletonDeepRobberDegreeBelowTwiceLength
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeHoleMaximumGapGuardHandoff
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_dominated_region_loss_exit_on_any_four_sites

Topic: graphs   Node: e18fa4f65c92

Provenance: helper lemma. Structural lemma for OP-606, arXiv:2610.36290, Conjecture 1.1. Rotate to put the departing cop at the last site and order the four vacant sites. Shift three intervals of cops by one site to occupy every site outside the four and enter p. The rotated state has a losing reply outside R.

In a graph without an induced path on k vertices, let k be at least six and fix an induced k-cycle. Let R be any set of vertices outside the cycle with no cycle neighbors. Every vertex outside R adjacent to a member of R has a cycle neighbor. Suppose k−3 cops on the cycle sites 3 through k−1 lose against some robber in R. For every set S of four cycle sites and every vertex p with a cycle neighbor that dominates R, there exists a boundary vertex q outside R and the closed neighborhood of p. Its nonempty cycle neighborhood lies in S.
-/

namespace Op606FourSites

def destination (a b c d x : Nat) :=
  if x<a then x else if x<b then x+1 else if x≤c then x-1 else if x<d then x else x+1

def origin (a b c d y : Nat) :=
  if y<a then y else if y<b then y-1 else if y<c then y+1 else if y<d then y else y-1

theorem land {k a b c d x : Nat} (ab : a<b) (bc : b<c) (cd : c<d) (dk : d<k)
    (small : x<k-1) :
    destination a b c d x<k ∧
      (destination a b c d x=x ∨ destination a b c d x+1=x ∨ destination a b c d x=x+1) := by
  unfold destination
  split_ifs <;> omega

theorem from_site {k a b c d y : Nat} (ab : a<b) (bc : b<c) (cd : c<d) (dk : d<k)
    (yk : y<k) (h : y≠a ∧ y≠b ∧ y≠c ∧ y≠d) :
    let x:=origin a b c d y
    x<k-1 ∧ (x<b-1 ∨ b+1<x) ∧ destination a b c d x=y := by
  dsimp only
  unfold origin
  split_ifs <;> unfold destination <;> split_ifs <;> omega

theorem subval {k : Nat} {x y : Fin k} (le : y.val≤x.val) : (x-y).val=x.val-y.val := by
  rw [Fin.val_sub,show k-y.val+x.val=(x.val-y.val)+k by have:=y.isLt; omega,
    Nat.add_mod_right,Nat.mod_eq_of_lt (by have:=x.isLt; omega)]

theorem near {V : Type*} {G : SimpleGraph V} {k : Nat} (f : SimpleGraph.cycleGraph k ↪g G)
    {x y : Fin k} (h : y.val=x.val ∨ y.val+1=x.val ∨ y.val=x.val+1) :
    f y=f x ∨ G.Adj (f x) (f y) := by
  rcases h with h|h|h
  · exact .inl (congrArg f (Fin.ext h))
  · exact .inr (f.map_rel_iff.mpr (SimpleGraph.cycleGraph_adj'.mpr
      (.inl (by rw [subval (by omega)]; omega))))
  · exact .inr (f.map_rel_iff.mpr (SimpleGraph.cycleGraph_adj'.mpr
      (.inr (by rw [subval (by omega)]; omega))))

def address {k : Nat} (shift : Fin k) (i : Fin (k-3)) : Fin k :=
  ⟨i.val+3,by have:=i.isLt; omega⟩+shift

theorem available {k b : Nat} [NeZero k] (positive : 0<b) (bk : b+1<k) (x : Fin k)
    (outside : x.val<b-1 ∨ b+1<x.val) :
    ∃ i : Fin (k-3), address (⟨b-1,by omega⟩ : Fin k) i=x := by
  let s : Fin k:=⟨b-1,by omega⟩
  have room : 3≤(x-s).val := by
    change 3≤(k-(b-1)+x.val)%k
    rcases outside with h|h
    · rw [Nat.mod_eq_of_lt (by have:=x.isLt; omega)]
      omega
    · have eq : k-(b-1)+x.val=(x.val-(b-1))+k := by omega
      rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by have:=x.isLt; omega)]
      omega
  refine ⟨⟨(x-s).val-3,by have:=(x-s).isLt; omega⟩,?_⟩
  unfold address
  have eq : (⟨(x-s).val-3+3,by have:=(x-s).isLt; omega⟩ : Fin k)=x-s := Fin.ext (by dsimp; omega)
  change _+s=x
  rw [eq,sub_add_cancel]

theorem ordered_deploy {V : Type*} (G : SimpleGraph V) {k : Nat} [NeZero k] (hk : 6≤k)
    (f : SimpleGraph.cycleGraph k ↪g G) (p : V) (depart : G.Adj p (f ⟨k-1,by omega⟩))
    (a b c d : Nat) (ab : a<b) (bc : b<c) (cd : c<d) (dk : d<k) :
    ∃ (s : Fin k) (D : Fin (k-3) → V),
      (∀ i, D i=(Op606Rotation.block (Op606Rotation.turn f s)) i ∨
        G.Adj ((Op606Rotation.block (Op606Rotation.turn f s)) i) (D i)) ∧
      (∃ i, D i=p) ∧ ∀ y : Fin k, y.val≠a ∧ y.val≠b ∧ y.val≠c ∧ y.val≠d → ∃ i, D i=f y := by
  classical
  let s : Fin k:=⟨b-1,by omega⟩
  let last : Fin k:=⟨k-1,by omega⟩
  let C:=Op606Rotation.block (Op606Rotation.turn f s)
  let step (x : Fin k) : V := if h : x.val=k-1 then p else
    f ⟨destination a b c d x.val,(land ab bc cd dk (by have:=x.isLt; omega)).1⟩
  let D (i : Fin (k-3)) := step (address s i)
  have leg (i : Fin (k-3)) : D i=C i ∨ G.Adj (C i) (D i) := by
    change step (address s i)=f (address s i) ∨ G.Adj (f (address s i)) (step (address s i))
    by_cases e : (address s i).val=k-1
    · have ex : address s i=last := Fin.ext e
      right
      change G.Adj (f (address s i)) (step (address s i))
      rw [ex]
      simpa [step,last] using depart.symm
    · have xy:=land ab bc cd dk (x:=(address s i).val) (by have:=(address s i).isLt; omega)
      change step (address s i)=f (address s i) ∨ G.Adj (f (address s i)) (step (address s i))
      simp only [step,dif_neg e]
      exact near f xy.2
  have atp : ∃ i, D i=p := by
    obtain ⟨i,hi⟩:=available (k:=k) (b:=b) (by omega) (by omega) last (Or.inr (by dsimp [last]; omega))
    refine ⟨i,?_⟩
    change step (address s i)=p
    rw [hi]; simp [step,last]
  have atsite (y : Fin k) (miss : y.val≠a ∧ y.val≠b ∧ y.val≠c ∧ y.val≠d) :
      ∃ i, D i=f y := by
    obtain ⟨small,outside,eq⟩:=from_site ab bc cd dk y.isLt miss
    let x : Fin k:=⟨origin a b c d y.val,by omega⟩
    obtain ⟨i,hi⟩:=available (k:=k) (b:=b) (by omega) (by omega) x outside
    refine ⟨i,?_⟩
    change step (address s i)=f y
    rw [hi]
    simp only [step,dif_neg (show x.val≠k-1 by exact ne_of_lt small)]
    exact congrArg f (Fin.ext eq)
  exact ⟨s,D,leg,atp,atsite⟩

theorem deploy {V : Type*} {G : SimpleGraph V} {k : Nat} [NeZero k] (hk : 6≤k)
    (f : SimpleGraph.cycleGraph k ↪g G) (p : V) (touch : ∃ i, G.Adj p (f i))
    (S : Finset (Fin k)) (card : S.card=4) :
    ∃ (s : Fin k) (D : Fin (k-3) → V),
      (∀ i, D i=(Op606Rotation.block (Op606Rotation.turn f s)) i ∨
        G.Adj ((Op606Rotation.block (Op606Rotation.turn f s)) i) (D i)) ∧
      (∃ i, D i=p) ∧ ∀ i : Fin k, i∉S → ∃ t, D t=f i := by
  classical
  obtain ⟨v,pv⟩:=touch
  let last : Fin k:=⟨k-1,by omega⟩
  let s := v-last
  let g:=Op606Rotation.turn f s
  have dep : G.Adj p (g last) := by
    change G.Adj p (f (last+(v-last)))
    rw [show last+(v-last)=v by abel]; exact pv
  let T := S.image (fun i => i-s)
  have len : T.card=4 := (Finset.card_image_of_injective _ (fun i j e => sub_left_inj.mp e)).trans card
  let u:=T.orderEmbOfFin len
  have mem (j : Fin 4) : u j∈T := T.orderEmbOfFin_mem len j
  have inc (a b : Fin 4) (h : a<b) : (u a).val<(u b).val := u.strictMono h
  obtain ⟨t,D,leg,atp,atSites⟩:=ordered_deploy G hk g p dep (u 0).val (u 1).val (u 2).val (u 3).val
    (inc 0 1 (by decide)) (inc 1 2 (by decide)) (inc 2 3 (by decide)) (u 3).isLt
  have eq (i : Fin (k-3)) : Op606Rotation.block (Op606Rotation.turn g t) i=
      Op606Rotation.block (Op606Rotation.turn f (t+s)) i := by
    let h : Fin k:=⟨i.val+3,by have:=i.isLt; omega⟩
    change f ((h+t)+s)=f (h+(t+s))
    rw [add_assoc]
  refine ⟨t+s,D,fun i => by simpa only [← eq i] using leg i,atp,?_⟩
  intro i hi
  have missing : ∀ j : Fin 4, (i-s).val ≠ (u j).val := by
    intro j e
    have inside : i-s∈T := (Fin.ext e : i-s=u j) ▸ mem j
    obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp inside
    exact hi (sub_left_inj.mp eq ▸ hv)
  obtain ⟨v,hv⟩:=atSites (i-s) ⟨missing 0,missing 1,missing 2,missing 3⟩
  exact ⟨v,by change D v=f (i-s+s) at hv; simpa only [sub_add_cancel] using hv⟩

theorem phase_eq {k : Nat} [NeZero k] (hk : 6≤k) (s : Fin k) : Op606Rotation.phase k s.val=s := by
  have phase (n : Nat) (small : n<k) : (Op606Rotation.phase k n).val=n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have one : (1 : Fin k).val=1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
      rw [Op606Rotation.phase, Fin.val_add,ih (by omega),one,Nat.mod_eq_of_lt (by omega)]
  exact Fin.ext (phase s.val s.isLt)

end Op606FourSites

theorem pk_free_hole_dominated_region_loss_exit_on_any_four_sites {V : Type*} (G : SimpleGraph V)
    {k : Nat} [NeZero k] (hk : 6≤k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (R : Set V) (far : ∀ x∈R, ∀ i, x≠f i ∧ ¬G.Adj x (f i))
    (boundary : ∀ q, q∉R → (∃ x∈R, G.Adj x q) → ∃ j, G.Adj q (f j))
    (r : V) (hr : r∈R) (lose : ¬CopsCanWinFrom G (k-3) (Op606Rotation.block f) r)
    (S : Finset (Fin k)) (card : S.card=4) (p : V) (touch : ∃ i, G.Adj p (f i))
    (dom : ∀ x∈R, p=x ∨ G.Adj p x) :
    ∃ q, q∉R ∧ (∃ x∈R, G.Adj x q) ∧ q≠p ∧ ¬G.Adj p q ∧
      (∃ i, G.Adj q (f i)) ∧ ∀ i : Fin k, G.Adj q (f i) → i∈S := by
  classical
  obtain ⟨s,D,leg,atp,atSites⟩:=Op606FourSites.deploy hk f p touch S card
  have existsLost : ∃ x∈R, ¬CopsCanWinFrom G (k-3) (Op606Rotation.block (Op606Rotation.turn f s)) x := by
    by_contra! h
    apply lose
    apply Op606Gap.bring hk hp f R far (fun q hq => boundary q hq.1 hq.2) s.val _ r hr
    simpa only [Op606Gap.orientation,Op606FourSites.phase_eq hk s] using h
  obtain ⟨x,hx,lost⟩:=existsLost
  have esc : ∃ q, (q=x ∨ G.Adj x q) ∧ ¬CopsCanWinFrom G (k-3) D q := by
    by_contra! no
    exact lost (.step _ _ D leg no)
  obtain ⟨q,mv,evade⟩:=esc
  have safe (j) : D j≠q ∧ ¬G.Adj (D j) q :=
    ⟨fun e => evade (Op606Rotation.covered_win ⟨j,.inl e⟩),fun e => evade (Op606Rotation.covered_win ⟨j,.inr e⟩)⟩
  obtain ⟨j,hj⟩:=atp
  have pq : p≠q ∧ ¬G.Adj p q := hj ▸ safe j
  have outside : q∉R := fun h => (dom q h).elim pq.1 pq.2
  have xq := mv.resolve_left (fun e => outside (e ▸ hx))
  refine ⟨q,outside,⟨x,hx,xq⟩,Ne.symm pq.1,pq.2,boundary q outside ⟨x,hx,xq⟩,?_⟩
  intro i e
  by_contra miss
  obtain ⟨v,hv⟩:=atSites i miss
  exact (safe v).2 (hv ▸ e.symm)
