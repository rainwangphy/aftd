import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopBoundOfLocalTriangleAndDegreeConditions
import AFTD.Kb.Tcs.LongHoleTriangleFreeFailureForcesFan
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_triangle_free_cop_bound_of_max_degree

Topic: graphs   Node: e15a6275022f

Provenance: original. Related work: Partial answer to OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 at https://hexagonmath.org/pdf/2612.03129v1 gives t−4 when one of the lengths 4 through t−1 is absent. Uses the pursuit and permutation methods of AFTD OP-606.

Let V be a finite type and G a connected simple graph on V with decidable adjacency. Let t be a natural number at least seven. Assume G has no induced cycle of length at least t. Assume also that G is triangle-free, meaning that for any three vertices x, y, z, if x is adjacent to y and y is adjacent to z then z is not adjacent to x. Suppose that every vertex has degree at most t−2 in G. Then t−4 cops have a winning strategy on G.
-/

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ} {z w : V}
set_option maxHeartbeats 2000000

theorem play {C D : Fin c → V} {r : V} (l : ¬CopsCanWinFrom G c C r)
    (mv : ∀ i, near G (C i) (D i)) :
    ∃ u, (u=r ∨ G.Adj u r) ∧ (¬CopsCanWinFrom G c D u) ∧ ∀ i, ¬near G u (D i) := by
  obtain ⟨x,hx,loss⟩ : ∃ x, (x=r ∨ G.Adj r x) ∧ ¬CopsCanWinFrom G c D x := by
    by_contra! win
    exact l (.step _ _ D (fun i => (mv i).imp_left Eq.symm) win)
  exact ⟨x,hx.imp_right SimpleGraph.Adj.symm,loss,fun i e =>
    loss (Op606Rotation.covered_win ⟨i,flip e⟩)⟩

end LongHoleTriple

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ}
set_option maxHeartbeats 2000000

theorem full [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (h : Path G p m) (size : c+1 ≤ m) (cap : G.degree (p 0) ≤ c+2)
    (x : ℕ → V) (ex : ∀ j, 2 ≤ j → j ≤ c+1 → exitAt G p c j (x j))
    {z : V} (a : G.Adj z (p 0)) (blank : ∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i)) :
    ∀ u, G.Adj u (p 0) → u=p 1 ∨ u=z ∨ ∃ i, 2 ≤ i ∧ i ≤ c+1 ∧ u=x i := by
  classical
  obtain ⟨S,sub,num,mem⟩ := grow (G:=G) (p:=p) (c:=c) (a:=1) (b:=c+1)
    (fun i y => y=x i) {p 1}
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr (h.edge 0 (by omega))))
    (fun i li ui => by
      have e := ex i (by omega) ui
      exact ⟨x i,e,by simpa using e.2.1,rfl⟩) le_rfl (by omega) le_rfl
  have out : z ∉ S := by
    intro hit
    rcases mem z hit with base|⟨i,li,ui,e,_⟩
    · exact blank 1 le_rfl (by omega) (.inl (Finset.mem_singleton.mp base))
    · exact blank i (by omega) ui (.inr ((e.2.2 i (by omega) ui).mpr rfl))
  have sub' := Finset.insert_subset ((G.mem_neighborFinset _ _).mpr a.symm) sub
  rw [Finset.card_singleton] at num
  intro u au
  have hit : u ∈ insert z S := by
    by_contra no
    have b := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr au.symm) sub')
    rw [Finset.card_insert_of_notMem no,Finset.card_insert_of_notMem out,
      num,G.card_neighborFinset_eq_degree] at b
    omega
  rcases Finset.mem_insert.mp hit with eq|inside
  · exact .inr (.inl eq)
  rcases mem u inside with base|⟨i,li,ui,_,eq⟩
  · exact .inl (Finset.mem_singleton.mp base)
  · exact .inr (.inr ⟨i,by omega,ui,eq⟩)

theorem start [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (h : Path G p m) (size : c+1 ≤ m) (cap : G.degree (p 0) ≤ c+2)
    (tf : ∀ y, G.Adj y (p 0) → ¬G.Adj y (p 1))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (x : ℕ → V) (ex : ∀ j, 2 ≤ j → j ≤ c+1 → exitAt G p c j (x j)) :
    ∃ z, G.Adj z (p 0) ∧ (∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i)) ∧
      ∀ j, 3 ≤ j → j ≤ c+1 → ¬CopsCanWinFrom G c (thrust c j p (x j)) z := by
  classical
  have escape : ∃ i, 3 ≤ i ∧ i ≤ c+1 ∧ outside G p c i (x i) := by
    by_contra no
    have dup (i) (li : 2 < i) (ui : i ≤ c+1) :
        ∃ y, exitAt G p c i y ∧ y ≠ x i := by
      rcases attack h size tf l (by omega : 3 ≤ i) ui (ex i (by omega) ui) with o|more
      · exact (no ⟨i,by omega,ui,o⟩).elim
      · exact more
    obtain ⟨S,sub,num,_⟩ := countExtra (h.edge 0 (by omega)) le_rfl (by omega) x ex dup
    have b := Finset.card_le_card sub
    rw [num,G.card_neighborFinset_eq_degree] at b
    omega
  obtain ⟨_,_,_,z,a,blank,_⟩ := escape
  have all := full pc h size cap x ex a blank
  refine ⟨z,a,blank,?_⟩
  intro j lj uj
  rcases attack h size tf l lj uj (ex j (by omega) uj) with ⟨y,ay,clear,loss⟩|⟨y,ey,ne⟩
  · rcases all y ay with eq|eq|⟨i,li,ui,eq⟩
    · exact (clear 1 le_rfl (by omega) (.inl eq)).elim
    · rwa [eq] at loss
    · have hit := ((ex i li ui).2.2 i (by omega) ui).mpr rfl
      rw [← eq] at hit
      exact (clear i (by omega) ui (.inr hit)).elim
  · rcases all y ey.1 with eq|eq|⟨i,li,ui,eq⟩
    · exact (ey.2.1 eq).elim
    · have hit := (ey.2.2 j (by omega) uj).mpr rfl
      rw [eq] at hit
      exact (blank j (by omega) uj (.inr hit)).elim
    · have ei := ex i li ui
      rw [← eq] at ei
      have ij := labels ei ey li ui
      exact (ne (eq.trans (congrArg x ij))).elim

end LongHoleTriple

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
set_option maxHeartbeats 2000000
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ} {z w : V}

theorem bridge (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (a : G.Adj z (p 0))
    (blank : ∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i))
    {x y : V} (ex : exitAt G p c (c+1) x) (zx : ¬G.Adj z x)
    (az : G.Adj y z) (a2 : G.Adj y (p 2))
    (sk : ∀ i, 3 ≤ i → i ≤ c → ¬near G y (p i))
    (m0 : ¬near G y (p 0)) (mx : ¬G.Adj y x) : G.Adj y (p (c+1)) := by
  by_contra no
  have last : G.Adj x (p (c+1)) := (ex.2.2 _ (by omega) le_rfl).mpr rfl
  let q : ℕ → V := fun i => p (2+i)
  have hq : Path G q (c-1) := by
    have t := h.drop 2
    exact ⟨t.walk,fun i hi => t.edge i (by omega),fun i l g d => t.far i l g (by omega)⟩
  have hy : Path G (front y q) c := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ c-1) : ¬near G y (q i) := by
      by_cases small : 2+i ≤ c
      · exact sk (2+i) (by omega) small
      change ¬near G y (p (2+i))
      rw [show 2+i=c+1 by omega]
      rintro (eq|e)
      · exact blank (c+1) (by omega) le_rfl (.inr (eq ▸ az.symm))
      · exact no e
    rcases hq.push a2 (by omega : 0 < c-1) clear with good|⟨i,li,ui,_⟩
    · rwa [show c-1+1=c by omega] at good
    · omega
  have hz : Path G (front z (front y q)) (c+1) := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ c) : ¬near G z (front y q i) := by
      cases i with
      | zero => omega
      | succ i => exact blank (2+i) (by omega) (by omega)
    rcases hy.push az.symm (by omega : 0 < c) clear with good|⟨i,li,ui,_⟩
    · exact good
    · omega
  let u := front (p 0) (front z (front y q))
  have hu : Path G u (c+2) := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ c+1) : ¬near G (p 0) (front z (front y q) i) := by
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero => exact fun n => m0 (flip n)
        | succ i => exact h.far 0 (2+i) (by omega) (by omega)
    rcases hz.push a.symm (by omega : 0 < c+1) clear with good|⟨i,li,ui,_⟩
    · exact good
    · omega
  have endpt : G.Adj x (u (c+2)) := by
    rw [show c+2=(c-1)+1+1+1 by omega]
    change G.Adj x (p (2+(c-1)))
    rwa [show 2+(c-1)=c+1 by omega]
  have clear (i) (li : 1 ≤ i) (ui : i < c+2) : ¬near G x (u i) := by
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero =>
        change ¬near G x z
        rintro (eq|e)
        · exact blank (c+1) (by omega) le_rfl (.inr (eq ▸ last))
        · exact zx e.symm
      | succ i =>
        cases i with
        | zero =>
          change ¬near G x y
          rintro (eq|e)
          · exact m0 (.inr (eq ▸ ex.1))
          · exact mx e.symm
        | succ i =>
          change ¬near G x (p (2+i))
          rintro (eq|e)
          · exact h.far 0 (2+i) (by omega) (by omega) (.inr (eq ▸ ex.1.symm))
          · have := (ex.2.2 (2+i) (by omega) (by omega)).mp e
            omega
  obtain ⟨f,_⟩ := hu.loop (b:=c+2) ex.1 (by omega) le_rfl endpt clear
  exact hh ⟨c+4,le_rfl,by omega,⟨f⟩⟩

theorem back (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (a : G.Adj z (p 0))
    (blank : ∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i))
    (b : G.Adj w z) (skip : ∀ i, 0 ≤ i → i ≤ c+1 → ¬near G w (p i))
    {x y : V} (lo : c ≤ j) (hi : j ≤ c+1) (ex : exitAt G p c j x) (zx : ¬G.Adj z x)
    (wx : G.Adj w x) (ey : exitAt G (front z p) c 2 y) (my : ¬G.Adj y w) :
    G.Adj y x ∨ (j=c+1 ∧ G.Adj y (p (c+1))) := by
  by_contra no
  have last : G.Adj x (p j) := (ex.2.2 _ (by omega) hi).mpr rfl
  have y1 : G.Adj y (p 1) := (ey.2.2 2 (by omega) (by omega)).mpr rfl
  have yz : G.Adj y z := ey.1
  let q : ℕ → V := fun i => p (1+i)
  have hq : Path G q (j-1) := by
    have t := h.drop 1
    exact ⟨t.walk,fun i hi => t.edge i (by omega),fun i l g d => t.far i l g (by omega)⟩
  have hy : Path G (front y q) j := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ j-1) : ¬near G y (q i) := by
      change ¬near G y (p (1+i))
      rintro (eq|e)
      · exact blank (1+i) (by omega) (by omega) (.inr (eq ▸ yz.symm))
      · by_cases small : 1+i ≤ c
        · have := (ey.2.2 (1+i+1) (by omega) (by omega)).mp e
          omega
        · apply no
          right
          refine ⟨by omega,?_⟩
          rwa [show c+1=1+i by omega]
    rcases hq.push y1 (by omega : 0 < j-1) clear with good|⟨i,li,ui,_⟩
    · rwa [show j-1+1=j by omega] at good
    · omega
  have hz : Path G (front z (front y q)) (j+1) := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ j) : ¬near G z (front y q i) := by
      cases i with
      | zero => omega
      | succ i => exact blank (1+i) (by omega) (by omega)
    rcases hy.push yz.symm (by omega : 0 < j) clear with good|⟨i,li,ui,_⟩
    · exact good
    · omega
  let u := front w (front z (front y q))
  have hu : Path G u (j+2) := by
    have clear (i) (li : 1 ≤ i) (ui : i ≤ j+1) : ¬near G w (front z (front y q) i) := by
      cases i with
      | zero => omega
      | succ i =>
        cases i with
        | zero =>
          change ¬near G w y
          rintro (eq|e)
          · exact skip 1 (by omega) (by omega) (.inr (eq.symm ▸ y1))
          · exact my e.symm
        | succ i => exact skip (1+i) (by omega) (by omega)
    rcases hz.push b (by omega : 0 < j+1) clear with good|⟨i,li,ui,_⟩
    · exact good
    · omega
  have endpt : G.Adj x (u (j+2)) := by
    rw [show j+2=(j-1)+1+1+1 by omega]
    change G.Adj x (p (1+(j-1)))
    rwa [show 1+(j-1)=j by omega]
  have clear (i) (li : 1 ≤ i) (ui : i < j+2) : ¬near G x (u i) := by
    cases i with
    | zero => omega
    | succ i =>
      cases i with
      | zero =>
        change ¬near G x z
        rintro (eq|e)
        · exact blank j (by omega) hi (.inr (eq ▸ last))
        · exact zx e.symm
      | succ i =>
        cases i with
        | zero =>
          change ¬near G x y
          rintro (eq|e)
          · exact zx (eq.symm ▸ yz.symm)
          · exact no (.inl e.symm)
        | succ i =>
          change ¬near G x (p (1+i))
          rintro (eq|e)
          · by_cases one : 1+i=1
            · rw [one] at eq
              exact ex.2.1 eq
            exact h.far 0 (1+i) (by omega) (by omega) (.inr (eq ▸ ex.1.symm))
          · have := (ex.2.2 (1+i) (by omega) (by omega)).mp e
            omega
  obtain ⟨f,_⟩ := hu.loop (b:=j+2) wx.symm (by omega) le_rfl endpt clear
  exact hh ⟨j+4,by omega,by omega,⟨f⟩⟩

end LongHoleTriple


namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
set_option maxHeartbeats 2000000
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c j : ℕ} {z w : V}

theorem finish (pc : 3 ≤ c) (h : line G p) (nw : ¬wide G c (front z p))
    (x y : ℕ → V) (ex : ∀ j, 2 ≤ j → j ≤ c+1 → exitAt G p c j (x j))
    (ey : ∀ j, 1 ≤ j → j ≤ c → exitAt G (front z p) c (j+1) (y j))
    (zfull : ∀ v, G.Adj v z → v=p 0 ∨ v=w ∨ ∃ i, 1 ≤ i ∧ i ≤ c ∧ v=y i)
    (hit : G.Adj (y 2) (p (c+1)))
    (loss : ∀ j, 3 ≤ j → j ≤ c+1 → ¬CopsCanWinFrom G c (thrust c j p (x j)) z)
    (lo : c ≤ j) (hi : j ≤ c+1) (wx : G.Adj w (x j))
    (cross : G.Adj (y 1) (x j) ∨ (j=c+1 ∧ G.Adj (y 1) (p (c+1)))) : False := by
  classical
  have yp (k : ℕ) (lk : 1 ≤ k) (uk : k ≤ c) : G.Adj (y k) (p k) :=
    ((ey k lk uk).2.2 (k+1) (by omega) (by omega)).mpr rfl
  have yz (k : ℕ) (lk : 1 ≤ k) (uk : k ≤ c) : G.Adj (y k) z := (ey k lk uk).1
  have stays {D : Fin c → V} {u : V} (rep : u=z ∨ G.Adj u z)
      (safe : ∀ i, ¬near G u (D i))
      (atX : ∃ i, D i = x j)
      (cover : ∀ k, 1 ≤ k → k ≤ c → ∃ i, near G (y k) (D i)) : u=z := by
    rcases rep with e|a
    · exact e
    exfalso
    obtain ⟨i,di⟩ := atX
    rcases zfull _ a with e|e|⟨k,lk,uk,e⟩
    · apply safe i
      rw [e,di]
      exact .inr (ex j (by omega) hi).1.symm
    · apply safe i
      rw [e,di]
      exact .inr wx
    · obtain ⟨t,ht⟩ := cover k lk uk
      exact safe t (e.symm ▸ ht)
  let a : Fin c := ⟨c-2,by omega⟩
  let b : Fin c := ⟨c-1,by omega⟩
  let o : Fin c := ⟨0,by omega⟩
  have av : a.val+2=c := by dsimp [a]; omega
  have bv : b.val+2=c+1 := by dsimp [b]; omega
  have ov : o.val=0 := rfl
  by_cases eq : j=c
  · subst j
    have cr : G.Adj (y 1) (x c) := cross.resolve_right (fun t => by have := t.1; omega)
    let D : Fin c → V := fun i =>
      if i.val+2=c then x c else if i.val+2=c+1 then p c else p (i.val+2)
    have da : D a = x c := by simp [D,av]
    have db : D b = p c := by simp [D,bv,show b.val+1=c by omega]
    have mv (i : Fin c) : near G (thrust c c p (x c) i) (D i) := by
      unfold thrust D
      by_cases t : i.val+2=c
      · rw [if_pos t,if_pos t]; exact .inl rfl
      rw [if_neg t,if_neg t]
      split
      · rename_i e
        rw [e]
        exact flip (h c)
      exact .inl rfl
    obtain ⟨u,rep,l,safe⟩ := play (loss c pc (by omega)) mv
    have uz : u=z := by
      refine stays rep safe ⟨a,da⟩ ?_
      intro k lk uk
      by_cases small : k=1
      · exact ⟨a,by rw [da,small]; exact .inr cr⟩
      by_cases large : k=c
      · exact ⟨b,by rw [db,large]; exact .inr (yp c (by omega) le_rfl)⟩
      refine ⟨⟨k-2,by omega⟩,?_⟩
      have t : k-2+2=k := by omega
      simp only [D,t,if_neg large,if_neg (show k≠c+1 by omega)]
      exact .inr (yp k lk uk)
    subst u
    let e := Equiv.swap a b
    apply nw
    refine ⟨fun i => D (e i),fun win => l ?_,?_⟩
    · have win' := Op606Triangle.reindex e.symm win
      simp only [Equiv.apply_symm_apply] at win'
      exact win'
    intro i
    change near G (D (e i)) (p (i.val+1))
    by_cases ia : i=a
    · subst i
      rw [show e a = b from Equiv.swap_apply_left _ _,db,show a.val+1=c-1 by omega]
      have t := h (c-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at t
      exact flip t
    by_cases ib : i=b
    · subst i
      rw [show e b = a from Equiv.swap_apply_right _ _,da,show b.val+1=c by omega]
      exact .inr (((ex c (by omega) (by omega)).2.2 c (by omega) (by omega)).mpr rfl)
    have na : i.val+2≠c := fun t => ia (Fin.ext (by omega))
    have nb : i.val+2≠c+1 := fun t => ib (Fin.ext (by omega))
    rw [show e i = i from Equiv.swap_apply_of_ne_of_ne ia ib]
    simp only [D,if_neg na,if_neg nb]
    exact flip (h (i.val+1))
  have last : j=c+1 := by omega
  subst j
  have orig := loss (c+1) (by omega) le_rfl
  rcases cross with cr|⟨_,cr⟩
  · let D : Fin c → V := fun i =>
      if i.val=0 then y 2 else thrust c (c+1) p (x (c+1)) i
    have db : D b = x (c+1) := by
      simp only [D,if_neg (show b.val≠0 by omega),thrust,bv,if_true]
    have dz : D o = y 2 := by simp [D,ov]
    have mv (i : Fin c) : near G (thrust c (c+1) p (x (c+1)) i) (D i) := by
      unfold D
      split
      · rename_i t
        unfold thrust
        rw [if_neg (show i.val+2≠c+1 by omega),t]
        exact .inr (yp 2 (by omega) (by omega)).symm
      exact .inl rfl
    obtain ⟨u,rep,_,safe⟩ := play orig mv
    have uz : u=z := by
      refine stays rep safe ⟨b,db⟩ ?_
      intro k lk uk
      by_cases s : k=1
      · exact ⟨b,by rw [db,s]; exact .inr cr⟩
      by_cases t : k=2
      · exact ⟨o,by rw [dz,t]; exact .inl rfl⟩
      refine ⟨⟨k-2,by omega⟩,?_⟩
      simp only [D,if_neg (show k-2≠0 by omega),thrust,
        show k-2+2=k by omega,if_neg (show k≠c+1 by omega)]
      exact .inr (yp k lk uk)
    apply safe o
    rw [uz,dz]
    exact .inr (yz 2 (by omega) (by omega)).symm
  · let D : Fin c → V := fun i =>
      if i.val+2=c+1 then x (c+1) else p (i.val+3)
    have db : D b = x (c+1) := by simp [D,bv,show b.val+1=c by omega]
    have da : D a = p (c+1) := by
      unfold D
      rw [if_neg (show a.val+2≠c+1 by omega),show a.val+3=c+1 by omega]
    have mv (i : Fin c) : near G (thrust c (c+1) p (x (c+1)) i) (D i) := by
      unfold thrust D
      by_cases t : i.val+2=c+1
      · rw [if_pos t,if_pos t]; exact .inl rfl
      rw [if_neg t,if_neg t]
      exact h (i.val+2)
    have cover (E : Fin c → V) (ea : E a = p (c+1)) (eo : E o = p 3 ∨ E o = y 3)
        (rest : ∀ i : Fin c, i.val≠0 → E i = D i) :
        ∀ k, 1 ≤ k → k ≤ c → ∃ i, near G (y k) (E i) := by
      intro k lk uk
      by_cases s : k=1
      · exact ⟨a,by rw [ea,s]; exact .inr cr⟩
      by_cases t : k=2
      · exact ⟨a,by rw [ea,t]; exact .inr hit⟩
      by_cases r : k=3
      · refine ⟨o,?_⟩
        rw [r]
        rcases eo with e|e
        · rw [e]; exact .inr (yp 3 (by omega) pc)
        rw [e]; exact .inl rfl
      refine ⟨⟨k-3,by omega⟩,?_⟩
      rw [rest ⟨k-3,by omega⟩ (show k-3≠0 by omega)]
      simp only [D,if_neg (show k-3+2≠c+1 by omega),show k-3+3=k by omega]
      exact .inr (yp k lk uk)
    have dz : D o = p 3 := by
      unfold D
      rw [if_neg (show o.val+2≠c+1 by omega),ov]
    obtain ⟨u,rep,l,safe⟩ := play orig mv
    have uz := stays rep safe ⟨b,db⟩ (cover D da (.inl dz) (fun _ _ => rfl))
    subst u
    let E : Fin c → V := fun i => if i.val=0 then y 3 else D i
    have eo : E o = y 3 := by simp [E,ov]
    have rest (i : Fin c) (ne : i.val≠0) : E i = D i := if_neg ne
    have step (i : Fin c) : near G (D i) (E i) := by
      by_cases t : i.val=0
      · have io : i=o := Fin.ext (by omega)
        rw [io,dz,eo]
        exact .inr (yp 3 (by omega) pc).symm
      rw [rest i t]
      exact .inl rfl
    obtain ⟨v,reply,_,free⟩ := play l step
    have ea : E a = p (c+1) := (rest a (by omega)).trans da
    have eb : E b = x (c+1) := (rest b (by omega)).trans db
    have vz := stays reply free ⟨b,eb⟩ (cover E ea (.inr eo) rest)
    apply free o
    rw [vz,eo]
    exact .inr (yz 3 (by omega) pc).symm

end LongHoleTriple

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ} {z w : V}
set_option maxHeartbeats 2000000

theorem exclude (pc : 3 ≤ c) (h : line G p) (x : ℕ → V)
    (ex : ∀ j, 2 ≤ j → j ≤ c+1 → exitAt G p c j (x j))
    (allx : ∀ u, G.Adj u (p 0) → u=p 1 ∨ u=z ∨ ∃ i, 2 ≤ i ∧ i ≤ c+1 ∧ u=x i)
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    {y : V} (az : G.Adj y z) (a2 : G.Adj y (p 2)) : ¬G.Adj y (x (c+1)) := by
  intro xy
  let B (t : V) (i : Fin c) := if i.val=0 then y else if i.val=c-1 then t else p (i.val+1)
  have top (t) : B t ⟨c-1,by omega⟩=t := by simp [B,show c-1≠0 by omega]
  have base (t) : B t ⟨1,by omega⟩=p 2 := by simp [B,show 1≠c-1 by omega]
  have shut (t) (hit : near G (x c) t) (u) (e : G.Adj u (p 0))
      (free : ∀ i, ¬near G u (B t i)) : False := by
    rcases allx u e with eq|eq|⟨i,li,ui,eq⟩
    · apply free ⟨1,by omega⟩; rw [base,eq]; exact h 1
    · subst u; exact free ⟨0,by omega⟩ (.inr az.symm)
    subst u
    by_cases a : i=c+1
    · subst i; exact free ⟨0,by omega⟩ (.inr xy.symm)
    by_cases b : i=c
    · subst i; apply free ⟨c-1,by omega⟩; rw [top]; exact hit
    apply free ⟨i-1,by omega⟩
    simp only [B,if_neg (show i-1≠0 by omega),if_neg (show i-1≠c-1 by omega),
      Nat.sub_add_cancel (by omega : 1 ≤ i)]
    exact .inr (((ex i li ui).2.2 _ (by omega) ui).mpr rfl)
  have mv (i : Fin c) : near G (p (i.val+2)) (B (p c) i) := by
    unfold B
    split
    · rename_i e; rw [e]; exact .inr a2.symm
    split
    · rename_i e; rw [e,show c-1+2=c+1 by omega]; exact flip (h c)
    exact flip (h (i.val+1))
  have xt := ex c (by omega) (by omega)
  have xc := (xt.2.2 c (by omega) (by omega)).mpr rfl
  obtain ⟨u,ue,lu,fu⟩ := play l mv
  have eq := ue.resolve_right (fun adj => shut _ (.inr xc) _ adj fu)
  subst u
  have mv' (i : Fin c) : near G (B (p c) i) (B (x c) i) := by
    unfold B
    split_ifs
    · exact .inl rfl
    · exact .inr xc.symm
    · exact .inl rfl
  obtain ⟨v,ve,_,fv⟩ := play lu mv'
  rcases ve with eq|e
  · apply fv ⟨c-1,by omega⟩; rw [top,eq]; exact .inr xt.1.symm
  exact shut _ (.inl rfl) _ e fv

def block (p : ℕ → V) (t : V) (i : Fin c) :=
  if i.val=0 then p 1 else if i.val=c-1 then t else p (i.val+2)

theorem blockMove (pc : 3 ≤ c) (h : line G p) {x t : V} (xt : exitAt G p c 3 x)
    (last : near G (p (c+1)) t) (i : Fin c) :
    near G (thrust c 3 p x i) (block p t i) := by
  unfold thrust block
  by_cases e : i.val=0
  · rw [if_neg (by omega),if_pos e,e]
    exact flip (h 1)
  rw [if_neg e]
  by_cases u : i.val=c-1
  · rw [if_neg (by omega),if_pos u,show i.val+2=c+1 by omega]
    exact last
  rw [if_neg u]
  split
  · rename_i eq; rw [eq]
    exact .inr ((xt.2.2 3 (by omega) (by omega)).mpr rfl)
  exact .inl rfl

theorem blocked (pc : 3 ≤ c) {u t : V}
    (free : ∀ i : Fin c, ¬near G u (block p t i)) :
    ¬near G u (p 1) ∧ ¬near G u t ∧ ∀ i, 3 ≤ i → i ≤ c → ¬near G u (p i) := by
  refine ⟨free ⟨0,by omega⟩,?_,?_⟩
  · simpa [block,show c-1≠0 by omega] using free ⟨c-1,by omega⟩
  intro i li ui
  simpa [block,show i-2≠0 by omega,show i-2≠c-1 by omega,Nat.sub_add_cancel (by omega : 2 ≤ i)]
    using free ⟨i-2,by omega⟩

theorem spare (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (a : G.Adj z (p 0))
    (tf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    (nw : ¬wide G c (front z p))
    {x : V} (xt : exitAt G p c 3 x) (loss : ¬CopsCanWinFrom G c (thrust c 3 p x) z)
    (link : ∀ u, G.Adj u z → G.Adj u (p 2) →
      (∀ i, 3 ≤ i → i ≤ c → ¬near G u (p i)) → ¬near G u (p 0) → G.Adj u (p (c+1))) :
    ∃ w, G.Adj w z ∧ ∀ i, 0 ≤ i → i ≤ c+1 → ¬near G w (p i) := by
  obtain ⟨w,aw,l,f⟩ := play loss (blockMove pc h.walk xt (.inl rfl))
  have e : G.Adj w z := by
    apply aw.resolve_left
    intro eq
    subst w
    apply nw
    refine ⟨_,l,?_⟩
    intro i
    change near G (block p (p (c+1)) i) (p (i.val+1))
    unfold block
    split
    · rename_i g; rw [g]; exact .inl rfl
    split
    · rename_i g; rw [show i.val+1=c by omega]; exact flip (h.walk c)
    exact flip (h.walk (i.val+1))
  obtain ⟨one,last,mid⟩ := blocked pc f
  have zero : ¬near G w (p 0) := by
    rintro (eq|g)
    · exact one (.inr (eq.symm ▸ h.edge 0 (by omega)))
    exact tf w z _ e a g.symm
  have two : ¬near G w (p 2) := by
    rintro (eq|g)
    · exact one (.inr (eq.symm ▸ (h.edge 1 (by omega)).symm))
    exact last (.inr (link w e g mid zero))
  refine ⟨w,e,?_⟩
  intro i li ui
  by_cases t : i=c+1
  · rwa [t]
  rcases (by omega : i=0 ∨ i=1 ∨ i=2 ∨ 3 ≤ i) with rfl|rfl|rfl|u
  · exact zero
  · exact one
  · exact two
  exact mid _ u (by omega)

end LongHoleTriple

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ} {z w : V}
set_option maxHeartbeats 2000000

theorem privateSite {n : ℕ} (h : Path G p n) (size : c+1 ≤ n) (large : m ≤ n)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (mx : ∀ u, Path G u (m+1) → ¬wide G c u)
    (lj : 2 ≤ j) (uj : j ≤ c+1) (act : ready G c j p) :
    ∃ x, exitAt G p c j x := by
  have stop (x : V) (path : Path G (front x p) (n+1))
      (lose : ¬CopsCanWinFrom G c (aim c j p) x) : False := by
    have short : Path G (front x p) (m+1) :=
      ⟨path.walk,fun a b => path.edge a (by omega),fun a b d v => path.far a b d (by omega)⟩
    apply mx _ short
    refine ⟨aim c j p,lose,fun i => ?_⟩
    unfold aim
    split
    · exact .inl rfl
    · exact flip (h.walk (i.val+1))
  obtain ⟨x,e,ej,_,clear⟩ := openGap h lj uj size hh act stop
  refine ⟨x,e,fun eq => clear 1 le_rfl (by omega) (by omega) (.inl eq),
    fun i pi bi => ⟨fun a => ?_,fun eq => eq.symm ▸ ej⟩⟩
  exact Classical.byContradiction fun ne => clear i pi bi ne (.inr a)

theorem pushPath (h : Path G p m) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (a : G.Adj z (p 0)) (blank : ∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i)) :
    Path G (front z p) (m+1) := by
  rcases h.push a (by omega : 0 < c+1) blank with good|⟨i,li,_,f,_⟩
  · exact good
  exact (hh ⟨i+2,by omega,by omega,⟨f⟩⟩).elim

theorem reach (pc : 3 ≤ c) (h : line G p)
    {x : V} (xt : exitAt G p c 3 x)
    (loss : ¬CopsCanWinFrom G c (thrust c 3 p x) z)
    (Y : ℕ → V) (ey : ∀ i, 1 ≤ i → i ≤ c → exitAt G (front z p) c (i+1) (Y i))
    (zfull : ∀ u, G.Adj u z → u=p 0 ∨ u=w ∨ ∃ i, 1 ≤ i ∧ i ≤ c ∧ u=Y i)
    (hit : G.Adj (Y 2) (p (c+1))) :
    ready G c 2 (front w (front z p)) := by
  let B := fun i : Fin c => block p (Y 2) i
  obtain ⟨u,a,l,f⟩ := play (D:=B) loss (blockMove pc h xt (.inr hit.symm))
  obtain ⟨one,last,mid⟩ := blocked pc (p:=p) (t:=Y 2) f
  have e : G.Adj u z := a.resolve_left fun eq =>
    last (.inr (eq.symm ▸ (show G.Adj z (Y 2) from (ey 2 (by omega) (by omega)).1.symm)))
  have eq : u=w := by
    rcases zfull u e with eq|eq|⟨i,li,ui,eq⟩
    · exact (one (eq.symm ▸ h 0)).elim
    · exact eq
    subst u
    have yi : G.Adj (Y i) (p i) := ((ey i li ui).2.2 (i+1) (by omega) (by omega)).mpr rfl
    rcases (by omega : i=1 ∨ i=2 ∨ 3 ≤ i) with rfl|rfl|b
    · exact (one (.inr yi)).elim
    · exact (last (.inl rfl)).elim
    exact (mid i b ui (.inr yi)).elim
  subst u
  let rot := rotate c (c+1) (by omega) le_rfl
  have lost : ¬CopsCanWinFrom G c (fun i => B (rot i)) w := by
    intro win
    apply l
    simpa only [Equiv.apply_symm_apply] using Op606Triangle.reindex rot.symm win
  refine ⟨_,lost,?_⟩
  intro i
  have val : (rot i).val = if i.val=0 then c+1-2 else i.val-1 := by
    change (if i.val=0 then c+1-2 else if i.val+2 ≤ c+1 then i.val-1 else i.val) = _
    rw [if_pos (by omega : i.val+2 ≤ c+1)]
  simp only [B,block,aim,val]
  by_cases t : i.val=0
  · rw [if_pos t,if_neg (by omega),if_pos (by omega),if_pos (by omega),t]
    exact .inr (ey 2 (by omega) (by omega)).1
  rw [if_neg t,if_neg (show ¬i.val+2≤2 by omega)]
  change near G _ (p i.val)
  split
  · rw [show i.val=1 by omega]
    exact .inl rfl
  rw [if_neg (by omega),show i.val-1+2=i.val+1 by omega]
  exact flip (h _)

end LongHoleTriple

namespace LongHoleTriple
open LongHoleTrace LongHolePair LongHoleFan LongHoleDegree
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {m c j : ℕ} {z w : V}
set_option maxHeartbeats 2000000

theorem contradiction [Fintype V] [DecidableRel G.Adj] (pc : 3 ≤ c)
    (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (tf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    (cap : ∀ v, G.degree v ≤ c+2)
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u) : False := by
  have get (i : ℕ) : ∃ x, 2 ≤ i → i ≤ c+1 → exitAt G p c i x := by
    by_cases b : 2 ≤ i ∧ i ≤ c+1
    · obtain ⟨v,g⟩ := meet h size hh l mx i b.1 b.2
      exact ⟨v,fun _ _ => g⟩
    exact ⟨p 0,by intros; omega⟩
  choose x ex using get
  have ti (u) (au : G.Adj u (p 0)) (bu : G.Adj u (p 1)) :=
    tf _ _ _ au (h.edge 0 (by omega)) bu.symm
  obtain ⟨z,a,blank,loss⟩ := start pc h size (cap _) ti l x ex
  have allx := full pc h size (cap _) x ex a blank
  have hx (j) (lj : 2 ≤ j) (uj : j ≤ c+1) : ¬G.Adj z (x j) :=
    fun e => tf _ _ _ a (ex j lj uj).1.symm e.symm
  have link (v) (az : G.Adj v z) (a2 : G.Adj v (p 2))
      (sk : ∀ i, 3 ≤ i → i ≤ c → ¬near G v (p i)) (m0 : ¬near G v (p 0)) :
      G.Adj v (p (c+1)) :=
    bridge pc h size hh a blank (ex _ (by omega) le_rfl) (hx _ (by omega) le_rfl)
      az a2 sk m0 (exclude pc h.walk x ex allx l az a2)
  have hq := pushPath h hh a blank
  have nw := mx _ hq
  obtain ⟨w,b,skip⟩ := spare pc h size a tf nw (ex 3 (by omega) (by omega))
    (loss 3 (by omega) (by omega)) link
  let q := front z p
  have blank' (i) (li : 1 ≤ i) (ui : i ≤ c+1) : ¬near G w (q i) := by
    obtain _|i := i
    · omega
    exact skip i (by omega) (by omega)
  have get' (i : ℕ) : ∃ y, 2 ≤ i → i ≤ c+1 → exitAt G q c i y := by
    by_cases d : 2 ≤ i ∧ i ≤ c+1
    · have act := rearm h (by omega : 3 ≤ c+1) le_rfl (ex _ (by omega) le_rfl)
        (loss _ (by omega) le_rfl) d.1 d.2
      obtain ⟨v,ev⟩ := privateSite hq (by omega) (by omega) hh mx d.1 d.2 act
      exact ⟨v,fun _ _ => ev⟩
    exact ⟨z,by intros; omega⟩
  choose Y eY using get'
  let y (i : ℕ) := Y (i+1)
  have ey (i) (li : 1 ≤ i) (ui : i ≤ c) : exitAt G q c (i+1) (y i) :=
    eY _ (by omega) (by omega)
  have zfull (v) (e : G.Adj v z) : v=p 0 ∨ v=w ∨ ∃ i, 1 ≤ i ∧ i ≤ c ∧ v=y i := by
    rcases full pc hq (by omega) (cap _) Y eY b blank' v e with eq|eq|⟨i,li,ui,eq⟩
    · exact .inl eq
    · exact .inr (.inl eq)
    refine .inr (.inr ⟨i-1,by omega,by omega,?_⟩)
    unfold y
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ i)]
  have yt := ey 2 (by omega) (by omega)
  have hit : G.Adj (y 2) (p (c+1)) := by
    apply link _ yt.1 ((yt.2.2 3 (by omega) (by omega)).mpr rfl)
    · intro i li ui
      rintro (eq|e)
      · exact blank i (by omega) (by omega) (.inr (eq ▸ yt.1.symm))
      have := (yt.2.2 (i+1) (by omega) (by omega)).mp e
      omega
    · rintro (eq|e)
      · exact yt.2.1 eq
      exact tf _ _ _ (show G.Adj (y 2) z from yt.1) a e.symm
  have act := reach pc h.walk (ex 3 (by omega) (by omega))
    (loss 3 (by omega) (by omega)) y ey zfull hit
  have hr := pushPath hq hh b blank'
  obtain ⟨v,ev⟩ := privateSite hr (by omega) (by omega) hh mx le_rfl (by omega : 2 ≤ c+1) act
  have v0 : G.Adj v (p 0) := (ev.2.2 2 (by omega) (by omega)).mpr rfl
  have vw : G.Adj v w := ev.1
  rcases allx _ v0 with eq|eq|⟨j,lj,uj,eq⟩
  · exact skip 1 (by omega) (by omega) (.inr (eq ▸ vw.symm))
  · exact ev.2.1 eq
  subst v
  have low : c ≤ j := by
    by_contra! lt
    have adj := ((ex j lj uj).2.2 j (by omega) uj).mpr rfl
    have := (ev.2.2 (j+2) (by omega) (by omega)).mp adj
    omega
  have mry : ¬G.Adj (y 1) w :=
    fun e => tf _ _ _ (show G.Adj (y 1) z from (ey 1 le_rfl (by omega)).1) b.symm e.symm
  have cross := back pc h size hh a blank b skip low uj (ex j lj uj) (hx j lj uj)
    vw.symm (ey 1 le_rfl (by omega)) mry
  exact finish pc h.walk nw x y ex ey zfull hit loss low uj vw.symm cross

end LongHoleTriple

theorem long_hole_triangle_free_cop_bound_of_max_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (t : ℕ) (ht : 7 ≤ t)
    (hh : ¬HasHoleOfLengthAtLeast G t)
    (tf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬G.Adj z x)
    (cap : ∀ v, G.degree v ≤ t-2) : HasCopWinStrategy G (t-4) := by
  classical
  obtain ⟨c,rfl⟩ : ∃ c, t=c+4 := ⟨t-4,by omega⟩
  rw [Nat.add_sub_cancel]
  have pc : 3 ≤ c := by omega
  by_contra hl
  let S := (Finset.range (Fintype.card V)).filter fun m => c+1 ≤ m ∧
    ∃ p, LongHolePair.Path G p m ∧ LongHoleFan.wide G c p
  obtain ⟨q,hq,C,l,mv⟩ := LongHolePair.seed hc (by omega) hh hl 0
  have ne : S.Nonempty := by
    refine ⟨c+1,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq.bound,le_rfl,q,hq,C,l,?_⟩⟩
    intro i
    simpa [LongHolePair.aim] using mv i
  let m := S.max' ne
  obtain ⟨_,size,u,hu,r⟩ := Finset.mem_filter.mp (show m ∈ S from S.max'_mem ne)
  have mx (u) (hu : LongHolePair.Path G u (m+1)) : ¬LongHoleFan.wide G c u := by
    intro ru
    have mem : m+1 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu.bound,by omega,u,hu,ru⟩
    exact (Nat.not_succ_le_self m) (Finset.le_max' S _ mem)
  have loss := LongHoleFan.setup (by omega) hu size hh tf r mx
  apply LongHoleTriple.contradiction pc hu size hh tf _ loss mx
  intro v
  have := cap v
  omega
