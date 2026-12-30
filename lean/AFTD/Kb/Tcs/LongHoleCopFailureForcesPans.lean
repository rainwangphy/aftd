import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_failure_forces_pans

Topic: graphs   Node: 4138b484d5a5

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be a natural number at least two. Suppose G is a finite connected simple graph with no induced cycle of length at least c+4, and c cops have no winning strategy on G. Then at least one of the following holds. First, there is an induced cycle of length c+3 with an outside vertex adjacent to exactly one of its vertices. Second, there is a single induced cycle f of length c+3, numbered 0 through c+2 in cyclic order, with the following property for every integer j from 2 through c. There is an induced cycle of length j+2 whose first j vertices in cyclic order are f(1), f(2), ..., f(j), and f(0) lies outside it and sees precisely its first vertex. There is also an induced cycle of length j+2 whose first j vertices are f(0), f(c+2), f(c+1), ... in decreasing cyclic order, and f(1) lies outside it and sees precisely its first vertex.
-/

namespace LongHolePan
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {k c j : ℕ} {q x y : V}
set_option maxHeartbeats 1800000

def Arc (G : SimpleGraph V) (p : ℕ → V) (k : ℕ) :=
  ∀ i l : ℕ, i < l → l ≤ k → p i ≠ p l ∧ (G.Adj (p i) (p l) ↔ i+1=l)

theorem Arc.snoc (a : Arc G p k) (h : ∀ i ≤ k, y ≠ p i ∧ (G.Adj y (p i) ↔ i=k)) :
    Arc G (fun i => if i≤k then p i else y) (k+1) := by
  intro i l il lk
  dsimp only
  rw [if_pos (by omega)]
  split
  · exact a _ _ il (by omega)
  · rw [G.adj_comm,(h i (by omega)).2]
    exact ⟨(h i (by omega)).1.symm,by omega⟩

theorem Arc.loop (a : Arc G p k) (hk : 2 ≤ k)
    (h : ∀ i ≤ k, x ≠ p i ∧ (G.Adj x (p i) ↔ i=0 ∨ i=k)) :
    ∃ f : SimpleGraph.cycleGraph (k+2) ↪g G,
        (∀ i : Fin (k+2), f i = if i.val ≤ k then p i.val else x) := by
  let f (i : Fin (k+2)) := if i.val ≤ k then p i.val else x
  have up (i l : Fin (k+2)) (il : i.val < l.val) :
      f i ≠ f l ∧ (G.Adj (f i) (f l) ↔ (SimpleGraph.cycleGraph (k+2)).Adj i l) := by
    rw [Op606Canonical.cycle_nat]
    simp only [f, Fin.ext_iff, Ne, if_pos (by omega : i.val ≤ k)]
    split
    · have t := a i.val l.val il (by omega)
      rw [t.2]
      exact ⟨t.1,by omega⟩
    · have t := h i.val (by omega)
      rw [G.adj_comm,t.2]
      exact ⟨t.1.symm,by omega⟩
  have inj : Function.Injective f := by
    intro i l e
    rcases lt_trichotomy i.val l.val with lt|eq|lt
    · exact ((up i l lt).1 e).elim
    · exact Fin.ext eq
    exact ((up l i lt).1 e.symm).elim
  have rel (i l : Fin (k+2)) : G.Adj (f i) (f l) ↔ (SimpleGraph.cycleGraph (k+2)).Adj i l := by
    rcases lt_trichotomy i.val l.val with lt|eq|lt
    · exact (up _ _ lt).2
    · rw [Fin.ext eq]
      simp
    rw [G.adj_comm, (SimpleGraph.cycleGraph _).adj_comm]
    exact (up _ _ lt).2
  exact ⟨{ toFun := f, inj' := inj, map_rel_iff' := by intros; apply rel },fun i => rfl⟩

def PanAt (G : SimpleGraph V) (p : ℕ → V) (q : V) (j : ℕ) :=
  ∃ g : SimpleGraph.cycleGraph (j+2) ↪g G,
    (∀ i : Fin (j+2), i.val < j → g i = p i.val) ∧
    ∀ i, q ≠ g i ∧ (G.Adj q (g i) ↔ i.val=0)

def HasPan (G : SimpleGraph V) (n : ℕ) :=
  ∃ (f : SimpleGraph.cycleGraph n ↪g G) (z : V) (u : Fin n),
    ∀ i, z ≠ f i ∧ (G.Adj z (f i) ↔ i=u)

theorem build (lj : 2 ≤ j) (a : Arc G p j)
    (h : ∀ i ≤ j, x ≠ p i ∧ (G.Adj x (p i) ↔ i=0 ∨ i=j))
    (e : ∀ i ≤ j, q ≠ p i ∧ (G.Adj q (p i) ↔ i=0))
    (miss : ¬near G x q) : PanAt G p q j := by
  obtain ⟨f,hf⟩ := a.loop lj h
  refine ⟨f,fun i hi => (hf i).trans (if_pos hi.le),?_⟩
  intro i
  rw [hf]
  split
  · exact e _ (by omega)
  · exact ⟨fun t => miss (.inl t.symm),iff_of_false (fun t => miss (.inr t.symm)) (by omega)⟩


theorem direct (a : Arc G p (c+1)) (lj : 2 ≤ j) (uj : j ≤ c)
    (edge : ∀ i ≤ c+1, q ≠ p i ∧ (G.Adj q (p i) ↔ i=0 ∨ i=c+1))
    (ex : G.Adj x (p 0)) (ej : G.Adj x (p j)) (mx : ¬near G x q)
    (skip : ∀ i, 1 ≤ i → i < j → ¬near G x (p i)) : PanAt G p q j := by
  refine build lj (fun i l il ll => a i l il (by omega)) ?_ ?_ mx
  · intro i hi
    by_cases z : i=0
    · subst i; exact ⟨ex.ne,iff_of_true ex (.inl rfl)⟩
    by_cases e : i=j
    · subst i; exact ⟨ej.ne,iff_of_true ej (.inr rfl)⟩
    have m := skip i (by omega) (by omega)
    exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (by omega)⟩
  · intro i hi
    have t := edge i (by omega)
    exact ⟨t.1,t.2.trans (by omega)⟩

theorem two (a : Arc G p (c+1)) (lj : 2 ≤ j) (uj : j ≤ c+1)
    (edge : ∀ i ≤ c+1, q ≠ p i ∧ (G.Adj q (p i) ↔ i=0 ∨ i=c+1))
    (ex : G.Adj x (p 0)) (mx : ¬near G x q)
    (sx : ∀ i, 1 ≤ i → i ≤ c → ¬near G x (p i))
    (xy : G.Adj y x) (my : ¬near G y q) (ey : G.Adj y (p (j-1)))
    (sy : ∀ i, i < j-1 → ¬near G y (p i)) : PanAt G p q j := by
  let u (i : ℕ) := if i ≤ j-1 then p i else y
  have au : Arc G u j := by
    have short : Arc G p (j-1) := fun i l il ll => a i l il (by omega)
    have meet (i) (hi : i ≤ j-1) : y ≠ p i ∧ (G.Adj y (p i) ↔ i=j-1) := by
      rcases lt_or_eq_of_le hi with lt|eq
      · have m := sy i lt
        exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (ne_of_lt lt)⟩
      subst i
      exact ⟨ey.ne, iff_of_true ey rfl⟩
    have d : Arc G u (j-1+1) := short.snoc meet
    rwa [show j-1+1=j by omega] at d
  have ax (i) (hi : i ≤ j) : x ≠ u i ∧ (G.Adj x (u i) ↔ i=0 ∨ i=j) := by
    unfold u
    split
    · by_cases z : i=0
      · subst i; exact ⟨ex.ne,iff_of_true ex (.inl rfl)⟩
      have m := sx i (by omega) (by omega)
      exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (by omega)⟩
    exact ⟨xy.ne.symm,iff_of_true xy.symm (by omega)⟩
  have aq (i) (hi : i ≤ j) : q ≠ u i ∧ (G.Adj q (u i) ↔ i=0) := by
    unfold u
    split
    · have t := edge i (by omega)
      exact ⟨t.1,t.2.trans (by omega)⟩
    exact ⟨fun t => my (.inl t.symm),iff_of_false (fun t => my (.inr t.symm)) (by omega)⟩
  obtain ⟨f,hf,d⟩ := build lj au ax aq mx
  exact ⟨f,fun i hi => (hf i hi).trans (if_pos (by omega)),d⟩


theorem singlePan (a : Arc G p (c+1)) (pc : 2 ≤ c)
    (edge : ∀ i ≤ c+1, q ≠ p i ∧ (G.Adj q (p i) ↔ i=0 ∨ i=c+1))
    (mx : ¬near G x q) (single : ∀ i ≤ c+1, x ≠ p i ∧ (G.Adj x (p i) ↔ i=k))
    (bound : k ≤ c+1) : HasPan G (c+3) := by
  obtain ⟨f,hf⟩ := a.loop (by omega) edge
  refine ⟨f,x,⟨k,by omega⟩,?_⟩
  intro i
  rw [hf, Fin.ext_iff]
  split
  · exact single _ (by omega)
  · exact ⟨fun t => mx (.inl t),iff_of_false (fun t => mx (.inr t)) (by dsimp; omega)⟩

def post (j n : ℕ) := if n+2 ≤ j then n else n+1

theorem target {d : ℕ} {z : V} (lj : 2 ≤ j) (uj : j ≤ c)
    (avoid : ∀ n, n+1<c → ¬near G z (p (post j n+d))) :
    ∀ i, d ≤ i → i < c+d → i ≠ j-1+d → ¬near G z (p i) := by
  intro i di ic neq
  by_cases lt : i < j-1+d
  · have t := avoid (i-d) (by omega)
    rwa [post,if_pos (by omega),show i-d+d=i by omega] at t
  have t := avoid (i-d-1) (by omega)
  rwa [post,if_neg (by omega),show i-d-1+1+d=i by omega] at t

theorem chase (pc : 2 ≤ c) (a : Arc G p (c+1))
    (edge : ∀ i ≤ c+1, q ≠ p i ∧ (G.Adj q (p i) ↔ i=0 ∨ i=c+1))
    (loss : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (np : ¬HasPan G (c+3)) (lj : 2 ≤ j) (uj : j ≤ c) : PanAt G p q j := by
  let team (d : ℕ) (i : Fin c) := if i.val+1<c then p (post j i.val+d) else q
  let last : Fin c := ⟨c-1,by omega⟩
  have tail (d) : team d last=q := by simp only [last,team,if_neg (by omega : ¬c-1+1<c)]
  have head (d) : team d ⟨0,by omega⟩ = p d := by
    simp only [team,post, if_pos (by omega : 0+1<c),if_pos (by omega : 0+2 ≤ j),Nat.zero_add]
  have step (i) (hi : i ≤ c) : G.Adj (p (i+1)) (p i) :=
    ((a i (i+1) (by omega) (by omega)).2.mpr rfl).symm
  have mv (i : Fin c) : near G (p (i.val+2)) (team 1 i) := by
    unfold team
    split
    · unfold post
      split
      · exact .inr (step (i.val+1) (by omega))
      · exact .inl rfl
    exact .inr (((edge _ (by omega)).2.mpr (.inr (by omega))).symm)
  obtain ⟨x,ex,l,u⟩ := answer (by omega) loss mv (by rw [head]; exact step 0 (by omega))
  have mx : ¬near G x q := by rw [← tail 1]; exact u last
  have sk (i) (li : 1 ≤ i) (ui : i ≤ c) (ne : i≠j) : ¬near G x (p i) := by
    apply target (d:=1) lj uj _ i li (by omega) (by omega)
    intro n hn
    have t := u ⟨n,by omega⟩
    simpa only [team,if_pos hn] using t
  by_cases hit : G.Adj x (p j)
  · exact direct a lj uj edge ex hit mx (fun i li hi => sk i li (by omega) (by omega))
  have sx (i) (li : 1 ≤ i) (ui : i ≤ c) : ¬near G x (p i) := by
    by_cases ne : i=j
    · subst i
      rintro (eq|e)
      · have t := (a 0 j (by omega) (by omega)).2.mp (eq ▸ ex.symm)
        omega
      exact hit e
    exact sk i li ui ne
  have back : G.Adj x (p (c+1)) := by
    by_contra no
    apply np
    refine singlePan (k:=0) a pc edge mx ?_ (by omega)
    intro i hi
    rcases (by omega : i=0 ∨ i=c+1 ∨ (1 ≤ i ∧ i ≤ c)) with z|z|⟨lo,up⟩
    · subst i; exact ⟨ex.ne,iff_of_true ex rfl⟩
    · subst i
      exact ⟨fun e => mx (.inr (e.symm ▸ ((edge (c+1) le_rfl).2.mpr (.inr rfl)).symm)),
        iff_of_false no (by omega)⟩
    exact ⟨fun t => sx i lo up (.inl t),iff_of_false (fun t => sx i lo up (.inr t)) (by omega)⟩

  have nextMv (i : Fin c) : near G (team 1 i) (team 0 i) := by
    simp only [team, Nat.add_zero]
    split
    · exact .inr (step _ (by unfold post; split <;> omega))
    exact .inl rfl
  obtain ⟨y,ey,_,v⟩ := answer (by omega) l nextMv (by rw [head]; exact ex.symm)
  have my : ¬near G y q := by rw [← tail 0]; exact v last
  have sy (i) (ui : i < c) (ne : i≠j-1) : ¬near G y (p i) := by
    apply target (d:=0) lj uj _ i (by omega) ui ne
    intro n hn
    have t := v ⟨n,by omega⟩
    simpa only [team,if_pos hn] using t
  by_cases second : G.Adj y (p (j-1))
  · exact two a lj (by omega) edge ex mx sx ey my second (fun i hi => sy i (by omega) (by omega))
  have mid (i) (hi : i < c) : ¬near G y (p i) := by
    by_cases ne : i=j-1
    · subst i
      rintro (eq|e)
      · exact sx (j-1) (by omega) (by omega) (.inr (eq ▸ ey.symm))
      exact second e
    exact sy i hi ne
  by_cases pen : G.Adj y (p c)
  · obtain ⟨f,_,d⟩ := two a (j:=c+1) (by omega) le_rfl edge ex mx sx ey my
      (by rw [Nat.add_sub_cancel]; exact pen) (fun i hi => mid i (by omega))
    exact (np ⟨f,q,⟨0,by omega⟩,fun i => ⟨(d i).1,(d i).2.trans (by rw [Fin.ext_iff])⟩⟩).elim
  have syc (i) (hi : i ≤ c) : ¬near G y (p i) := by
    rcases lt_or_eq_of_le hi with lt|eq
    · exact mid i lt
    subst i
    rintro (e|e)
    · exact sx c (by omega) le_rfl (.inr (e ▸ ey.symm))
    exact pen e
  exfalso
  apply np
  by_cases rear : G.Adj y (p (c+1))
  · refine singlePan (k:=c+1) a pc edge my ?_ le_rfl
    intro i hi
    rcases lt_or_eq_of_le hi with lt|eq
    · have m := syc i (by omega)
      exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (by omega)⟩
    subst i; exact ⟨rear.ne,iff_of_true rear rfl⟩
  have alt (i) (hi : i ≤ c+1) : x ≠ p i ∧ (G.Adj x (p i) ↔ i=0 ∨ i=c+1) := by
    rcases (by omega : i=0 ∨ i=c+1 ∨ (1 ≤ i ∧ i ≤ c)) with z|z|⟨lo,up⟩
    · subst i; exact ⟨ex.ne,iff_of_true ex (.inl rfl)⟩
    · subst i; exact ⟨back.ne,iff_of_true back (.inr rfl)⟩
    have m := sx i lo up
    exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (by omega)⟩
  obtain ⟨f,hf⟩ := a.loop (by omega) alt
  refine ⟨f,y,⟨c+2,by omega⟩,?_⟩
  intro i
  rw [hf,Fin.ext_iff]
  dsimp only
  split
  · rename_i hi
    rcases lt_or_eq_of_le hi with lt|eq
    · have m := syc i.val (by omega)
      exact ⟨fun t => m (.inl t),iff_of_false (fun t => m (.inr t)) (by omega)⟩
    rw [eq]
    exact ⟨fun t => my (.inr (t.symm ▸ ((edge _ le_rfl).2.mpr (.inr rfl)).symm)),
      iff_of_false rear (by omega)⟩
  exact ⟨ey.ne,iff_of_true ey (by omega)⟩

end LongHolePan

namespace LongHolePan
open LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {c : ℕ}
set_option maxHeartbeats 1800000

def seq (f : SimpleGraph.cycleGraph (c+3) ↪g G) (i : ℕ) :=
  f ⟨if i ≤ c+1 then i+1 else 0,by split <;> omega⟩

def rev (f : SimpleGraph.cycleGraph (c+3) ↪g G) (i : ℕ) :=
  f ⟨if i=0 then 0 else c+3-i,by split <;> omega⟩

theorem both (pc : 2 ≤ c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (l : ¬ CopsCanWinFrom G c (fun i => f ⟨2+i.val,by omega⟩) (f ⟨0,by omega⟩))
    (r : ¬ CopsCanWinFrom G c (fun i => f ⟨3+i.val,by omega⟩) (f ⟨1,by omega⟩))
    (np : ¬HasPan G (c+3)) (j : ℕ) (lo : 2 ≤ j) (hi : j ≤ c) :
    PanAt G (seq f) (f ⟨0,by omega⟩) j ∧ PanAt G (rev f) (f ⟨1,by omega⟩) j := by
  constructor
  · apply chase pc _ _ _ np lo hi
    · intro i k ik sk
      simp only [seq,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
      split_ifs <;> (try simp) <;> try omega
    · intro i hi'
      simp only [seq,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
      split_ifs <;> (try simp) <;> try omega
    · have eq : (fun i : Fin c => seq f (i.val+2)) = (fun i => f ⟨3+i.val,by omega⟩) := by
        funext i
        unfold seq
        apply congrArg f
        apply Fin.ext
        simp only [if_pos (by omega : i.val+2 ≤ c+1)]
        omega
      rw [eq]
      exact r
  · apply chase pc _ _ _ np lo hi
    · intro i k ik sk
      simp only [rev,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
      split_ifs <;> (try simp) <;> try omega
    · intro i hi'
      simp only [rev,f.injective.eq_iff,f.map_rel_iff,Op606Canonical.cycle_nat,Ne,Fin.ext_iff]
      split_ifs <;> (try simp) <;> try omega
    · intro win
      have w := Op606Triangle.reindex (Fin.revPerm (n:=c)) win
      apply l
      have eq : (fun i : Fin c => rev f ((Fin.revPerm i).val+2)) = (fun i => f ⟨2+i.val,by omega⟩) := by
        funext i
        unfold rev
        apply congrArg f
        apply Fin.ext
        simp only [Fin.revPerm_apply,Fin.val_rev,if_neg (by omega : (i.rev).val+2≠0)]
        split_ifs <;> first | contradiction | omega
      rw [eq] at w
      exact w

end LongHolePan

theorem long_hole_cop_failure_forces_pans {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hc : G.Connected) (c : ℕ) (pc : 2 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    (∃ (f : SimpleGraph.cycleGraph (c+3) ↪g G) (z : V) (u : Fin (c+3)),
      ∀ i, z ≠ f i ∧ (G.Adj z (f i) ↔ i=u)) ∨
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G,
      ∀ j : ℕ, 2 ≤ j → ∀ _hj : j ≤ c,
        (∃ g : SimpleGraph.cycleGraph (j+2) ↪g G,
          (∀ i : Fin (j+2), ∀ h : i.val < j, g i = f ⟨i.val+1, by omega⟩) ∧
          ∀ i, f ⟨0,by omega⟩ ≠ g i ∧ (G.Adj (f ⟨0,by omega⟩) (g i) ↔ i.val=0)) ∧
        (∃ g : SimpleGraph.cycleGraph (j+2) ↪g G,
          (∀ i : Fin (j+2), i.val < j → g i = f ⟨if i.val=0 then 0 else c+3-i.val, by split <;> omega⟩) ∧
          ∀ i, f ⟨1,by omega⟩ ≠ g i ∧ (G.Adj (f ⟨1,by omega⟩) (g i) ↔ i.val=0)) := by
  by_cases found : LongHolePan.HasPan G (c+3)
  · exact .inl found
  obtain ⟨f,l,r⟩ := long_hole_two_consecutive_losses G hc c (by omega) hh hl
  refine .inr ⟨f,?_⟩
  intro j lo hi
  obtain ⟨⟨g,hg,ag⟩,⟨k,hk,ak⟩⟩ := LongHolePan.both pc f l r found j lo hi
  refine ⟨⟨g,?_,ag⟩,⟨k,hk,ak⟩⟩
  intro i h
  rw [hg i h,LongHolePan.seq]
  exact congrArg f (Fin.ext (if_pos (by omega)))
