import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# long_hole_cop_failure_forces_subdivided_claw

Topic: graphs   Node: c8e59c6c6dfe

Provenance: original. Related work: Partial answer to OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 at https://hexagonmath.org/pdf/2612.03129v1 gives t−4 when one of the lengths 4 through t−1 is absent. Uses the pursuit and permutation methods of AFTD OP-606. The claw and fork bounds in https://arxiv.org/abs/2610.20129 assume an induced path restriction. The delay argument here does not require one.

Let G be a finite connected simple graph. Let a, b and c be natural numbers with a ≥ 1, 1 ≤ b ≤ 3 and a+b ≤ c. Set T = 2c+4−a when b=1 and T = 2c+4−(a+b) otherwise. Suppose G has no induced cycle of length at least T. If c cops have no winning strategy in G, there is an induced path on a+b+1 vertices numbered 0 through a+b, and a vertex x outside this path whose only neighbor on the path is the vertex numbered b.
-/

namespace LongHoleLag
open LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {c D : ℕ} {L : Fin c → ℕ}
set_option maxHeartbeats 1800000

def bad (G : SimpleGraph V) (L : Fin c → ℕ) (D : ℕ) (w : ℕ → V) (a : ℕ) : Prop :=
  ¬CopsCanWinFrom G c (fun i => w (a+D+L i)) (w a)

theorem assemble (hc : G.Connected) {C : Fin c → V} {r : V}
    (l : ¬ CopsCanWinFrom G c C r) (pos : 0 < D)
    (reach : ∀ i, G.dist (C i) r ≤ D+L i) :
    ∃ w, line G w ∧ bad G L D w 0 := by
  classical
  choose p hp using fun i => hc.exists_walk_length_eq_dist (C i) r
  have endAt (i) (n : ℕ) (e : D+L i ≤ n) : (p i).getVert n = r :=
    (p i).getVert_of_length_le ((hp i).le.trans ((reach i).trans e))
  have step (i) (n : ℕ) : near G ((p i).getVert n) ((p i).getVert (n+1)) := by
    by_cases b : n < (p i).length
    · exact .inr ((p i).adj_getVert_succ b)
    exact .inl (((p i).getVert_of_length_le (by omega)).trans
      ((p i).getVert_of_length_le (by omega)).symm)
  let team (n : ℕ) (w : ℕ → V) (i : Fin c) :=
    if D+L i ≤ n then w (D+L i) else (p i).getVert n
  have aux (n : ℕ) : ∃ w, line G w ∧ w n = r ∧
      ¬CopsCanWinFrom G c (team n w) (w 0) := by
    induction n with
    | zero =>
      refine ⟨fun _ => r,fun _ => .inl rfl,rfl,?_⟩
      have eq : team 0 (fun _ => r) = C := by
        funext i
        unfold team
        rw [if_neg (by omega), SimpleGraph.Walk.getVert_zero]
      rw [eq]
      exact l
    | succ n ih =>
      obtain ⟨w,hw,wr,loss⟩ := ih
      let B (i : Fin c) :=
        if D+L i ≤ n+1 then w (D+L i-1) else (p i).getVert (n+1)
      have legal (i) : near G (team n w i) (B i) := by
        unfold team B
        split_ifs with a b d
        · have e := hw (D+L i-1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ D+L i)] at e
          exact flip e
        · omega
        · rw [show D+L i-1=n by omega,wr]
          have h := step i n
          rwa [endAt i (n+1) d] at h
        · exact step _ _
      obtain ⟨x,hx,lose⟩ : ∃ x, (x=w 0 ∨ G.Adj (w 0) x) ∧ ¬CopsCanWinFrom G c B x := by
        by_contra! win
        exact loss (.step _ _ B (fun i => (legal i).imp_left Eq.symm) win)
      let z : ℕ → V := fun i => Nat.casesOn i x w
      refine ⟨z,?_,wr,?_⟩
      · rintro (_|i)
        · exact hx.imp_right SimpleGraph.Adj.symm
        · exact hw _
      have eq : team (n+1) z = B := by
        funext i
        unfold team B
        split
        · have u : z (D+L i-1+1) = w (D+L i-1) := rfl
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ D+L i)] at u
        · rfl
      rw [eq]
      exact lose
  let n := Finset.univ.sup fun i => D+L i
  obtain ⟨w,hw,_,lose⟩ := aux n
  refine ⟨w,hw,?_⟩
  have eq : team n w = fun i => w (0+D+L i) := by
    funext i
    have bd : D+L i ≤ n := Finset.le_sup (f:=fun j => D+L j) (Finset.mem_univ i)
    unfold team
    rw [if_pos bd,Nat.zero_add]
  rw [eq] at lose
  exact lose

theorem walkDist {w : ℕ → V} (hw : line G w) (i n : ℕ) :
    G.dist (w i) (w (i+n)) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc]
    rcases hw (i+n) with eq|e
    · rw [← eq]; omega
    have := e.diff_dist_adj (u:=w i)
    omega

noncomputable def lead (j : Fin c) : Fin c ≃ Fin c :=
  let f : Fin c → Fin c := fun i =>
    ⟨if i.val=0 then j.val else if i.val ≤ j.val then i.val-1 else i.val, by (repeat' split) <;> omega⟩
  have inj : Function.Injective f := by
    intro i k eq
    have d := congrArg Fin.val eq
    simp only [f] at d
    apply Fin.ext
    split_ifs at d <;> omega
  Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem distant (hc : G.Connected) (pd : 2 ≤ D) (inc : StrictMono L)
    {w : ℕ → V} (hw : line G w) (a : ℕ) (l : bad G L D w a)
    (mn : ∀ d < D, ¬∃ z : ℕ → V, line G z ∧ bad G L d z 0)
    (j : Fin c) : D ≤ G.dist (w a) (w (a+D+L j)) := by
  by_contra! close
  let C := fun i => w (a+D+L i)
  have loss : ¬ CopsCanWinFrom G c (fun i => C (lead j i)) (w a) := by
    intro h
    apply l
    simpa [C] using Op606Triangle.reindex (lead j).symm h
  apply mn (D-1) (by omega)
  apply assemble hc loss (by omega)
  intro i
  have val : (lead j i).val =
      if i.val=0 then j.val else if i.val ≤ j.val then i.val-1 else i.val := rfl
  rw [SimpleGraph.dist_comm]
  unfold C
  by_cases z : i.val=0
  · rw [show lead j i = j from Fin.ext (by rw [val,if_pos z])]
    omega
  by_cases le : i.val ≤ j.val
  · have sma : lead j i < i := by
      change (lead j i).val < i.val
      rw [val,if_neg z,if_pos le]; omega
    have lt := inc sma
    rw [Nat.add_assoc]
    exact (walkDist hw a (D+L (lead j i))).trans (by omega)
  rw [show lead j i=i from Fin.ext (by rw [val,if_neg z,if_neg le])]
  have hgt : j < i := by omega
  have lj := inc hgt
  have seg := walkDist hw (a+D+L j) (L i-L j)
  rw [show a+D+L j+(L i-L j)=a+D+L i by omega] at seg
  exact (show G.dist (w a) (w (a+D+L i)) ≤ G.dist (w a) (w (a+D+L j)) +
    G.dist (w (a+D+L j)) (w (a+D+L i)) from hc.dist_triangle).trans (by omega)

theorem start {L : Fin c → ℕ} (hc : G.Connected) (hl : ¬ HasCopWinStrategy G c) :
    ∃ D : ℕ, ∃ w : ℕ → V, line G w ∧ bad G L D w 0 := by
  let v := hc.nonempty.some
  obtain ⟨r,hr⟩ : ∃ r, ¬ CopsCanWinFrom G c (fun _ => v) r := by
    by_contra! full
    exact hl ⟨_,full⟩
  obtain ⟨p⟩ := hc r v
  refine ⟨p.length,p.getVert,?_,?_⟩
  · intro i
    rcases lt_or_ge i p.length with hi|hi
    · exact .inr (p.adj_getVert_succ hi)
    · exact .inl ((p.getVert_of_length_le hi).trans (p.getVert_of_length_le (by omega)).symm)
  · have e : (fun i : Fin c => p.getVert (0+p.length+L i)) = (fun _ => v) :=
      funext fun _ => p.getVert_of_length_le (by omega)
    unfold bad
    rwa [e,p.getVert_zero]

theorem run (pos : 0 < D) {w : ℕ → V} (hw : line G w) (l : bad G L D w 0) (n : ℕ) :
    ∃ z : ℕ → V, line G z ∧ ∀ a ≤ n, bad G L D z a := by
  induction n with
  | zero =>
    refine ⟨w,hw,fun a ha => ?_⟩
    rwa [show a=0 by omega]
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih
    obtain _|d := D
    · omega
    let C := fun i : Fin c => u (d+L i)
    have ex : ∃ r, near G r (u 0) ∧ ¬ CopsCanWinFrom G c C r := by
      by_contra! full
      refine h 0 (by omega) (.step _ _ C ?_ ?_)
      · intro i
        rw [show 0+(d+1)+L i = d+L i+1 by omega]
        exact (hu (d+L i)).imp_right SimpleGraph.Adj.symm
      · intro r hr
        exact full r (hr.imp_right SimpleGraph.Adj.symm)
    obtain ⟨r,hr,loss⟩ := ex
    let z : ℕ → V := fun i => Nat.casesOn i r u
    refine ⟨z,?_,?_⟩
    · rintro (_|i)
      · exact hr
      · exact hu i
    rintro (_|a) ha
    · have e : (fun i : Fin c => z (0+(d+1)+L i)) = C := by
        funext i
        rw [show 0+(d+1)+L i = d+L i+1 by omega]
      unfold bad
      rw [e]
      exact loss
    · have e : (fun i : Fin c => z (a+1+(d+1)+L i)) = (fun i => u (a+(d+1)+L i)) := by
        funext i
        rw [show a+1+(d+1)+L i = a+(d+1)+L i+1 by omega]
      unfold bad
      rw [e]
      exact h a (by omega)


theorem extract (hc : G.Connected) [Fintype V] (pc : 1 ≤ c)
    (zero : L ⟨0,by omega⟩ = 0) (inc : StrictMono L)
    {t : ℕ} (dense : ∀ k : ℕ, k+3 < t → ∃ i, L i ≤ k ∧ k ≤ L i+1)
    (hh : ¬HasHoleOfLengthAtLeast G t) (hl : ¬HasCopWinStrategy G c) :
    ∃ (z : ℕ → V) (a g : ℕ), line G z ∧ bad G L 2 z a ∧
      3 ≤ g ∧ g+1 < t ∧ (∀ i, 2+L i ≠ g) ∧
      ∃ f : SimpleGraph.cycleGraph (g+1) ↪g G, ∀ i, f i = z (a+i.val) := by
  classical
  have ex := start (L:=L) hc hl
  let D := Nat.find ex
  have mn : ∀ d < D, ¬∃ z : ℕ → V, line G z ∧ bad G L d z 0 :=
    fun _ h => Nat.find_min ex h
  obtain ⟨w,hw,l⟩ : ∃ w, line G w ∧ bad G L D w 0 := Nat.find_spec ex
  have two : 2 ≤ D := by
    by_contra! h
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨0,by omega⟩,?_⟩
    rw [zero]
    rcases (by omega : D=0 ∨ D=1) with e|e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact flip (hw 0)
  obtain ⟨z,hz,loss⟩ := run (by omega : 0<D) hw l (2*Fintype.card V)
  have pair := turn (G:=G) z
  let g := Nat.find pair
  have spec : 2 ≤ g ∧ ∃ a, a+g ≤ 2*Fintype.card V ∧ near G (z a) (z (a+g)) := Nat.find_spec pair
  obtain ⟨lo,a,b,e⟩ := spec
  have here := loss a (by omega)
  have gap : G.dist (z a) (z (a+g)) ≤ 1 := by
    rcases e with eq|adj
    · rw [eq]; simp
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr adj).le
  have bound := distant hc two inc hz a here mn
  have skip (i : Fin c) : D+L i ≠ g := by
    intro eq
    have := bound i
    rw [Nat.add_assoc,eq] at this
    omega
  have dg : D < g := by
    have q := skip ⟨0,by omega⟩
    rw [zero] at q
    by_contra! back
    have h := bound ⟨0,by omega⟩
    rw [zero,Nat.add_zero] at h
    have seg := walkDist hz (a+g) (D-g)
    rw [show a+g+(D-g)=a+D by omega] at seg
    have bd : G.dist (z a) (z (a+D)) ≤
        G.dist (z a) (z (a+g)) + G.dist (z (a+g)) (z (a+D)) := hc.dist_triangle
    omega
  have best (i j : ℕ) (ij : i+2 ≤ j) (jg : j ≤ g) (lt : j < i+g) :
      ¬near G (z (a+i)) (z (a+j)) := by
    intro bad
    apply Nat.find_min pair (show j-i<g by omega)
    exact ⟨by omega,a+i,by omega,by rw [show a+i+(j-i)=a+j by omega]; exact bad⟩
  obtain ⟨f,hf⟩ := LongHoleTrace.close hz (g := g) (by omega) e best
  have ub : g+1 < t := by
    by_contra! high
    exact hh ⟨g+1,high,by omega,⟨f⟩⟩
  obtain ⟨i,u,v⟩ := dense (g-D) (by omega)
  have lead := bound i
  have neq := skip i
  have d : a+D+L i+1=a+g := by omega
  have conn : near G (z (a+D+L i)) (z (a+g)) := d ▸ hz (a+D+L i)
  have tight : G.dist (z a) (z (a+D+L i)) ≤ 2 := by
    rcases conn with eq|edge
    · rw [eq]; omega
    have := edge.diff_dist_adj (u:=z a)
    omega
  have de : D=2 := by omega
  rw [de] at here skip
  exact ⟨z,a,g,hz,here,by omega,ub,skip,f,hf⟩

end LongHoleLag


namespace LongHoleLag
open LongHoleTrace
variable {V : Type*} {G : SimpleGraph V} {c s g a b : ℕ}
set_option maxHeartbeats 1800000

def delay (s : ℕ) (i : Fin c) := i.val + (i.val+1-s)

def limit (c s b : ℕ) := if b=1 then 2*c+4-s else 2*c+3-s

theorem slots (p : 1 ≤ s) (h : s < c) (b : ℕ) (k : ℕ)
    (bd : k+3 < limit c s b) : ∃ i : Fin c, delay s i ≤ k ∧ k ≤ delay s i+1 := by
  unfold limit at bd
  by_cases e : k<s
  · refine ⟨⟨k,by omega⟩,?_⟩
    simp only [delay]; omega
  refine ⟨⟨(k+s-1)/2,by split at bd <;> omega⟩,?_⟩
  simp only [delay]; omega

def target (a b s g : ℕ) (i : Fin c) : ℕ :=
  if i.val<a then i.val+1
  else if 2+delay s i=g+1 then g
  else if 2+delay s i=g-1 ∧ b=1 then g
  else if 2+delay s i=g-3 ∧ b=3 then g-2
  else 2+delay s i


theorem move_cases (a b s g : ℕ) (i : Fin c) :
    (i.val < a ∧ target a b s g i=i.val+1) ∨
    (a ≤ i.val ∧ (
    (2+delay s i=g+1 ∧ target a b s g i=g) ∨
    (2+delay s i≠g+1 ∧ (
    ((2+delay s i=g-1 ∧ b=1) ∧ target a b s g i=g) ∨
    (¬(2+delay s i=g-1 ∧ b=1) ∧ (
    ((2+delay s i=g-3 ∧ b=3) ∧ target a b s g i=g-2) ∨
    (¬(2+delay s i=g-3 ∧ b=3) ∧ target a b s g i=2+delay s i))))))) := by
  unfold target
  by_cases h : i.val<a
  · rw [if_pos h]; exact .inl ⟨h,rfl⟩
  rw [if_neg h]
  refine .inr ⟨le_of_not_gt h,?_⟩
  by_cases e : 2+delay s i=g+1
  · rw [if_pos e]; exact .inl ⟨e,rfl⟩
  rw [if_neg e]
  refine .inr ⟨e,?_⟩
  by_cases u : 2+delay s i=g-1 ∧ b=1
  · rw [if_pos u]; exact .inl ⟨u,rfl⟩
  rw [if_neg u]
  refine .inr ⟨u,?_⟩
  by_cases v : 2+delay s i=g-3 ∧ b=3
  · rw [if_pos v]; exact .inl ⟨v,rfl⟩
  rw [if_neg v]; exact .inr ⟨v,rfl⟩

theorem legal (pa : 1 ≤ a) (pb : 1 ≤ b) (hs : s=a+b-1)
    (sz : a+b+1 ≤ g) (i : Fin c) :
    target a b s g i ≤ 2+delay s i+1 ∧ 2+delay s i ≤ target a b s g i+1 := by
  have d := move_cases a b s g i
  unfold delay at d ⊢
  omega

theorem cover (pa : 1 ≤ a) (pb : 1 ≤ b) (ub : b ≤ 3)
    (hs : s=a+b-1) (h : s < c) (lo : 3 ≤ g) (hi : g+1 < limit c s b)
    (skip : ∀ i : Fin c, 2+delay s i ≠ g) :
    a+b+1 ≤ g ∧ ∀ k : ℕ, (1 ≤ k ∧ k ≤ a) ∨ (g+1-b ≤ k ∧ k ≤ g) →
      ∃ i : Fin c, target a b s g i=k := by
  have size : a+b+1 ≤ g := by
    by_contra! small
    apply skip ⟨g-2,by omega⟩
    simp only [delay]
    omega
  have bd : g ≤ 2*c+2-s := by unfold limit at hi; split at hi <;> omega
  let n := (g+s-3)/2
  have low : s-1 ≤ n := by unfold n; omega
  have high : n < c := by unfold n; omega
  have test := skip ⟨n,high⟩
  simp only [delay] at test
  have eq : 2*n+4 = g+s := by unfold n at *; omega
  have next (ne : b ≠ 1) : n+1<c := by unfold limit at hi; rw [if_neg ne] at hi; omega
  refine ⟨size,?_⟩
  intro k hk
  rcases hk with ⟨l,u⟩|⟨l,u⟩
  · refine ⟨⟨k-1,by omega⟩,?_⟩
    rw [target,if_pos (by dsimp; omega)]
    dsimp; omega
  by_cases e : k=g
  · by_cases one : b=1
    · by_cases q : n<a
      · let idx : Fin c := ⟨n+1,by omega⟩
        refine ⟨idx,?_⟩
        have d := move_cases a b s g idx
        have di : idx.val=n+1 := rfl
        unfold delay at d
        omega
      let idx : Fin c := ⟨n,high⟩
      refine ⟨idx,?_⟩
      have d := move_cases a b s g idx
      have di : idx.val=n := rfl
      unfold delay at d
      omega
    · let idx : Fin c := ⟨n+1,next one⟩
      refine ⟨idx,?_⟩
      have d := move_cases a b s g idx
      have di : idx.val=n+1 := rfl
      unfold delay at d
      omega
  by_cases e' : k+1=g
  · let idx : Fin c := ⟨n,high⟩
    refine ⟨idx,?_⟩
    have d := move_cases a b s g idx
    have di : idx.val=n := rfl
    unfold delay at d
    omega
  let idx : Fin c := ⟨n-1,by omega⟩
  refine ⟨idx,?_⟩
  have d := move_cases a b s g idx
  have di : idx.val=n-1 := rfl
  unfold delay at d
  omega


theorem arms {w : ℕ → V} (hw : line G w) (u : ℕ)
    (l : bad G (delay (c:=c) s) 2 w u)
    (f : SimpleGraph.cycleGraph (g+1) ↪g G) (hf : ∀ i, f i = w (u+i.val))
    (pa : 1 ≤ a) (pb : 1 ≤ b) (ub : b ≤ 3) (hs : s=a+b-1)
    (h : s < c) (lo : 3 ≤ g) (hi : g+1 < limit c s b)
    (skip : ∀ i : Fin c, 2+delay s i ≠ g) :
    ∃ p : SimpleGraph.pathGraph (a+b+1) ↪g G, ∃ x, (∀ i, x≠p i) ∧
      ∀ i, G.Adj x (p i) ↔ i.val=b := by
  obtain ⟨size,all⟩ := cover pa pb ub hs h lo hi skip
  let B (i : Fin c) := w (u+target a b s g i)
  have mv (i : Fin c) : near G (w (u+2+delay s i)) (B i) := by
    have ⟨r,t⟩ := legal pa pb hs size i
    unfold B
    rcases (by omega : u+2+delay s i = u+target a b s g i ∨
        u+2+delay s i+1=u+target a b s g i ∨ u+2+delay s i=u+target a b s g i+1)
      with e|e|e
    · exact .inl (congrArg w e)
    · rw [← e]; exact hw _
    · rw [e]; exact flip (hw _)
  obtain ⟨x,move,lose⟩ : ∃ x, (x=w u ∨ G.Adj (w u) x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  have miss (k : Fin (g+1)) (hk : (1 ≤ k.val ∧ k.val ≤ a) ∨
      (g+1-b ≤ k.val ∧ k.val ≤ g)) : ¬near G x (f k) := by
    obtain ⟨i,eq⟩ := all _ hk
    intro hit
    apply lose
    apply Op606Rotation.covered_win
    refine ⟨i,flip ?_⟩
    unfold B
    rw [eq,← hf]
    exact hit
  let r : Fin (g+1) := ⟨0,by omega⟩
  have origin : f r = w u := by rw [hf]; rfl
  have adj : G.Adj x (f r) := by
    rcases move with eq|e
    · exfalso
      apply miss ⟨1,by omega⟩ (.inl ⟨le_rfl,pa⟩)
      right
      rw [eq,← origin,f.map_rel_iff,Op606Canonical.cycle_nat]
      exact .inl rfl
    rw [origin]
    exact e.symm
  let idx (i : Fin (a+b+1)) : Fin (g+1) :=
    ⟨if i.val<b then g+1-b+i.val else i.val-b,by split <;> omega⟩
  have inj : Function.Injective (fun i => f (idx i)) := by
    intro i j eq
    have val := congrArg Fin.val (f.injective eq)
    simp only [idx] at val
    apply Fin.ext
    split_ifs at val <;> omega
  have rel (i j) : G.Adj (f (idx i)) (f (idx j)) ↔
      (SimpleGraph.pathGraph (a+b+1)).Adj i j := by
    rw [f.map_rel_iff,Op606Canonical.cycle_nat,SimpleGraph.pathGraph_adj]
    simp only [idx,Ne,Fin.ext_iff]
    split <;> first | omega | (split <;> first | omega | (split <;> first | omega | (split <;> omega)))
  have other (i : Fin (a+b+1)) (ne : i.val≠b) : ¬near G x (f (idx i)) := by
    apply miss
    simp only [idx]
    split <;> omega
  have center (i : Fin (a+b+1)) (eq : i.val=b) : idx i=r := by
    apply Fin.ext; simp [idx,eq,r]
  refine ⟨{ toFun := fun i => f (idx i), inj' := inj, map_rel_iff' := by intros; apply rel },x,?_,?_⟩
  · intro i
    change x≠f (idx i)
    by_cases eq : i.val=b
    · rw [center i eq]; exact adj.ne
    exact fun e => other i eq (.inl e)
  · intro i
    change G.Adj x (f (idx i)) ↔ _
    by_cases eq : i.val=b
    · rw [center i eq]; exact iff_of_true adj eq
    exact iff_of_false (fun e => other i eq (.inr e)) eq

end LongHoleLag

theorem long_hole_cop_failure_forces_subdivided_claw {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hc : G.Connected) (c a b : ℕ) (pa : 1 ≤ a) (pb : 1 ≤ b)
    (ub : b ≤ 3) (enough : a+b ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (if b=1 then 2*c+4-a else 2*c+4-(a+b)))
    (hl : ¬HasCopWinStrategy G c) :
    ∃ p : SimpleGraph.pathGraph (a+b+1) ↪g G, ∃ x, (∀ i, x≠p i) ∧
      ∀ i, G.Adj x (p i) ↔ i.val=b := by
  let s := a+b-1
  have pos : 1 ≤ s := by unfold s; omega
  have small : s<c := by unfold s; omega
  let L : Fin c → ℕ := LongHoleLag.delay s
  have zero : L ⟨0,by omega⟩ = 0 := by simp only [L, LongHoleLag.delay]; omega
  have inc : StrictMono L := by
    intro i j lt
    change i.val < j.val at lt
    simp only [L,LongHoleLag.delay]; omega
  have eq : (if b=1 then 2*c+4-a else 2*c+4-(a+b)) = LongHoleLag.limit c s b := by
    unfold LongHoleLag.limit s
    split <;> omega
  rw [eq] at hh
  obtain ⟨z,u,g,hz,l,lo,hi,skip,f,hf⟩ := LongHoleLag.extract hc (by omega) zero inc
    (LongHoleLag.slots pos small b) hh hl
  exact LongHoleLag.arms hz u l f hf pa pb ub rfl small lo hi skip
