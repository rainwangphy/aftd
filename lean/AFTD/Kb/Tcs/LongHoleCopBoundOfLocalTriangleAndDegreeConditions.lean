import AFTD.Prelude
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
# long_hole_cop_bound_of_local_triangle_and_degree_conditions

Topic: graphs   Node: f636b162ddd3

Provenance: original. Related work: Partial answer to OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 at https://hexagonmath.org/pdf/2612.03129v1 gives t−4 when one of the lengths 4 through t−1 is absent. Uses the pursuit and permutation methods of AFTD OP-606.

Let V be a finite type and G a connected simple graph on V with decidable adjacency. Let t be a natural number at least seven. Suppose G has no induced cycle of length at least t. For every graph embedding f of the cycle graph of order t−1 into G (the relation embedding ↪g, which preserves and reflects adjacency), assume the following two conditions. First, for every i and j, if f(i) and f(j) are adjacent in G then every vertex y adjacent in G to f(i) is nonadjacent to f(j). Second, for every i and every vertex y adjacent to f(i) in G, deg_G(f(i)) + deg_G(y) ≤ 2*t−6. Then t−4 cops have a winning strategy in G.
-/

namespace LongHoleSwap
open LongHoleTrace LongHolePair LongHoleFan
variable {V : Type*} {G : SimpleGraph V} {m c : ℕ} {p : ℕ → V}
set_option maxHeartbeats 1200000

theorem replace (pc : 2 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (r : wide G c p) (mx : ∀ u, Path G u (m+1) → ¬wide G c u) :
    (∃ q, Path G q m ∧ ¬CopsCanWinFrom G c (fun i => q (i.val+2)) (q 0)) ∨
    ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G, ∃ v, (∀ i, v≠g i) ∧
      ∀ i, G.Adj v (g i) ↔ i.val ≤ 1 := by
  obtain ⟨C,l,mv⟩ := r
  let B := fun i : Fin c => p (i.val+2)
  obtain ⟨x,hx,lose⟩ : ∃ x, (x=p 0 ∨ G.Adj (p 0) x) ∧ ¬CopsCanWinFrom G c B x := by
    by_contra! win
    exact l (.step _ _ B (fun i => (mv i).imp_left Eq.symm) win)
  rcases hx with eq|e
  · subst x; exact .inl ⟨p,h,lose⟩
  have clear (i : ℕ) (pi : 2 ≤ i) (bi : i ≤ c+1) : ¬near G x (p i) := by
    intro edge
    apply lose
    apply Op606Rotation.covered_win
    refine ⟨⟨i-2,by omega⟩,?_⟩
    change near G (p (i-2+2)) x
    rw [Nat.sub_add_cancel pi]
    exact flip edge
  have side : G.Adj x (p 1) := by
    by_contra miss
    have all (i) (pi : 1 ≤ i) (bi : i ≤ c+1) : ¬near G x (p i) := by
      by_cases eq : i=1
      · subst i
        rintro (eq|e')
        · exact clear 2 le_rfl (by omega) (.inr (eq.symm ▸ h.edge 1 (by omega)))
        · exact miss e'
      exact clear i (by omega) bi
    rcases h.push e.symm (by omega : 0 < c+1) all with good|⟨i,ii,_,f,_⟩
    · apply mx _ good
      exact ⟨B,lose,fun i => flip (h.walk (i.val+1))⟩
    · exact hh ⟨i+2,by omega,by omega,⟨f⟩⟩
  let q := fun i => p (1+i)
  have hq : Path G q (m-1) := h.drop 1
  have miss (i) (pi : 1 ≤ i) (bi : i ≤ c) : ¬near G x (q i) :=
    clear (1+i) (by omega) (by omega)
  rcases hq.push side (by omega : 0 < c) miss with good|⟨i,li,ui,g,gi⟩
  · left
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at good
    refine ⟨front x q,good,?_⟩
    have same : (fun k : Fin c => front x q (k.val+2)) = B := by
      funext k
      change p (1+(k.val+1)) = p (k.val+2)
      congr 1; omega
    rw [same]
    exact lose
  by_cases longer : c+2 ≤ i
  · exact (hh ⟨i+2,by omega,by omega,⟨g⟩⟩).elim
  have ie : i=c+1 := by omega
  subst i
  have atZero (i : Fin (c+3)) (eq : i.val=0) : g i = x := by
    rw [gi,eq]; rfl
  have past (i : Fin (c+3)) (pi : 1 ≤ i.val) : g i = p i.val := by
    rw [gi]
    cases eq : i.val with
    | zero => omega
    | succ j =>
      change p (1+j) = p (j+1)
      rw [Nat.add_comm]
  right
  refine ⟨g,p 0,?_,?_⟩
  · intro i
    rcases (by omega : i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val) with a|a|a
    · rw [atZero i a]; exact e.ne
    · rw [past i (by omega),a]; exact (h.edge 0 (by omega)).ne
    · rw [past i (by omega)]
      exact fun eq => h.far 0 i.val a (by omega) (.inl eq)
  · intro i
    rcases (by omega : i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val) with a|a|a
    · rw [atZero i a]; exact iff_of_true e (by omega)
    · rw [past i (by omega),a]; exact iff_of_true (h.edge 0 (by omega)) le_rfl
    · rw [past i (by omega)]
      exact iff_of_false (fun adj => h.far 0 i.val a (by omega) (.inr adj)) (by omega)

end LongHoleSwap

namespace LongHoleDegree
open LongHoleTrace LongHolePair LongHoleFan
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {c m j : ℕ}
set_option maxHeartbeats 1200000

def exitAt (G : SimpleGraph V) (p : ℕ → V) (c j : ℕ) (x : V) : Prop :=
  G.Adj x (p 0) ∧ x ≠ p 1 ∧ ∀ i, 1 ≤ i → i ≤ c+1 → (G.Adj x (p i) ↔ i=j)

theorem labels {x : V} {i : ℕ} (h : exitAt G p c j x) (g : exitAt G p c i x)
    (lo : 2 ≤ j) (hi : j ≤ c+1) : j=i :=
  (g.2.2 _ (by omega) hi).mp ((h.2.2 _ (by omega) hi).mpr rfl)

theorem grow [Fintype V] [DecidableRel G.Adj] {a b : ℕ} (P : ℕ → V → Prop)
    (base : Finset V) (sub : base ⊆ G.neighborFinset (p 0))
    (wit : ∀ i, a < i → i ≤ b → ∃ x, exitAt G p c i x ∧ x ∉ base ∧ P i x)
    (pa : 1 ≤ a) (ab : a ≤ b) (bc : b ≤ c+1) :
    ∃ S : Finset V, S ⊆ G.neighborFinset (p 0) ∧ S.card = base.card+(b-a) ∧
      ∀ x ∈ S, x ∈ base ∨ ∃ i, a < i ∧ i ≤ b ∧ exitAt G p c i x ∧ P i x := by
  classical
  induction b,ab using Nat.le_induction with
  | base => exact ⟨base,sub,by simp,fun _ h => .inl h⟩
  | succ b hb ih =>
    obtain ⟨S,ss,num,mem⟩ := ih (fun i l u => wit i l (by omega)) (by omega)
    obtain ⟨x,ex,free,tag⟩ := wit (b+1) (by omega) le_rfl
    have out : x ∉ S := by
      intro h
      obtain ⟨i,l,u,ix,_⟩ := (mem _ h).resolve_left free
      have := labels ex ix (by omega) (by omega)
      omega
    refine ⟨insert x S,Finset.insert_subset ((G.mem_neighborFinset _ _).mpr ex.1.symm) ss,?_,?_⟩
    · rw [Finset.card_insert_of_notMem out,num]; omega
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact .inr ⟨b+1,by omega,le_rfl,ex,tag⟩
      rcases mem _ h with h|⟨i,l,u,iy,t⟩
      · exact .inl h
      · exact .inr ⟨i,l,by omega,iy,t⟩

theorem count [Fintype V] [DecidableRel G.Adj] (e : G.Adj (p 0) (p 1))
    {b : ℕ} (pb : 1 ≤ b) (bc : b ≤ c+1)
    (wit : ∀ i, 2 ≤ i → i ≤ b → ∃ x, exitAt G p c i x) :
    b ≤ G.degree (p 0) := by
  classical
  obtain ⟨S,sub,num,_⟩ := grow (G:=G) (p:=p) (c:=c) (fun _ _ => True) {p 1}
    (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr e))
    (fun i l u => by
      obtain ⟨x,h⟩ := wit i (by omega) u
      exact ⟨x,h,by simpa using h.2.1,trivial⟩) le_rfl pb bc
  have bound := Finset.card_le_card sub
  rw [num, Finset.card_singleton, G.card_neighborFinset_eq_degree] at bound
  omega

theorem countExtra [Fintype V] [DecidableRel G.Adj] (e : G.Adj (p 0) (p 1))
    (lo : 2 ≤ j) (hi : j ≤ c+1)
    (x : ℕ → V) (ex : ∀ i, 2 ≤ i → i ≤ c+1 → exitAt G p c i (x i))
    (dup : ∀ i, j < i → i ≤ c+1 → ∃ y, exitAt G p c i y ∧ y ≠ x i) :
    ∃ S : Finset V, S ⊆ G.neighborFinset (p 0) ∧ S.card = 2*c+2-j ∧
      ∀ z ∈ S, z=p 1 ∨ ∃ i, 2 ≤ i ∧ i ≤ c+1 ∧ exitAt G p c i z := by
  classical
  obtain ⟨A,subA,numA,memA⟩ := grow (G:=G) (p:=p) (c:=c) (a:=j) (b:=c+1)
    (fun i y => y ≠ x i) {p 1} (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr e))
    (fun i l u => by
      obtain ⟨y,h,t⟩ := dup i l u
      exact ⟨y,h,by simpa using h.2.1,t⟩) (by omega) hi le_rfl
  have more (i) (l : 1 < i) (u : i ≤ c+1) : ∃ y, exitAt G p c i y ∧ y ∉ A ∧ True := by
    have h := ex i l u
    refine ⟨x i,h,?_,trivial⟩
    intro hit
    rcases memA _ hit with a|⟨k,_,_,g,n⟩
    · exact h.2.1 (Finset.mem_singleton.mp a)
    · exact n (congrArg x (labels h g l u))
  obtain ⟨S,sub,num,mem⟩ := grow (fun _ _ => True) A subA more le_rfl (by omega) le_rfl
  rw [Finset.card_singleton] at numA
  refine ⟨S,sub,by omega,?_⟩
  intro z hz
  rcases mem z hz with a|⟨i,l,u,h,_⟩
  · rcases memA _ a with s|⟨i,l,u,h,_⟩
    · exact .inl (Finset.mem_singleton.mp s)
    · exact .inr ⟨i,by omega,u,h⟩
  · exact .inr ⟨i,l,u,h⟩


def thrust (c j : ℕ) (p : ℕ → V) (x : V) (i : Fin c) :=
  if i.val+2=j then x else p (i.val+2)

def outside (G : SimpleGraph V) (p : ℕ → V) (c j : ℕ) (x : V) : Prop :=
  ∃ z, G.Adj z (p 0) ∧ (∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i)) ∧
    ¬ CopsCanWinFrom G c (thrust c j p x) z

theorem attack (h : Path G p m) (size : c+1 ≤ m)
    (tf : ∀ y, G.Adj y (p 0) → ¬G.Adj y (p 1))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    {x : V} (lo : 3 ≤ j) (hi : j ≤ c+1) (ex : exitAt G p c j x) :
    outside G p c j x ∨ ∃ y, exitAt G p c j y ∧ y ≠ x := by
  let B := thrust c j p x
  have atX : B ⟨j-2,by omega⟩ = x := by simp [B,thrust,Nat.sub_add_cancel (by omega : 2 ≤ j)]
  have mv (i : Fin c) : B i = p (i.val+2) ∨ G.Adj (p (i.val+2)) (B i) := by
    unfold B thrust
    split
    · rename_i eq
      exact .inr ((ex.2.2 _ (by omega) (by omega)).mpr eq).symm
    · exact .inl rfl
  obtain ⟨y,hy,loss⟩ : ∃ y, (y=p 0 ∨ G.Adj (p 0) y) ∧ ¬CopsCanWinFrom G c B y := by
    by_contra! win
    exact l (.step _ _ B mv win)
  have safe (i) : ¬near G y (B i) :=
    fun z => loss (Op606Rotation.covered_win ⟨i,flip z⟩)
  have miss : ¬near G y x := atX ▸ safe ⟨j-2,by omega⟩
  have e : G.Adj y (p 0) :=
    (hy.resolve_left fun eq => miss (.inr (eq.symm ▸ ex.1.symm))).symm
  have clear (a) (la : 2 ≤ a) (ua : a ≤ c+1) (ne : a≠j) : ¬near G y (p a) := by
    have t := safe ⟨a-2,by omega⟩
    simpa [B,thrust,Nat.sub_add_cancel la,ne] using t
  have diff : y ≠ p 1 := by
    intro eq
    exact clear 2 le_rfl (by omega) (by omega) (.inr (eq.symm ▸ h.edge 1 (by omega)))
  have skip (i) (li : 1 ≤ i) (ui : i ≤ c+1) (ne : i≠j) : ¬near G y (p i) := by
    by_cases a : i=1
    · subst i
      rintro (t|t)
      · exact diff t
      · exact tf y e t
    exact clear i (by omega) ui ne
  by_cases contact : G.Adj y (p j)
  · right
    refine ⟨y,⟨e,diff,fun i li ui => ⟨fun a => ?_,fun eq => eq.symm ▸ contact⟩⟩,fun eq => miss (.inl eq)⟩
    by_contra ne
    exact skip i li ui ne (.inr a)
  left
  refine ⟨y,e,?_,loss⟩
  intro i li ui
  by_cases a : i=j
  · subst i
    rintro (eq|adj)
    · exact h.far 0 j (by omega) (by omega) (.inr (eq ▸ e.symm))
    · exact contact adj
  exact skip i li ui a

noncomputable def rotate (c j : ℕ) (lo : 3 ≤ j) (hi : j ≤ c+1) : Fin c ≃ Fin c :=
  let f : Fin c → Fin c := fun i =>
    ⟨if i.val=0 then j-2 else if i.val+2 ≤ j then i.val-1 else i.val, by split_ifs <;> omega⟩
  have inj : Function.Injective f := by
    intro i k eq
    have d := congrArg Fin.val eq
    simp only [f] at d
    apply Fin.ext
    split_ifs at d <;> omega
  Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩

theorem rearm (h : Path G p m) {x z : V} (lo : 3 ≤ j) (hi : j ≤ c+1) (ex : exitAt G p c j x)
    (loss : ¬ CopsCanWinFrom G c (thrust c j p x) z) {k : ℕ} (lk : 2 ≤ k) (uk : k ≤ j) :
    ready G c k (front z p) := by
  let e := rotate c j lo hi
  refine ⟨fun i => thrust c j p x (e i),fun w => loss ?_,?_⟩
  · have t := Op606Triangle.reindex e.symm w
    simp only [Equiv.apply_symm_apply] at t
    exact t
  intro i
  have val : (e i).val = if i.val=0 then j-2 else if i.val+2 ≤ j then i.val-1 else i.val := rfl
  simp only [thrust,aim,val]
  have one : front z p (i.val+1)=p i.val := rfl
  have two : front z p (i.val+2)=p (i.val+1) := rfl
  rw [one,two]
  by_cases zi : i.val=0
  · rw [if_pos zi,if_pos (by omega),if_pos (by omega),zi]
    exact .inr ex.1
  rw [if_neg zi]
  split
  · rw [if_neg (by omega),show i.val-1+2=i.val+1 by omega]
    split
    · exact flip (h.walk _)
    · exact .inl rfl
  rw [if_neg (by omega),if_neg (by omega)]
  exact flip (h.walk (i.val+1))


theorem edgeThree [Fintype V] [DecidableRel G.Adj] (h : Path G p m) (size : c+1 ≤ m)
    (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u) :
    ∃ y, G.Adj (p 0) y ∧ 3 ≤ G.degree y := by
  classical
  have stop (x : V) (path : Path G (front x p) (m+1))
      (lose : ¬CopsCanWinFrom G c (aim c 3 p) x) : False := by
    apply mx _ path
    refine ⟨aim c 3 p,lose,fun i => ?_⟩
    unfold aim
    split
    · exact .inl rfl
    · exact flip (h.walk (i.val+1))
  obtain ⟨x,xe,xj,loss,_⟩ := openGap h (by decide : 2 ≤ 3) (by omega) size hh (readyA 3 h.walk l) stop
  let B : Fin c → V := fun i => if i.val=0 then p 0 else aim c 3 p i
  have mv (i) : near G (aim c 3 p i) (B i) := by
    unfold B
    split
    · rename_i e
      simp only [aim,e]
      exact .inr (h.edge 0 (by omega)).symm
    · exact .inl rfl
  obtain ⟨z,ez,_,safe⟩ := answer (by omega) loss mv (by simpa [B] using xe.symm)
  have z0 : z ≠ p 0 := by
    intro eq
    exact safe ⟨0,by omega⟩ (.inl (by simpa [B] using eq))
  have z3 : z ≠ p 3 := by
    intro eq
    apply safe ⟨1,by omega⟩
    right
    rw [eq]
    exact (h.edge 2 (by omega)).symm
  have neq : p 0 ≠ p 3 := fun eq => h.far 0 3 (by omega) (by omega) (.inl eq)
  have sub : ({z,p 0,p 3} : Finset V) ⊆ G.neighborFinset x := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [G.mem_neighborFinset]
    rcases hy with rfl|rfl|rfl
    · exact ez.symm
    · exact xe
    · exact xj
  have b := Finset.card_le_card sub
  rw [G.card_neighborFinset_eq_degree] at b
  exact ⟨x,xe.symm,by simpa [z0,z3,neq] using b⟩

theorem escapeCount [Fintype V] [DecidableRel G.Adj]
    (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u)
    {x : V} (lo : 3 ≤ j) (hi : j ≤ c+1) (ex : exitAt G p c j x)
    (o : outside G p c j x) :
    ∃ z, G.Adj (p 0) z ∧ j ≤ G.degree z ∧
      ∀ i, 1 ≤ i → i ≤ c+1 → ¬near G z (p i) := by
  obtain ⟨z,adj,cl,loss⟩ := o
  rcases h.push adj (by omega : 0 < c+1) cl with path|⟨i,ii,_,f,_⟩
  · refine ⟨z,adj.symm,?_,cl⟩
    apply count (p:=front z p) adj (by omega) hi
    intro k lk uk
    have stop (w : V) (path' : Path G (front w (front z p)) (m+1+1))
        (lose : ¬CopsCanWinFrom G c (aim c k (front z p)) w) : False := by
      have short : Path G (front w (front z p)) (m+1) :=
        ⟨path'.walk,fun a b => path'.edge a (by omega),
          fun i l e b => path'.far i l e (by omega)⟩
      apply mx _ short
      refine ⟨aim c k (front z p),lose,fun i => ?_⟩
      unfold aim
      split
      · exact .inl rfl
      · exact flip (path.walk (i.val+1))
    obtain ⟨y,e,ej,_,clear⟩ := openGap path lk (by omega) (by omega) hh
      (rearm h lo hi ex loss lk uk) stop
    refine ⟨y,e,fun eq => clear 1 le_rfl (by omega) (by omega) (.inl eq),
      fun i pi bi => ⟨fun a => ?_,fun eq => eq.symm ▸ ej⟩⟩
    exact Classical.byContradiction fun ne => clear i pi bi ne (.inr a)
  · exact (hh ⟨i+2,by omega,by omega,⟨f⟩⟩).elim

theorem large [Fintype V] [DecidableRel G.Adj] (h : Path G p m) (size : c+1 ≤ m)
    (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (tf : ∀ y, G.Adj y (p 0) → ¬G.Adj y (p 1))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u) :
    ∃ y, G.Adj (p 0) y ∧ 2*c+3 ≤ G.degree (p 0) + G.degree y := by
  classical
  have wit (i : ℕ) : ∃ x, 2 ≤ i → i ≤ c+1 → exitAt G p c i x := by
    by_cases u : 2 ≤ i ∧ i ≤ c+1
    · obtain ⟨x,t⟩ := meet h size hh l mx i u.1 u.2
      exact ⟨x,fun _ _ => t⟩
    exact ⟨p 0,by intros; omega⟩
  choose x ex using wit
  let J := (Finset.Icc 3 (c+1)).filter fun i => outside G p c i (x i)
  have dup (j : ℕ) (lo : 2 ≤ j) (top : ∀ i ∈ J, i ≤ j) :
      ∀ i, j < i → i ≤ c+1 → ∃ y, exitAt G p c i y ∧ y ≠ x i := by
    intro i li ui
    rcases attack h size tf l (by omega : 3 ≤ i) ui (ex i (by omega) ui) with o|more
    · have := top i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,ui⟩,o⟩)
      omega
    exact more
  have e := h.edge 0 (by omega)
  by_cases n : J.Nonempty
  · let j := J.max' n
    obtain ⟨le,o⟩ := Finset.mem_filter.mp (show j ∈ J from J.max'_mem n)
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp le
    obtain ⟨z,adj,d,blank⟩ := escapeCount h size hh mx lo hi (ex j (by omega) hi) o
    obtain ⟨T,sub,num,mem⟩ := countExtra e (by omega : 2 ≤ j) hi x ex
      (dup j (by omega) (fun i hi => Finset.le_max' J i hi))
    have free : z ∉ T := by
      intro hit
      rcases mem z hit with eq|⟨i,li,ui,t⟩
      · exact blank 1 le_rfl (by omega) (.inl eq)
      · exact blank i (by omega) ui (.inr ((t.2.2 i (by omega) ui).mpr rfl))
    have b := Finset.card_le_card (Finset.insert_subset ((G.mem_neighborFinset _ _).mpr adj) sub)
    rw [Finset.card_insert_of_notMem free, num, G.card_neighborFinset_eq_degree] at b
    exact ⟨z,adj,by omega⟩
  obtain ⟨T,sub,num,_⟩ := countExtra e le_rfl (by omega) x ex
    (dup 2 le_rfl (fun i hi => (n ⟨i,hi⟩).elim))
  have b := Finset.card_le_card sub
  rw [num, G.card_neighborFinset_eq_degree] at b
  obtain ⟨y,adj,d⟩ := edgeThree h size pc hh l mx
  exact ⟨y,adj,by omega⟩


theorem middle (pc : 3 ≤ c) (h : Path G p m) (size : c+1 ≤ m)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (l : ¬CopsCanWinFrom G c (fun i => p (i.val+2)) (p 0))
    (mx : ∀ u, Path G u (m+1) → ¬wide G c u) :
    ∃ f : SimpleGraph.cycleGraph (c+3) ↪g G, f ⟨1,by omega⟩=p 0 ∧ f ⟨2,by omega⟩=p 1 := by
  obtain ⟨x,e,miss,meet⟩ := LongHoleFan.meet h size hh l mx (c+1) (by omega) le_rfl
  have clean (i : ℕ) (li : 1 ≤ i) (ui : i < c+1) : ¬near G x (p i) := by
    rintro (eq|a)
    · by_cases q : i=1
      · exact miss (q ▸ eq)
      exact h.far 0 i (by omega) (by omega) (.inr (eq ▸ e.symm))
    · exact (ne_of_lt ui) ((meet i li ui.le).mp a)
  obtain ⟨f,hf⟩ := h.loop e (by omega : 2 ≤ c+1) size ((meet _ (by omega) le_rfl).mpr rfl) clean
  exact ⟨f,hf _,hf _⟩

end LongHoleDegree

theorem long_hole_cop_bound_of_local_triangle_and_degree_conditions {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (t : ℕ) (ht : 7 ≤ t)
    (hh : ¬HasHoleOfLengthAtLeast G t)
    (tf : ∀ f : SimpleGraph.cycleGraph (t-1) ↪g G, ∀ i j, G.Adj (f i) (f j) →
      ∀ y, G.Adj y (f i) → ¬G.Adj y (f j))
    (sum : ∀ f : SimpleGraph.cycleGraph (t-1) ↪g G, ∀ i y, G.Adj (f i) y →
      G.degree (f i) + G.degree y ≤ 2*t-6) :
    HasCopWinStrategy G (t-4) := by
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

  rcases LongHoleSwap.replace (by omega) hu size hh r mx with ⟨p,h,loss⟩|⟨f,y,_,contact⟩
  · obtain ⟨f,h0,h1⟩ := LongHoleDegree.middle pc h size hh loss mx
    have tf' : ∀ y, G.Adj y (p 0) → ¬G.Adj y (p 1) := by
      rw [← h0,← h1]
      apply tf f
      rw [h0,h1]
      exact h.edge 0 (by omega)
    obtain ⟨y,adj,b⟩ := LongHoleDegree.large h size pc hh tf' loss mx
    have cap := sum f ⟨1,by omega⟩ y
    rw [h0] at cap
    have := cap adj
    omega
  · apply tf f ⟨0,by omega⟩ ⟨1,by omega⟩ _ y ((contact _).mpr (by change 0 ≤ 1; omega))
      ((contact _).mpr (by change 1 ≤ 1; omega))
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    exact .inl rfl
