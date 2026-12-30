import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_cop_failure_forces_high_degree_asteroidal_triple

Topic: graphs   Node: 484153fa8b9c

Provenance: original. Related work: OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477. Theorem 0.1 gives t−3 cops. Theorem 1 of https://hexagonmath.org/pdf/2612.03129v1 bounds the cop number by the number of hole lengths plus one. Uses the pursuit method of AFTD OP-606.

Let c be at least four. In a finite connected simple graph G with decidable adjacency and no induced cycle of length at least c+4, suppose c cops have no winning strategy. There exist three vertices x,y,z with the following properties. Each has degree at least c+2, and for each there is an induced cycle of length c+3, numbered cyclically from 0 through c+2, on which it is vertex 1 or outside which it lies with just 0 and 1 as cycle neighbors. For each of x, y, z there is a connected vertex set containing the other two and avoiding the chosen vertex and all its neighbors. In particular they form an asteroidal triple.
-/

namespace LongHoleSweep
open LongHoleRoom LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V} {c : ℕ}
set_option maxHeartbeats 1800000

theorem bridge [Fintype V] (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Path G p c) (conn : (G.induce S).Connected) (ha : p 0∈S) (hb : p c∈S)
    (clean : ∀ v∈S, v≠p 0 → v≠p c → ∀ i, 0< i → i< c → ¬near G v (p i)) :
    G.dist (p 0) (p c) ≤ 3 := by
  classical
  by_contra! long
  let A : S := ⟨p 0,ha⟩
  let B : S := ⟨p c,hb⟩
  obtain ⟨q,hq⟩ := conn.exists_walk_length_eq_dist B A
  have len : 4 ≤ q.length := by
    have d := SimpleGraph.dist_le (q.map (SimpleGraph.Embedding.induce S).toHom)
    rw [SimpleGraph.Walk.length_map] at d
    change G.dist (p c) (p 0) ≤ q.length at d
    rw [SimpleGraph.dist_comm] at d
    omega
  have apart (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ q.length) :
      ¬near G (q.getVert i).val (q.getVert j).val := by
    intro hit
    have edge : near (G.induce S) (q.getVert i) (q.getVert j) :=
      hit.elim (fun eq => .inl (Subtype.ext eq)) (fun a => .inr a)
    have m := HolePacking.mild edge B
    have di := (HolePacking.geo conn q hq i (by omega)).1
    have dj := (HolePacking.geo conn q hq j bj).1
    omega
  let w (i : ℕ) := if i < c then p i else (q.getVert (i-c)).val
  have right (i : ℕ) (ci : c ≤ i) : w i = (q.getVert (i-c)).val :=
    if_neg (not_lt.mpr ci)
  have left (i : ℕ) (ic : i ≤ c) : w i = p i := by
    rcases ic.eq_or_lt with eq|lt
    · subst i
      rw [right _ le_rfl,Nat.sub_self,q.getVert_zero] <;> rfl
    exact if_pos lt
  have walk : line G w := by
    intro i
    by_cases small : i < c
    · rw [left _ small.le,left _ (by omega)]
      exact h.walk _
    rw [right _ (by omega),right _ (by omega),show i+1-c = i-c+1 by omega]
    exact (HolePacking.stride q (i-c)).elim
      (fun eq => .inl (congrArg Subtype.val eq)) (fun a => .inr a)
  have wrap : near G (w 0) (w (0+(c+q.length-1))) := by
    rw [Nat.zero_add,left _ (by omega),right _ (by omega),
      show c+q.length-1-c = q.length-1 by omega]
    have e := q.adj_getVert_succ (show q.length-1 < q.length by omega)
    rw [show q.length-1+1 = q.length by omega,q.getVert_of_length_le le_rfl] at e
    exact .inr e.symm
  have far (i j : ℕ) (ij : i+2 ≤ j) (bj : j ≤ c+q.length-1)
      (gap : j < i+(c+q.length-1)) : ¬near G (w (0+i)) (w (0+j)) := by
    rw [Nat.zero_add,Nat.zero_add]
    by_cases small : j ≤ c
    · rw [left _ (by omega),left _ small]
      exact h.far _ _ ij small
    rw [right j (by omega)]
    by_cases tail : c ≤ i
    · rw [right _ tail]
      exact apart _ _ (by omega) (by omega)
    rw [left _ (by omega)]
    by_cases zero : i = 0
    · subst i
      have sep := apart (j-c) q.length (by omega) le_rfl
      rw [q.getVert_of_length_le le_rfl] at sep
      exact fun hit => sep (flip hit)
    have pos := (HolePacking.geo conn q hq (j-c) (by omega)).1
    have neA : (q.getVert (j-c)).val ≠ p 0 := by
      intro eq
      have endAt : q.getVert (j-c) = A := Subtype.ext eq
      rw [endAt,← hq] at pos
      omega
    have neB : (q.getVert (j-c)).val ≠ p c := by
      intro eq
      have startAt : q.getVert (j-c) = B := Subtype.ext eq
      rw [startAt,SimpleGraph.dist_self] at pos
      omega
    exact fun hit => clean _ (q.getVert (j-c)).property neA neB i (by omega) (by omega)
      (flip hit)
  obtain ⟨f,_⟩ := LongHoleTrace.close (a:=0) (g:=c+q.length-1) walk (by omega) wrap far
  exact hh ⟨c+q.length-1+1,by omega,by omega,⟨f⟩⟩

end LongHoleSweep

namespace LongHoleSweep
open LongHoleTrace
variable {V : Type*}

def avoids (G : SimpleGraph V) (z x y : V) :=
  ∃ S : Set V, x ∈ S ∧ y ∈ S ∧ (G.induce S).Connected ∧ ∀ v ∈ S, ¬near G v z

structure Island (G : SimpleGraph V) (x y : V) (S : Set V) : Prop where
  center : x ∈ S
  away : ∀ v ∈ S, ¬near G v y
  closed : HolePacking.sealed G {v | ¬near G v y} S
  conn : (G.induce S).Connected

variable {G : SimpleGraph V} {S T : Set V} {x y z : V}

theorem Island.contains (s : Island G x y S) (hx : x ∈ T)
    (ct : (G.induce T).Connected) (away : ∀ v ∈ T, ¬near G v y) : T ⊆ S := by
  intro v hv
  obtain ⟨q⟩ := ct ⟨x,hx⟩ ⟨v,hv⟩
  have stay (i : ℕ) : (q.getVert i).val ∈ S := by
    induction i with
    | zero =>
      rw [q.getVert_zero]
      exact s.center
    | succ i ih =>
      rcases HolePacking.stride q i with eq|e
      · rw [← eq]
        exact ih
      exact s.closed _ ih _ (away _ (q.getVert (i+1)).property) e
  have last := stay q.length
  rw [q.getVert_of_length_le le_rfl] at last
  exact last

theorem Island.grow [Fintype V] (s : Island G x y S) (t : Island G x z T)
    (walk : avoids G z x y) (miss : ¬avoids G y x z) : S.ncard < T.ncard := by
  obtain ⟨U,xu,yu,cu,au⟩ := walk
  have zy : ¬near G z y := fun e => au y yu (flip e)
  have out : z ∉ S := fun h => miss ⟨S,s.center,h,s.conn,s.away⟩
  have far (v) (hv : v ∈ S) : ¬near G v z := by
    rintro (eq|e)
    · exact out (eq ▸ hv)
    exact out (s.closed v hv z zy e)
  have sub := t.contains s.center s.conn far
  have yt := t.contains xu cu au yu
  by_contra! le
  have eq := Set.eq_of_subset_of_ncard_le sub le
  exact s.away y (eq.symm ▸ yt) (.inl rfl)

set_option maxHeartbeats 1600000 in
theorem ast [Fintype V] (G : SimpleGraph V) (H : V → Prop) (non : ∃ x, H x)
    (escape : ∀ x y, H x → H y → ∃ z, H z ∧ avoids G z x y) :
    ∃ x y z, H x ∧ H y ∧ H z ∧ avoids G x y z ∧ avoids G y x z ∧ avoids G z x y := by
  classical
  have get (u v : V) : ∃ S, ¬near G u v → Island G u v S := by
    by_cases h : near G u v
    · exact ⟨∅,fun no => (no h).elim⟩
    obtain ⟨S,mem,sub,cl,conn⟩ := HolePacking.region
      (D:={a | ¬near G a v}) (v:=u) h G
    exact ⟨S,fun _ => ⟨mem,fun _ ha => sub ha,cl,conn⟩⟩
  choose K hK using get
  let P := (Finset.univ : Finset (V × V)).filter fun p =>
    H p.1 ∧ H p.2 ∧ ¬near G p.1 p.2
  have mem (u v : V) (hu : H u) (hv : H v) (m : ¬near G u v) : (u,v) ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu,hv,m⟩
  have ne : P.Nonempty := by
    obtain ⟨u,hu⟩ := non
    obtain ⟨v,hv,U,uu,_,_,af⟩ := escape u u hu hu
    exact ⟨(u,v),mem u v hu hv (af u uu)⟩
  -- Maximize one side first. A witness outside that component would enlarge it.
  let f (p : V × V) := (K p.1 p.2).ncard
  let g (p : V × V) := (K p.2 p.1).ncard
  obtain ⟨p,hp,top⟩ := Finset.exists_max_image P f ne
  let R := P.filter fun q => f q = f p
  have nr : R.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  obtain ⟨⟨x,y⟩,hr,best⟩ := Finset.exists_max_image R g nr
  obtain ⟨hp',eq⟩ := Finset.mem_filter.mp hr
  obtain ⟨hx,hy,xy⟩ : H x ∧ H y ∧ ¬near G x y := (Finset.mem_filter.mp hp').2
  have sx := hK x y xy
  have sy := hK y x (fun e => xy (flip e))
  obtain ⟨z,hz,w⟩ := escape x y hx hy
  obtain ⟨U,xu,yu,cu,au⟩ := w
  have xz := au x xu
  have yz := au y yu
  have zy : ¬near G z y := fun e => yz (flip e)
  have sub : f (x,z) ≤ f (x,y) := (top _ (mem x z hx hz xz)).trans eq.ge
  have path : avoids G y x z := by
    by_contra fail
    exact (not_lt_of_ge sub) (sx.grow (hK x z xz) ⟨U,xu,yu,cu,au⟩ fail)
  refine ⟨x,y,z,hx,hy,hz,?_,path,⟨U,xu,yu,cu,au⟩⟩
  -- Replacing x by z now preserves the first side and can only enlarge the other.
  have zmem : z ∈ K x y := by
    obtain ⟨T,xt,zt,ct,at'⟩ := path
    exact sx.contains xt ct at' zt
  have incl : K x y ⊆ K z y := (hK z y zy).contains zmem sx.conn sx.away
  have tied : f (z,y) = f p :=
    le_antisymm (top _ (mem z y hz hy zy)) (eq.ge.trans (Set.ncard_le_ncard incl))
  have zr : (z,y) ∈ R := Finset.mem_filter.mpr ⟨mem z y hz hy zy,tied⟩
  by_contra fail
  exact (not_lt_of_ge (best _ zr)) (sy.grow (hK y z yz) ⟨U,yu,xu,cu,au⟩ fail)

end LongHoleSweep

namespace LongHoleSweep
open LongHoleRoom LongHoleTrace LongHolePair
variable {V : Type*} {G : SimpleGraph V} {p : ℕ → V} {S : Set V}
  {c m a : ℕ} {r y : V}
set_option maxHeartbeats 1800000

def strip (p : ℕ → V) (a i : ℕ) := p (a+i)

theorem partPath (h : Path G p m) (am : a+c ≤ m) : Path G (strip p a) c := by
  have g := h.drop a
  exact ⟨g.walk,fun i hi => g.edge i (by omega),fun i j l u => g.far i j l (by omega)⟩

def lose (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (a : ℕ) (r : V) :=
  ¬CopsCanWinFrom G c (fun i => p (a+i.val)) r

theorem free (l : lose G c p a r) (pc : 0< c) : r∈safe G (strip p a) (c-1) := by
  intro i hi hit
  exact l (Op606Rotation.covered_win ⟨⟨i,by omega⟩,flip hit⟩)

theorem slide (h : Path G p m) (l : lose G c p a r) :
    ∃ y, near G r y ∧ lose G c p (a+1) y := by
  by_contra! no
  apply l
  apply CopsCanWinFrom.step _ _ (fun i => p (a+1+i.val))
  · intro i
    rw [show a+1+i.val=a+i.val+1 by omega]
    exact (h.walk _).imp_left Eq.symm
  exact fun z hz => Classical.byContradiction (no z (hz.imp_left Eq.symm))

theorem attach (cl : HolePacking.sealed G (safe G (strip p a) (c-1)) S)
    (hx : y∈S) (h : Path G p m) (pc : 0< c) (am : a+c ≤ m+1)
    (k : ℕ) (km : k≤ m) (hit : near G y (p k)) (out : y∈safe G (strip p a) (c-1)) :
    (0< a ∧ ∃ x∈S, near G x (p (a-1))) ∨ (a+c≤ m ∧ ∃ x∈S, near G x (p (a+c))) := by
  have join (i) (mem : p i ∈ S) (j) (e : near G (p i) (p j)) (hj : j ≤ m)
      (sep : j+2 ≤ a ∨ a+c < j) : p j∈S := by
    rcases e with eq|adj
    · exact eq ▸ mem
    refine cl _ mem _ ?_ adj
    intro t ht edge
    rcases sep with lo|hi
    · exact h.far j (a+t) (by omega) (by omega) edge
    exact h.far (a+t) j (by omega) hj (flip edge)
  have init (i) (e : near G y (p i)) (hi : i≤ m) (sep : i+2≤ a ∨ a+c< i) : p i∈S := by
    rcases e with eq|adj
    · exact eq ▸ hx
    refine cl _ hx _ ?_ adj
    intro t ht edge
    rcases sep with lo|u
    · exact h.far i (a+t) (by omega) (by omega) edge
    exact h.far (a+t) i (by omega) hi (flip edge)
  have split : k< a ∨ a+c≤ k := by
    by_contra! bad
    apply out (k-a) (by omega)
    rwa [strip,Nat.add_sub_of_le bad.1]
  rcases split with lo|hi
  · left
    refine ⟨by omega,?_⟩
    by_cases e : k=a-1
    · exact ⟨y,hx,e ▸ hit⟩
    have base := init k hit km (.inl (by omega))
    have lineUp (i) (ki : k≤ i) (ia : i+2≤ a) : p i ∈ S := by
      induction i, ki using Nat.le_induction with
      | base => exact base
      | succ i le ih => exact join i (ih (by omega)) _ (h.walk i) (by omega) (.inl ia)
    exact ⟨_,lineUp (a-2) (by omega) (by omega),move h.walk _ _ (by omega) (by omega)⟩
  right
  refine ⟨by omega,?_⟩
  by_cases e : k=a+c
  · exact ⟨_,hx,e ▸ hit⟩
  have base := init k hit km (.inr (by omega))
  have down (i) (ik : i≤ k) (lo : a+c< i) : p i∈S := by
    have aux (d : ℕ) (u : a+c< k-d) : p (k-d)∈S := by
      induction d with
      | zero => simpa only [Nat.sub_zero] using base
      | succ d ih =>
        exact join _ (ih (by omega)) _ (move h.walk _ _ (by omega) (by omega))
          (by omega) (.inr u)
    have t := aux (k-i) (by omega)
    rwa [show k-(k-i)=i by omega] at t
  exact ⟨_,down (a+c+1) (by omega) (by omega),flip (h.walk (a+c))⟩

variable [Fintype V] [DecidableRel G.Adj]

def covers (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (c m : ℕ) (p : ℕ → V) :=
  ∀ x, c+2 ≤ G.degree x → Active G c x → ∃ i≤ m, near G x (p i)

theorem sides (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Path G p m) (cv : covers G c m p) (am : a+c ≤ m+1) (l : lose G c p a r)
    (hr : r∈S) (cl : HolePacking.sealed G (safe G (strip p a) (c-1)) S) :
    (0< a ∧ ∃ x∈S, near G x (p (a-1))) ∨ (a+c≤ m ∧ ∃ x∈S, near G x (p (a+c))) := by
  let T := S ∩ safe G (strip p a) (c-1)
  have room : Room G (strip p a) T (c-1) :=
    ⟨partPath h (by omega),Set.inter_subset_right,fun x hx z hz xz => ⟨cl _ hx.1 _ hz xz,hz⟩⟩
  have w : LongHoleLocal.quiet G c (c-1) (strip p a) r := by
    have eq : LongHoleLocal.hold c (c-1) (strip p a) = fun i : Fin c => p (a+i.val) := by
      funext i
      unfold LongHoleLocal.hold
      rw [min_eq_left (by omega : i.val ≤ c-1)]
      rfl
    unfold LongHoleLocal.quiet
    rw [eq]
    exact l
  have e : LongHoleLocal.mark G c (c-1) T :=
    ⟨_,_,room,⟨hr,free l (by omega)⟩,.inl ⟨by omega,w⟩⟩
  obtain ⟨x,hx,hi,ac⟩ := LongHoleLocal.extract hc pc hh e
  obtain ⟨k,km,t⟩ := cv x hi ac
  exact attach cl hx.1 h (by omega) am k km t hx.2

def forward (G : SimpleGraph V) (c : ℕ) (p : ℕ → V) (a : ℕ) (r : V) : Prop :=
  ∀ S, r∈S → HolePacking.sealed G (safe G (strip p a) (c-1)) S →
    ∃ x∈S, near G x (p (a+c))

theorem step (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Path G p m) (cv : covers G c m p) (am : a+c ≤ m)
    (far : 3 < G.dist (p a) (p (a+c))) (l : lose G c p a r) (fw : forward G c p a r) :
    ∃ y, lose G c p (a+1) y ∧ (a+1+c ≤ m ∧ forward G c p (a+1) y) := by
  obtain ⟨y,e,t⟩ := slide h l
  let D := {v | v=p a ∨ v=p (a+c) ∨ ∀ i, 0< i → i< c → ¬near G v (p (a+i))}
  have old : safe G (strip p a) (c-1) ⊆ D :=
    fun x hx => .inr (.inr (fun i _ hi => hx i (by omega)))
  have new : safe G (strip p (a+1)) (c-1) ⊆ D := by
    intro x hx
    right; right
    intro i lo hi
    have z := hx (i-1) (by omega)
    rwa [strip,show a+1+(i-1)=a+i by omega] at z
  obtain ⟨R,rr,sub,cl,conn⟩ := HolePacking.region (old (free l (by omega))) G
  have yr : y∈R := e.elim (fun eq => eq ▸ rr) (cl _ rr _ (new (free t (by omega))))
  obtain ⟨x,hx,hb⟩ := fw R rr (fun u hu v hv => cl u hu v (old hv))
  have rb : p (a+c) ∈ R := hb.elim (fun eq => eq ▸ hx) (cl _ hx _ (.inr (.inl rfl)))
  have notLeft : p a∉R := by
    intro ra
    apply (not_le_of_gt far)
    apply bridge pc hh (partPath h am) conn (by simpa [strip] using ra) rb
    intro v hv na nb
    rcases sub hv with eq|eq|clean
    · exact (na (by simpa [strip] using eq)).elim
    · exact (nb eq).elim
    exact clean
  have advance (T : Set V) (yt : y∈T)
      (sh : HolePacking.sealed G (safe G (strip p (a+1)) (c-1)) T) :
      a+1+c ≤ m ∧ ∃ z∈T, near G z (p (a+1+c)) := by
    have st : HolePacking.sealed G (safe G (strip p (a+1)) (c-1)) (R ∩ T) :=
      fun u hu v hv uv => ⟨cl _ hu.1 _ (new hv) uv,sh _ hu.2 _ hv uv⟩
    rcases sides (S:=R ∩ T) hc pc hh h cv (by omega) t ⟨yr,yt⟩ st with ⟨_,z,hz,mz⟩|⟨bound,z,hz,mz⟩
    · rw [Nat.add_sub_cancel] at mz
      exact (notLeft (mz.elim (fun eq => eq ▸ hz.1) (cl _ hz.1 _ (.inl rfl)))).elim
    exact ⟨bound,z,hz.2,mz⟩
  exact ⟨y,t,(advance Set.univ (Set.mem_univ _) (fun _ _ _ _ _ => Set.mem_univ _)).1,
    fun T yt sh => (advance T yt sh).2⟩

theorem sweep (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (h : Path G p m)
    (far : ∀ a, a+c≤ m → 3 < G.dist (p a) (p (a+c))) : ¬covers G c m p := by
  intro cv
  have loss (C : Fin c → V) : ∃ r, ¬CopsCanWinFrom G c C r := by
    by_contra! no
    exact hl ⟨C,no⟩
  by_cases short : m< c
  · obtain ⟨r,l⟩ := loss (LongHoleLocal.hold c m p)
    have fr : r∈safe G p m := by
      intro i hi hit
      apply l
      apply Op606Rotation.covered_win
      refine ⟨⟨i,by omega⟩,flip ?_⟩
      change near G r (p (min i m))
      rwa [min_eq_left hi]
    have room : Room G p (safe G p m) m := ⟨h,Set.Subset.rfl,fun _ _ _ hv _ => hv⟩
    have e : LongHoleLocal.mark G c m (safe G p m) := ⟨p,r,room,fr,.inl ⟨short,l⟩⟩
    obtain ⟨x,hx,hi,ac⟩ := LongHoleLocal.extract hc pc hh e
    obtain ⟨i,im,t⟩ := cv x hi ac
    exact hx _ im t
  have run (a : ℕ) : ∃ r, lose G c p a r ∧ a+c ≤ m ∧ forward G c p a r := by
    induction a with
    | zero =>
      obtain ⟨r,l⟩ := loss (fun i => p (0+i.val))
      have t : lose G c p 0 r := l
      refine ⟨r,t,by omega,?_⟩
      intro S hr cl
      rcases sides hc pc hh h cv (by omega) t hr cl with left | right
      · have := left.1
        omega
      exact right.2
    | succ a ih =>
      obtain ⟨r,l,b,fw⟩ := ih
      exact step hc pc hh h cv b (far a b) l fw
  obtain ⟨r,l,b,fw⟩ := run m
  omega

theorem byGeo (hc : G.Connected) (pc : 4 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (hl : ¬HasCopWinStrategy G c) (x y : V) :
    ∃ z, (c+2 ≤ G.degree z ∧ Active G c z) ∧ avoids G z x y := by
  obtain ⟨q,hq⟩ := hc.exists_walk_length_eq_dist x y
  have sep (i j : ℕ) (hi : i ≤ q.length) (hj : j ≤ q.length) :
      j ≤ i+G.dist (q.getVert i) (q.getVert j) := by
    have b : G.dist x (q.getVert j) ≤ G.dist x (q.getVert i) +
        G.dist (q.getVert i) (q.getVert j) := hc.dist_triangle
    rwa [(HolePacking.geo hc q hq j hj).1,(HolePacking.geo hc q hq i hi).1] at b
  have path : Path G q.getVert q.length := by
    refine ⟨HolePacking.stride q,fun _ hi => q.adj_getVert_succ hi,?_⟩
    intro i j gap hi hit
    have d := HolePacking.mild hit x
    have := (HolePacking.geo hc q hq j hi).1
    have := (HolePacking.geo hc q hq i (by omega)).1
    omega
  have far (a) (b : a+c≤ q.length) : 3 < G.dist (q.getVert a) (q.getVert (a+c)) := by
    have := sep a (a+c) (by omega) b
    omega
  have no := sweep hc (by omega) hh hl path far
  by_contra none
  apply no
  intro v hi ac
  by_contra miss
  apply none
  refine ⟨v,⟨hi,ac⟩,{u | u∈q.support},q.start_mem_support,q.end_mem_support,q.connected_induce_support,?_⟩
  intro u hu hit
  obtain ⟨i,eq,b⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hu
  exact miss ⟨i,b,by rw [eq]; exact flip hit⟩

end LongHoleSweep

theorem long_hole_cop_failure_forces_high_degree_asteroidal_triple {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 4 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c) :
    ∃ x y z : V, (∀ v, v=x ∨ v=y ∨ v=z → c+2 ≤ G.degree v ∧
      ∃ g : SimpleGraph.cycleGraph (c+3) ↪g G,
        v = g ⟨1,by omega⟩ ∨
        (∀ i, v ≠ g i ∧ (G.Adj v (g i) ↔ i.val=0 ∨ i.val=1))) ∧
      (∃ S : Set V, y∈S ∧ z∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠x ∧ ¬G.Adj u x) ∧
      (∃ S : Set V, x∈S ∧ z∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠y ∧ ¬G.Adj u y) ∧
      (∃ S : Set V, x∈S ∧ y∈S ∧ (G.induce S).Connected ∧
        ∀ u∈S, u≠z ∧ ¬G.Adj u z) := by
  let H (v : V) := c+2 ≤ G.degree v ∧ LongHoleRoom.Active G c v
  have non : ∃ x, H x :=
    long_hole_cop_failure_forces_high_degree_on_hole_or_cap G hc c (by omega) hh hl
  obtain ⟨x,y,z,hx,hy,hz,s,t,u⟩ := LongHoleSweep.ast G H non
    (fun x y _ _ => LongHoleSweep.byGeo hc pc hh hl x y)
  have cvt (a b d : V) (e : LongHoleSweep.avoids G a b d) :
      ∃ S : Set V, b∈S ∧ d∈S ∧ (G.induce S).Connected ∧ ∀ w∈S, w≠a ∧ ¬G.Adj w a := by
    obtain ⟨S,hb,hd,hc,ha⟩ := e
    exact ⟨S,hb,hd,hc,fun w hw => not_or.mp (ha w hw)⟩
  refine ⟨x,y,z,?_,cvt _ _ _ s,cvt _ _ _ t,cvt _ _ _ u⟩
  intro v hv
  have h : H v := by rcases hv with rfl|rfl|rfl <;> assumption
  obtain ⟨d,g,a⟩ := h
  exact ⟨d,g,a.imp And.left And.left⟩
