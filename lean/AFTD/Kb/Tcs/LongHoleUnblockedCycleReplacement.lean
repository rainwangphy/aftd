import AFTD.Prelude
import AFTD.Kb.Tcs.LongHoleUnblockedFailureForcesAsteroidalCaps
import AFTD.Kb.Tcs.LongHoleUnblockedLossForcesOppositeBranches
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeAsteroidalTriple
import AFTD.Kb.Tcs.LongHoleCopFailureForcesThreeLosingComponents
import AFTD.Kb.Tcs.LongHoleCopFailureForcesPrivateSquarePairs
import AFTD.Kb.Tcs.LongHoleCopLossForcesHighDegreeInSameComponent
import AFTD.Kb.Tcs.LongHoleCopFailureForcesHighDegreeOnHoleOrCap
import AFTD.Kb.Tcs.LongHoleCopFailureForcesOverlappingCycles
import AFTD.Kb.Tcs.LongHoleTwoConsecutiveLosses
import AFTD.Kb.Tcs.CopFailureOffShortestPath
import AFTD.Kb.Tcs.HasHoleOfLengthAtLeast
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeTriangleVerticesComplementAcyclic

/-!
# long_hole_unblocked_cycle_replacement

Topic: graphs   Node: 5ebc353b4df0

Provenance: helper lemma. OP-4150, Conjecture 0.1 of https://arxiv.org/abs/2001.00477 for cutoffs at least seven. Uses the induced path pursuit of OP-606 and the minimum region in long_hole_cop_loss_forces_high_degree_in_same_component.

Let c be at least three and assume the cops have no winning strategy with c cops on a finite connected graph of chordality at most c+3. Suppose there is no blocked full position as in long_hole_cop_failure_forces_blocked_full_path. For each induced cycle H of length c+3, either a high-degree cap with the two aligned losses and the gap specified in LongHoleBeyond.charged lies outside the closed neighborhood of H, or at least two distinct sites admit replacements with losing positions on H. More precisely, for any specified site i, there is a cyclic ordering b,a,p(0),...,p(c) of H with b different from that site. Some z outside H sees both a and p(c), misses p(0) through p(c-1), and escapes with one cop on each of p(0) through p(c-1) and the cops to move. Adjacency to b is unrestricted.
-/

namespace LongHoleCircuit
open LongHoleRoom LongHoleTrace LongHolePair LongHoleFork LongHoleLocal LongHoleBeyond
variable {V : Type*} {G : SimpleGraph V} {c j : ℕ} {H T : Set V}
    {p : ℕ → V} {a b x y r u d : V}
set_option maxHeartbeats 1300000

structure Rim (G : SimpleGraph V) (c : ℕ) (H : Set V) (p : ℕ → V) (a b : V) : Prop where
  path : Path G p c
  first : gate G p c a
  last : G.Adj b (p c)
  miss : ∀ i, i < c → ¬near G b (p i)
  link : G.Adj a b
  sites : ∀ z, z∈H ↔ z=a ∨ z=b ∨ ∃ i ≤ c, z=p i

def twin (G : SimpleGraph V) (c : ℕ) (H : Set V) (d : V) :=
  ∃ p a b z, Rim G c H p a b ∧ b ≠ d ∧ z∉H ∧ G.Adj z a ∧ G.Adj z (p c) ∧
    (∀ i, i < c → ¬near G z (p i)) ∧ bad G p z c c

theorem Rim.reverse (h : Rim G c H p a b) : Rim G c H (LongHoleRoom.back p c) b a := by
  have rm : Room G p (safe G p c) c := ⟨h.path,Set.Subset.rfl,fun _ _ _ hy _ => hy⟩
  refine ⟨(reverseRoom rm).path,?_,?_,?_,h.link.symm,?_⟩
  · exact ⟨h.last,fun i lo hi => h.miss (c-i) (by omega)⟩
  · simpa only [LongHoleRoom.back,Nat.sub_self] using h.first.1
  · exact fun i hi => h.first.2 (c-i) (by omega) (by omega)
  intro z
  rw [h.sites]
  constructor
  · rintro (e|e|⟨i,hi,e⟩)
    · exact .inr (.inl e)
    · exact .inl e
    exact .inr (.inr ⟨c-i,by omega,by rwa [LongHoleRoom.back,show c-(c-i)=i by omega]⟩)
  rintro (e|e|⟨i,hi,e⟩)
  · exact .inr (.inl e)
  · exact .inl e
  exact .inr (.inr ⟨c-i,by omega,e⟩)

theorem Rim.shift (pc : 3 ≤ c) (h : Rim G c H p a b) :
    Rim G c H (front a p) b (p c) := by
  refine ⟨extendPath pc h.path h.first,⟨h.link.symm,?_⟩,?_,?_,h.last,?_⟩
  · rintro (_|i) lo hi
    · omega
    exact h.miss i (by omega)
  · rw [show c=c-1+1 by omega] -- rewrite both occurrences
    change G.Adj (p (c-1+1)) (p (c-1))
    exact (h.path.edge _ (by omega)).symm
  · rintro (_|i) hi hit
    · exact h.first.2 c (by omega) le_rfl (flip hit)
    exact h.path.far i c (by omega) le_rfl (flip hit)
  intro z
  rw [h.sites]
  constructor
  · rintro (e|e|⟨i,hi,e⟩)
    · exact .inr (.inr ⟨0,by omega,e⟩)
    · exact .inl e
    rcases lt_or_eq_of_le hi with lt|eq
    · exact .inr (.inr ⟨i+1,lt,e⟩)
    exact .inr (.inl (by rwa [← eq]))
  rintro (e|e|⟨(_|i),hi,e⟩)
  · exact .inr (.inl e)
  · exact .inr (.inr ⟨c,le_rfl,e⟩)
  · exact .inl e
  exact .inr (.inr ⟨i,by omega,e⟩)

theorem Rim.other (_pc : 3 ≤ c) (h : Rim G c H p a b)
    (bd : b ≠ d) (l : bad G p r c c) (ne : r≠b) (ra : G.Adj r a) (rc : G.Adj r (p c)) :
    twin G c H d := by
  have off (i) (hi : i < c) : ¬near G r (p i) := by
    intro hit
    apply l
    apply Op606Rotation.covered_win
    refine ⟨⟨i,hi⟩,flip ?_⟩
    simpa only [LongHoleRoom.roster,pos,if_pos hi] using hit
  refine ⟨p,a,b,r,h,bd,?_,ra,rc,off,l⟩
  intro hr
  rcases (h.sites r).mp hr with eq|eq|⟨i,hi,eq⟩
  · exact ra.ne eq
  · exact ne eq
  rcases lt_or_eq_of_le hi with lt|e
  · exact off i lt (.inl eq)
  exact rc.ne (by rwa [← e])

variable [Fintype V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem confine (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (h : Rim G c H p a b) (room : Room G p T c) (conn : (G.induce T).Connected)
    (hu : u∈T) (au : G.Adj a u) :
    HolePacking.sealed G (safe G (front a p) c) T := by
  intro v hv z hz vz
  apply room.closed v hv z _ vz
  have off (i) (hi : i < c) : ¬near G z (p i) := hz (i+1) hi
  intro i hi hit
  rcases lt_or_eq_of_le hi with lt|eq
  · exact off i lt hit
  subst i
  have zc := hit.resolve_left (fun e => room.outside hv c le_rfl (.inr (e ▸ vz)))
  exact hz 0 (by omega) (.inr
    (LongHoleRoom.cross pc hh h.path h.first hu au room.outside conn hv vz zc off).symm)

theorem peel (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b)
    (cv : ∀ v, charged G c v → ∃ w∈H, near G v w)
    (bd : b ≠ d) (room : Room G p T c) (conn : (G.induce T).Connected)
    (hr : r∈T) (jc : j ≤ c) (l : bad G p r c j)
    (off : ∀ v∈T, ¬near G v b) : twin G c H d := by
  have touch (v) (hv : v∈T) (ac : charged G c v) : G.Adj a v := by
    obtain ⟨w,hw,e⟩ := cv v ac
    rcases (h.sites w).mp hw with eq|eq|⟨i,hi,eq⟩
    · subst w
      exact (e.resolve_left (fun z => room.outside hv 0 (by omega) (.inr (z.symm ▸ h.first.1)))).symm
    · exact (off v hv (eq ▸ e)).elim
    exact (room.outside hv i hi (eq ▸ e)).elim
  obtain ⟨u,hu,ac⟩ := charge hc pc hh un
    (show mark G c c T from ⟨p,r,room,hr,.inr ⟨rfl,j,jc,l⟩⟩)
  have au := touch u hu ac
  have cl := confine pc hh h room conn hu au
  obtain ⟨z,e,k,miss⟩ := align h.path.walk (le_refl c) l
  have safeZ (i) (hi : i < c) : ¬near G z (p i) := miss i hi.le (by omega)
  have out : z∉T := by
    intro zt
    have short : Path G p (c-1) := ⟨h.path.walk,fun i hi => h.path.edge _ (by omega),
      fun i k ik hk => h.path.far _ _ ik (by omega)⟩
    have ga : gate G p (c-1) a := ⟨h.first.1,fun i lo hi => h.first.2 _ lo (by omega)⟩
    obtain ⟨y,i,ey,sy,ic,m⟩ := fromFull pc un short ga (fun _ hi => safeZ _ (by omega)) k
    have yt : y∈T := ey.elim (fun eq => eq.symm ▸ zt) (fun d => cl _ zt _ sy d.symm)
    let D := T ∩ safe G (front a p) c
    have rm : Room G (front a p) D c := ⟨(h.shift pc).path,Set.inter_subset_right,
      fun _ hx _ hz xz => ⟨cl _ hx.1 _ hz xz,hz⟩⟩
    obtain ⟨v,hv,w⟩ := charge hc pc hh un
      (show mark G c c D from ⟨_,y,rm,⟨yt,sy⟩,.inr ⟨rfl,i,ic,m⟩⟩)
    exact hv.2 0 (by omega) (.inr (touch v hv.1 w).symm)
  have zr := e.resolve_left (fun eq => out (eq.symm ▸ hr))
  have zc : G.Adj z (p c) := by
    by_contra no
    apply out
    apply room.closed _ hr _ _ zr.symm
    intro i hi hit
    rcases lt_or_eq_of_le hi with lt|eq
    · exact safeZ i lt hit
    subst i
    exact no (hit.resolve_left (fun eq => room.outside hr c le_rfl (.inr (eq ▸ zr.symm))))
  have az := LongHoleRoom.cross pc hh h.path h.first hu au room.outside conn hr zr.symm zc safeZ
  exact h.other pc bd k (fun eq => off _ hr (.inr (eq ▸ zr.symm))) az.symm zc

theorem notLast (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b)
    (cv : ∀ v, charged G c v → ∃ w∈H, near G v w)
    (ad : a ≠ d) (pd : p c ≠ d) (l : bad G p r c c) (rc : ¬near G r (p c)) : twin G c H d := by
  have sr : r∈safe G p c := by
    intro i hi hit
    rcases lt_or_eq_of_le hi with lt|eq
    · apply l
      apply Op606Rotation.covered_win
      refine ⟨⟨i,lt⟩,flip ?_⟩
      simpa only [LongHoleRoom.roster,pos,if_pos lt] using hit
    exact rc (eq ▸ hit)
  obtain ⟨T,hr,sub,cl,conn⟩ := HolePacking.region sr G
  have room : Room G p T c := ⟨h.path,sub,cl⟩
  by_cases touch : ∃ u∈T, G.Adj a u
  · obtain ⟨u,hu,au⟩ := touch
    have sh := confine pc hh h room conn hu au
    have short : Path G p (c-1) := ⟨h.path.walk,fun i hi => h.path.edge _ (by omega),
      fun i k ik hk => h.path.far _ _ ik (by omega)⟩
    have ga : gate G p (c-1) a := ⟨h.first.1,fun i lo hi => h.first.2 _ lo (by omega)⟩
    obtain ⟨z,i,e,sz,ic,k⟩ := fromFull pc un short ga (fun i hi => sr i (by omega)) l
    have zt : z∈T := e.elim (fun eq => eq.symm ▸ hr) (fun d => sh _ hr _ sz d.symm)
    obtain ⟨U,zu,us,closed,cs⟩ := HolePacking.region sz G
    have ut := LongHoleSquare.sealSubset sh us cs zu zt
    have t := h.shift pc
    exact peel hc pc hh un t cv pd ⟨t.path,us,closed⟩ cs zu ic k (fun v hv => sub (ut hv) c le_rfl)
  apply peel hc pc hh un h.reverse cv ad (reverseRoom room) conn hr (Nat.zero_le c)
  · simpa only [Nat.sub_self] using reverseBad l (le_refl c)
  intro v hv va
  exact touch ⟨v,hv,(va.resolve_left (fun e => sub hv 0 (by omega) (.inr (e.symm ▸ h.first.1)))).symm⟩

theorem noncentral (hc : G.Connected) (pc : 3 ≤ c) (hh : ¬HasHoleOfLengthAtLeast G (c+4))
    (un : ¬stopped G c) (h : Rim G c H p a b)
    (cv : ∀ v, charged G c v → ∃ w∈H, near G v w)
    (ad : a ≠ d) (pd : p c ≠ d) (bd : b ≠ d) (l : bad G p r c c) (ne : r≠b) : twin G c H d := by
  by_cases rc : near G r (p c)
  · by_cases ra : near G r a
    · have off (i) (hi : i < c) : ¬near G r (p i) := by
        intro hit
        apply l
        apply Op606Rotation.covered_win
        refine ⟨⟨i,hi⟩,flip ?_⟩
        simpa only [LongHoleRoom.roster,pos,if_pos hi] using hit
      have ar := ra.resolve_left (fun e => off 0 (by omega) (.inr (e.symm ▸ h.first.1)))
      have last : G.Adj (p c) (p (c-1)) := by
        simpa only [Nat.sub_add_cancel (by omega : 1 ≤ c)] using (h.path.edge (c-1) (by omega)).symm
      exact h.other pc bd l ne ar
        (rc.resolve_left (fun e => off (c-1) (by omega) (.inr (e.symm ▸ last))))
    have k := LongHoleSquare.turn l
    let q := LongHoleRoom.back (front a p) c
    have eq : LongHoleRoom.roster c c q = LongHoleRoom.roster c c (LongHoleRoom.back p (c-1)) := by
      funext i
      simp only [q,LongHoleRoom.roster,pos,if_pos i.isLt,LongHoleRoom.back]
      rw [show c-i.val=c-1-i.val+1 by omega]
      rfl
    unfold bad at k
    rw [← eq] at k
    apply notLast hc pc hh un (h.shift pc).reverse cv pd (by rw [LongHoleRoom.back,Nat.sub_self]; exact ad) k
    rwa [LongHoleRoom.back,Nat.sub_self]
  exact notLast hc pc hh un h cv ad pd l rc

end LongHoleCircuit

namespace LongHoleCircuit
open LongHoleRoom LongHoleTrace LongHolePair LongHoleFork LongHoleLocal LongHoleBeyond
variable {V : Type*} {G : SimpleGraph V} {c j : ℕ} {r : V}
set_option maxHeartbeats 1600000

def arc (f : SimpleGraph.cycleGraph (c+3) ↪g G) (i : ℕ) :=
  f ⟨min i c + 2,by omega⟩

theorem arcEval (f : SimpleGraph.cycleGraph (c+3) ↪g G) {i : ℕ} (hi : i ≤ c) :
    arc f i = f ⟨i+2,by omega⟩ := by
  apply congrArg f
  apply Fin.ext
  exact congrArg (fun t => t+2) (min_eq_left hi)

theorem frame (pc : 3 ≤ c) (f : SimpleGraph.cycleGraph (c+3) ↪g G) :
    Rim G c (Set.range f) (arc f) (f 1) (f 0) := by
  have one : (1 : Fin (c+3)).val=1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt (by omega)
  have link {i j : Fin (c+3)} (e : i.val+1=j.val) : G.Adj (f i) (f j) :=
    f.map_rel_iff.mpr ((Op606Canonical.cycle_nat _ _).mpr (.inl e))
  have far {i j : Fin (c+3)} (lo : i.val+2 ≤ j.val) (hi : j.val < i.val+c+2) :
      ¬near G (f i) (f j) := by
    rintro (e|d)
    · have eq := congrArg Fin.val (f.injective e)
      omega
    rw [f.map_rel_iff,Op606Canonical.cycle_nat] at d
    omega
  have step (i) (hi : i < c) : G.Adj (arc f i) (arc f (i+1)) := by
    apply link
    dsimp
    omega
  have line' : line G (arc f) := by
    intro i
    by_cases t : i < c
    · exact .inr (step i t)
    left
    simp only [arc,min_eq_right (by omega : c ≤ i),min_eq_right (by omega : c ≤ i+1)]
  refine ⟨⟨line',step,?_⟩,⟨?_,?_⟩,?_,?_,(link (i:=0) (j:=1) (by simp)).symm,?_⟩
  · intro i j gap hi
    apply far <;> dsimp <;> omega
  · apply link
    rw [one]
    rfl
  · intro i lo hi
    apply far <;> rw [one] <;> dsimp <;> omega
  · rw [arc,f.map_rel_iff,Op606Canonical.cycle_nat]
    right; right; left
    refine ⟨rfl,by simp,?_⟩
    simp [Fin.ext_iff]
  · intro i hi
    apply far <;> dsimp <;> omega
  intro z
  constructor
  · rintro ⟨i,rfl⟩
    by_cases l : i.val=0
    · exact .inr (.inl (congrArg f (Fin.ext l)))
    by_cases e : i.val=1
    · exact .inl (congrArg f (Fin.ext (e.trans one.symm)))
    refine .inr (.inr ⟨i.val-2,by omega,congrArg f (Fin.ext ?_)⟩)
    dsimp
    omega
  rintro (e|e|⟨i,hi,e⟩)
  · exact ⟨1,e.symm⟩
  · exact ⟨0,e.symm⟩
  exact ⟨_,e.symm⟩

theorem relocate (pc : 3 ≤ c) (f : SimpleGraph.cycleGraph (c+3) ↪g G)
    (l : bad G (arc f) r c j) (jc : j < c) (sr : r∈safe G (arc f) c) :
    ∃ p a b z, Rim G c (Set.range f) p a b ∧ a ≠ f 0 ∧ p c ≠ f 0 ∧ b ≠ f 0 ∧ bad G p z c c ∧ z≠b := by
  let t : Fin (c+3) := ⟨j+2,by omega⟩
  let g := Op606Rotation.turn f t
  have ran : Set.range g=Set.range f := by
    ext z
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨i+t,rfl⟩
    rintro ⟨i,rfl⟩
    exact ⟨i-t,by change f (i-t+t)=f i; rw [sub_add_cancel]⟩
  let D := LongHoleRoom.roster c c (arc g)
  let perm (i : Fin c) : Fin c :=
    ⟨if i.val < j then c-j+i.val else i.val-j,by split <;> omega⟩
  have inj : Function.Injective perm := by
    intro i k e
    have v := congrArg Fin.val e
    dsimp only [perm] at v
    apply Fin.ext
    split_ifs at v <;> omega
  let σ := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj)
  have mv (i : Fin c) : near G (LongHoleRoom.roster c j (arc f) i) (D (σ i)) := by
    have lip : pos j i.val ≤ c := by unfold pos; split <;> omega
    change near G (arc f (pos j i.val)) (arc g (pos c (perm i).val))
    have ep : pos c (perm i).val=(perm i).val := if_pos (perm i).isLt
    rw [ep,arcEval f lip,arcEval g (perm i).isLt.le]
    right
    change G.Adj (f ⟨pos j i.val+2,by omega⟩) (f (⟨(perm i).val+2,by omega⟩+t))
    rw [f.map_rel_iff,Op606Canonical.cycle_nat]
    have wrap (n : ℕ) (hn : c+3 ≤ n) (hn' : n < c+3+(c+3)) :
        n % (c+3) = n-(c+3) := by
      rw [Nat.mod_eq_sub_mod hn,Nat.mod_eq_of_lt (by omega)]
    have val : (⟨(perm i).val+2,by omega⟩+t : Fin (c+3)).val =
        ((perm i).val+2+(j+2))%(c+3) := rfl
    simp only [ne_eq,Fin.ext_iff,val]
    by_cases lt : i.val < j
    · have vi : (perm i).val=c-j+i.val := if_pos lt
      rw [vi,wrap _ (by omega) (by omega)]
      simp only [pos,if_pos lt]
      omega
    have vi : (perm i).val=i.val-j := if_neg lt
    rw [vi]
    simp only [pos,if_neg lt]
    by_cases last : i.val+1=c
    · rw [wrap _ (by omega) (by omega)]
      omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨z,e,k⟩ : ∃ z, near G r z ∧ ¬CopsCanWinFrom G c (fun i => D (σ i)) z := by
    by_contra! no
    exact l (.step _ _ _ (fun i => (mv i).imp_left Eq.symm)
      (fun z h => no z (h.imp_left Eq.symm)))
  have hg := frame pc g
  rw [ran] at hg
  have first : g 1 ≠ f 0 := by
    intro e
    have u : (1 : Fin (c+3))+t=0 := f.injective e
    have val := congrArg Fin.val u
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < c+3 by omega)] at val
    change (1+(j+2))%(c+3)=0 at val
    rw [Nat.mod_eq_of_lt (by omega)] at val
    omega
  have last : arc g c ≠ f 0 := by
    rw [arcEval g le_rfl]
    intro e
    have u : (⟨c+2,by omega⟩+t : Fin (c+3))=0 := f.injective e
    have val := congrArg Fin.val u
    change (c+2+(j+2))%(c+3)=0 at val
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at val
    omega
  have center : g 0 ≠ f 0 := by
    intro e
    have u : (0 : Fin (c+3))+t=0 := f.injective e
    rw [zero_add] at u
    have v := congrArg Fin.val u
    change j+2=0 at v
    omega
  refine ⟨_,_,_,z,hg,first,last,center,?_,?_⟩
  · exact fun win => k (Op606Triangle.reindex σ win)
  intro eq
  have id : g 0 = arc f j := by
    change f (0+t) = _
    rw [zero_add,arcEval f jc.le]
  exact sr j jc.le (by rwa [← id,← eq])
end LongHoleCircuit

theorem long_hole_unblocked_cycle_replacement {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hc : G.Connected) (c : ℕ) (pc : 3 ≤ c)
    (hh : ¬HasHoleOfLengthAtLeast G (c+4)) (hl : ¬HasCopWinStrategy G c)
    (un : ¬LongHoleFork.stopped G c)
    (f : SimpleGraph.cycleGraph (c+3) ↪g G) :
    (∃ v, LongHoleBeyond.charged G c v ∧
      ∀ i, v ≠ f i ∧ ¬G.Adj v (f i)) ∨
    (∀ i, LongHoleCircuit.twin G c (Set.range f) (f i)) := by
  by_cases cv : ∀ v, LongHoleBeyond.charged G c v →
      ∃ w∈Set.range f, LongHoleTrace.near G v w
  · right
    intro i
    let g := Op606Rotation.turn f i
    have ran : Set.range g=Set.range f := by
      ext z
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨t+i,rfl⟩
      rintro ⟨t,rfl⟩
      exact ⟨t-i,by change f (t-i+i)=f t; rw [sub_add_cancel]⟩
    have center : g 0 = f i := by change f (0+i)=f i; rw [zero_add]
    rw [← ran,← center]
    rw [← ran] at cv
    have h := LongHoleCircuit.frame pc g
    let p := LongHoleCircuit.arc g
    obtain ⟨r,l⟩ : ∃ r, LongHoleRoom.bad G p r c c := by
      by_contra! no
      exact hl ⟨LongHoleRoom.roster c c p,fun r => Classical.byContradiction (no r)⟩
    have fr : r∈LongHoleRoom.safe G p (c-1) := by
      intro i hi hit
      apply l
      apply Op606Rotation.covered_win
      refine ⟨⟨i,by omega⟩,LongHoleTrace.flip ?_⟩
      simpa only [LongHoleRoom.roster,LongHoleRoom.pos,if_pos (by omega : i < c)] using hit
    obtain ⟨y,j,_,sy,jc,k⟩ := LongHoleBeyond.gap pc (fun z => un z.1) h.path fr l
    rcases lt_or_eq_of_le jc with lt|eq
    · obtain ⟨q,a,b,z,rim,ad,pd,bd,t,ne⟩ := LongHoleCircuit.relocate pc g k lt sy
      exact LongHoleCircuit.noncentral hc pc hh un rim cv ad pd bd t ne
    subst j
    exact LongHoleCircuit.notLast hc pc hh un h cv h.link.ne h.last.ne.symm k (sy c le_rfl)
  left
  push Not at cv
  obtain ⟨v,t,off⟩ := cv
  exact ⟨v,t,fun i => not_or.mp (off (f i) ⟨i,rfl⟩)⟩
