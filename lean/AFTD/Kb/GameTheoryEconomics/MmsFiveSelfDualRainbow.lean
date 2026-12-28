import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTransitionsCount
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrFiveFive
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoAllTriples
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrThreeThreeTwo
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesRainbow
import AFTD.Kb.GameTheoryEconomics.MmsThreeTriplesExchange
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsPackSlots
import AFTD.Kb.GameTheoryEconomics.MmsFiveOrEightOnThree
import AFTD.Kb.GameTheoryEconomics.MmsThreeThreeTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsTightThreeTwoOneOne
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal
import AFTD.Kb.GameTheoryEconomics.MmsThreeTightQuota
import AFTD.Kb.GameTheoryEconomics.MmsFullGridAllPairs
import AFTD.Kb.GameTheoryEconomics.MmsProtectedTwoTwoOne
import AFTD.Kb.GameTheoryEconomics.MmsPairOrientationNecessary
import AFTD.Kb.GameTheoryEconomics.MmsFourTwoTwoStrictExchange
import AFTD.Kb.GameTheoryEconomics.MmsSpareStrictOrFiveFive

/-!
# mms_five_self_dual_rainbow

Topic: fair_division   Node: 8af95ace7856

Provenance: helper lemma. IN-3198, OP-4106, step toward subadditive_half_mms_five. See state/campaigns/subadditive_half_mms_five/transitions.md and experiments 86165 and 86180. Compare arXiv:2502.05141 and arXiv:2612.31277 section 4.

On a finite set, each of five rows has five pairwise disjoint classes with monotone self-dual rules. If every accepted subset of a class wins for its row, one can choose five mutually disjoint wins representing the five rows.
-/

set_option maxHeartbeats 2000000
open scoped Classical
open Finset

theorem mms_transitions_triangle (F G H : Fin 5 → Fin 5 → Fin 5 → Prop)
    (f : (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ F t.1 t.2.1 t.2.2).card ≤ 18)
    (g : (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ G t.1 t.2.1 t.2.2).card ≤ 18)
    (h : (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ H t.1 t.2.1 t.2.2).card ≤ 18) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ F k i j ∧ G i j k ∧ H j k i := by
  let triples := univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
    [t.1,t.2.1,t.2.2].Nodup
  have total : triples.card = 60 := by
    unfold triples
    decide +kernel
  let bad (R : Fin 5 → Fin 5 → Fin 5 → Prop) :=
    univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      [t.1,t.2.1,t.2.2].Nodup ∧ ¬ R t.1 t.2.1 t.2.2
  let leftRot := fun t : Fin 5 × Fin 5 × Fin 5 => (t.2.1,t.2.2,t.1)
  let rightRot := fun t : Fin 5 × Fin 5 × Fin 5 => (t.2.2,t.1,t.2.1)
  let blocked := (bad F).image leftRot ∪ (bad G ∪ (bad H).image rightRot)
  have cap : blocked.card ≤ 18 + (18 + 18) := by
    have hf : ((bad F).image leftRot).card ≤ 18 := card_image_le.trans f
    have hh : ((bad H).image rightRot).card ≤ 18 := card_image_le.trans h
    exact (card_union_le _ _).trans
      (Nat.add_le_add hf ((card_union_le _ _).trans (Nat.add_le_add g hh)))
  by_contra avoid
  have cover : triples ⊆ blocked := by
    rintro ⟨i,j,k⟩ ht
    have nd : [i,j,k].Nodup := (mem_filter.mp ht).2
    obtain ⟨ij,ik,jk⟩ : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      simpa [List.nodup_cons, and_assoc] using nd
    by_cases hf : F k i j
    · apply mem_union.mpr
      right
      by_cases hg : G i j k
      · have hh : ¬ H j k i := fun hh => avoid ⟨i,j,k,ij,ik,jk,hf,hg,hh⟩
        have nd' : [j,k,i].Nodup := by
          simp [List.nodup_cons, jk, ij.symm, ik.symm]
        exact mem_union.mpr (.inr (mem_image.mpr
          ⟨(j,k,i), mem_filter.mpr ⟨mem_univ _, nd', hh⟩, rfl⟩))
      · exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _, nd, hg⟩))
    · have nd' : [k,i,j].Nodup := by
        simp [List.nodup_cons, ik.symm, jk.symm, ij]
      exact mem_union.mpr (.inl (mem_image.mpr
        ⟨(k,i,j), mem_filter.mpr ⟨mem_univ _, nd', hf⟩, rfl⟩))
  have impossible := (card_le_card cover).trans cap
  rw [total] at impossible
  exact (by decide : ¬ 60 ≤ 18 + (18 + 18)) impossible

namespace MmsSpares
open MmsCube
open Finset MmsNext MmsGuard MmsDouble
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α] {W : I → Finset α → Prop}
    {C : I → I → Finset α} {R : I → I → Finset α → Prop}
    {a b c d e i j k : I} {T U V G S : Finset α}
variable {X Y : Finset α} [Fintype α]
open MmsNarrow


def Road (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (c d e : I) (T U V : Finset α) : Prop :=
  ∃ l m : I, l ≠ m ∧ ∃ L N : Finset α, L ⊆ C c l ∧ Disjoint L V ∧
    Disjoint T (N \ C c m) ∧ ∀ i j, R d i (U ∪ L ∪ (N ∩ C e j))

def Strip (D : I → Finset α) (i j : I) (S : Finset α) := S \ (D i ∪ D j)

theorem roadPack (h : Counter W C R) (i j : I) (hit : ∀ k, R d k S) :
    P W (Strip (C d) i j S) [d,d,d] := by
  apply (reps (n := 3)).mpr
  have size := (show ∀ i j : I, 3 ≤ ((univ.erase i).erase j).card by decide) i j
  apply pick (fun k => C d k ∩ S) size
    (fun _ _ z => Disjoint.mono inter_subset_left inter_subset_left (h.hd d z))
    (fun k _ => h.loc (hit k))
  intro k hk
  obtain ⟨kj,hk⟩ := mem_erase.mp hk
  exact subset_sdiff.mpr ⟨inter_subset_right, (disjoint_union_right.mpr
    ⟨h.hd d (mem_erase.mp hk).1,h.hd d kj⟩).mono_left inter_subset_left⟩

theorem roadOff (h : Counter W C R)
    {l m l' m' r s : I} {L N L' N' : Finset α}
    (lm : l ≠ m) (uv : Disjoint U V) (lc : L ⊆ C c l) (lv : Disjoint L V)
    (ld : L' ⊆ C d l') (un : Disjoint U (N' \ C d m')) :
    Disjoint (Strip (C d) l' m' (U ∪ L ∪ (N ∩ C e s)))
      (Strip (C e) r s (V ∪ L' ∪ (N' ∩ C c m))) := by
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨z1,zd⟩ := mem_sdiff.mp hz
  obtain ⟨z2,ze⟩ := mem_sdiff.mp hw
  have uz := (mem_union.mp z1).resolve_right fun x => ze (mem_union_right _ (mem_inter.mp x).2)
  rcases mem_union.mp z2 with v|v
  · have vz := (mem_union.mp v).resolve_right fun x => zd (mem_union_left _ (ld x))
    exact disjoint_left.mp (disjoint_union_left.mpr ⟨uv,lv⟩) uz vz
  obtain ⟨zn,zc⟩ := mem_inter.mp v
  have zu := (mem_union.mp uz).resolve_right fun x => disjoint_left.mp (h.hd c lm) (lc x) zc
  exact disjoint_left.mp un zu (mem_sdiff.mpr ⟨zn,fun y => zd (mem_union_right _ y)⟩)

theorem roadImpossible (h : Counter W C R) (n : Roles a b c d e)
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (f : Road C R c d e V T U) (g : Road C R d e c T U V) (r : Road C R e c d U V T) :
    False := by
  obtain ⟨l,m,lm,L,N,lc,lu,vn,hit⟩ := f
  obtain ⟨i,j,ij,X,Y,xd,xv,ty,hit'⟩ := g
  obtain ⟨p,q,pq,S,H,se,st,uh,hit''⟩ := r
  have dp := roadPack h i j (fun k => hit k q)
  have ep := roadPack h p q (fun k => hit' k m)
  have cp := roadPack h l m (fun k => hit'' k j)
  have o1 := roadOff (N := N) (r := p) (s := q) (e := e) h lm tu lc lu xd ty
  have o2 := roadOff (N := Y) (r := l) (s := m) (e := c) h ij uv xd xv se uh
  have o3 := roadOff (N := H) (r := i) (s := j) (e := d) h pq tv.symm se st lc vn
  obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
  have nr : Roles d e c a b := ⟨de,cd.symm,ad.symm,bd.symm,ce.symm,ae.symm,be.symm,ac.symm,bc.symm,ab⟩
  exact MmsCube.impossible h (exchange h nr
    ((dp.join ep o1).join cp (disjoint_union_left.mpr ⟨o3.symm,o2⟩)))


theorem roadSeed (h : Counter W C R) (n : Roles a b c d e)
    {J K L N O : Finset α} {l m r : I}
    (t : W a T) (u : W a U) (v : W a V) (s : W b S) (x : W b X)
    (tu : Disjoint T U) (tv : Disjoint T V) (uv : Disjoint U V)
    (sx : Disjoint S X) (ab : Disjoint (T ∪ U ∪ V) (S ∪ X))
    (sub : T ∪ U ∪ V ∪ (S ∪ X) ⊆ G) (kg : Disjoint K G)
    (lc : L ⊆ C c l) (nc : N ⊆ C c m) (oc : O ⊆ C c r)
    (lm : l ≠ m) (lr : l ≠ r) (mr : m ≠ r)
    (wl : W c L) (wn : W c N) (wo : W c O)
    (gl : Disjoint G L) (gn : Disjoint G N) (go : Disjoint G O)
    (lj : Disjoint L J) :
    Road C R c d e K (T ∪ S) J := by
  obtain ⟨ay,by'⟩ := disjoint_union_left.mp ab
  obtain ⟨ty,uy⟩ := disjoint_union_left.mp ay
  obtain ⟨ts,tx⟩ := disjoint_union_right.mp ty
  obtain ⟨us,ux⟩ := disjoint_union_right.mp uy
  obtain ⟨vs,vx⟩ := disjoint_union_right.mp by'
  have tg := subset_union_left.trans (subset_union_left.trans (subset_union_left.trans sub))
  have ug := subset_union_right.trans (subset_union_left.trans (subset_union_left.trans sub))
  have vg := subset_union_right.trans (subset_union_left.trans sub)
  have sg := subset_union_left.trans (subset_union_right.trans sub)
  have xg := subset_union_right.trans (subset_union_right.trans sub)
  have p := (one t).join (one wl) (gl.mono_left tg)
  have q := (one u).join (one wn) (gn.mono_left ug)
  have b3 := (one v).join (one wo) (go.mono_left vg)
  have pq := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨tu,gn.mono_left tg⟩,
    disjoint_union_right.mpr ⟨gl.symm.mono_right ug,(h.hd c lm).mono lc nc⟩⟩
  have pr := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨tv,go.mono_left tg⟩,
    disjoint_union_right.mpr ⟨gl.symm.mono_right vg,(h.hd c lr).mono lc oc⟩⟩
  have qr := disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨uv,go.mono_left ug⟩,
    disjoint_union_right.mpr ⟨gn.symm.mono_right vg,(h.hd c mr).mono nc oc⟩⟩
  have ps := disjoint_union_left.mpr ⟨ts,gl.symm.mono_right sg⟩
  have px := disjoint_union_left.mpr ⟨tx,gl.symm.mono_right xg⟩
  have qs := disjoint_union_left.mpr ⟨us,gn.symm.mono_right sg⟩
  have qx := disjoint_union_left.mpr ⟨ux,gn.symm.mono_right xg⟩
  have rs := disjoint_union_left.mpr ⟨vs,go.symm.mono_right sg⟩
  have rx := disjoint_union_left.mpr ⟨vx,go.symm.mono_right xg⟩
  have n' : Roles a c b d e := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact ⟨ac,ab,ad,ae,bc.symm,cd,ce,bd,be,de⟩
  have finish (H F : Finset α) (i : I) (il : l ≠ i) (hg : H ⊆ G) (fc : F ⊆ C c i)
      (arr : Edge C R d e (T ∪ L ∪ S) (H ∪ F ∪ X)) : Road C R c d e K (T ∪ S) J := by
    refine ⟨l,i,il,L,H ∪ F ∪ X,lc,lj,kg.mono_right ?_,?_⟩
    · intro z hz
      obtain ⟨hz,ni⟩ := mem_sdiff.mp hz
      rcases mem_union.mp hz with y|y
      · exact hg ((mem_union.mp y).resolve_right fun f => ni (fc f))
      exact xg y
    intro i j
    rw [union_right_comm T S L]
    exact arr.1 i j
  rcases orient332 h n' (p.join (one s) ps) (q.join (one x) qx) b3
      (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨pq,px⟩,
        disjoint_union_right.mpr ⟨qs.symm,sx⟩⟩)
      (disjoint_union_right.mpr ⟨pr.symm,rs⟩)
      (disjoint_union_right.mpr ⟨qr.symm,rx⟩) with arr|arr
  · exact finish U N m lm ug nc arr
  exact finish V O r lr vg oc (stepCycle h n' q p b3 (one x) (one s)
    pq.symm qr pr qx qs px ps rx rs sx.symm arr)


def Enough (R : I → I → Finset α → Prop) (c : I) (G : Finset α) : Prop :=
  3 ≤ (univ.filter fun i => ¬ R c i G).card

theorem dichotomyRoad (h : Counter W C R) (off : Disjoint X Y) (c : I) :
    Enough R c X ∨ Enough R c Y := by
  let A := univ.filter fun i => ¬ R c i X
  let B := univ.filter fun i => ¬ R c i Y
  have sub : univ ⊆ A ∪ B := by
    intro i hi
    by_cases v : R c i X
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,fun w =>
        MmsOrientation.intersect (h.rule c i) v w
          (fun _ _ g f => disjoint_left.mp off g f)⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hi,v⟩)
  have z : 5 ≤ A.card + B.card := (card_le_card sub).trans (card_union_le A B)
  change 3 ≤ A.card ∨ 3 ≤ B.card
  omega

omit [DecidableEq α] [Fintype α] in
theorem getTwoRoad (rich : Enough R c G) (l : I) :
    ∃ m r, l ≠ m ∧ l ≠ r ∧ m ≠ r ∧ ¬ R c m G ∧ ¬ R c r G := by
  let A := univ.filter fun i => ¬ R c i G
  change 3 ≤ A.card at rich
  obtain ⟨m,ma,ml⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l} : Finset I).card < A.card by simp; omega)
  obtain ⟨r,ra,rl⟩ := exists_mem_notMem_of_card_lt_card
    (show ({l,m} : Finset I).card < A.card from lt_of_le_of_lt card_le_two rich)
  simp only [mem_insert,mem_singleton,not_or] at ml rl
  exact ⟨m,r,Ne.symm ml,Ne.symm rl.1,Ne.symm rl.2,(mem_filter.mp ma).2,(mem_filter.mp ra).2⟩

def EightRoad (F : I → I → I → Prop) (p x i y j : I) :=
  F p i y ∧ F p i j ∧ F p y i ∧ F p y j ∧
  F x i y ∧ F x i j ∧ F x y i ∧ F x y j

def Route (C : I → I → Finset α) (R : I → I → Finset α → Prop)
    (c d e : I) (Q : I → Finset α) (p i j : I) := Road C R c d e (Q p) (Q i) (Q j)

theorem sideRoad (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (A B Q : I → Finset α) (eq : ∀ z, Q z = A z ∪ B z)
    (wa : ∀ i, W a (A i)) (wb : ∀ i, W b (B i)) (ab : ∀ i j, Disjoint (A i) (B j))
    (off : Pairwise fun i j => Disjoint (Q i) (Q j))
    {p x i y j : I} (nd : [p,x,i,y,j].Nodup)
    (rich : Enough R c (Q i ∪ Q y ∪ A j)) :
    EightRoad (Route C R c d e Q) p x i y j := by
  have sa (z) : A z ⊆ Q z := by rw [eq]; exact subset_union_left
  have sb (z) : B z ⊆ Q z := by rw [eq]; exact subset_union_right
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
    List.nodup_nil,and_true] at nd
  obtain ⟨⟨px,pi,py,pj⟩,⟨xi,xy,xj⟩,⟨iy,ij⟩,yj,_⟩ := nd
  let G := Q i ∪ Q y ∪ A j
  let H := Q p ∪ Q x
  have gh : Disjoint G H := by
    simp only [G,H,disjoint_union_left]
    simp only [disjoint_union_right]
    exact ⟨⟨⟨(off pi).symm,(off xi).symm⟩,⟨(off py).symm,(off xy).symm⟩⟩,
      (off pj).symm.mono_left (sa j),(off xj).symm.mono_left (sa j)⟩
  have oA (u v : I) (uv : u ≠ v) := (off uv).mono (sa u) (sa v)
  have oB (u v : I) (uv : u ≠ v) := (off uv).mono (sb u) (sb v)
  have both : P W H [a,a,b,b] := by
    have g (u) : P W (Q u) [a,b] := by rw [eq]; exact (one (wa u)).join (one (wb u)) (ab u u)
    have perm : ([0,1,0,1] : List I).Perm [0,0,1,1] := by decide
    exact ((g p).join (g x) (off px)).shuffle (perm.map ![a,b,c,d,e])
  have ex : ∃ l, R c l H := by
    rcases oneOrTwo h low n both with ⟨l,_,_,w,_⟩|⟨l,w⟩
    · exact ⟨l,w⟩
    exact ⟨l,(w l).mpr rfl⟩
  obtain ⟨l,hit⟩ := ex
  obtain ⟨m,r,lm,lr,mr,wm,wr⟩ := getTwoRoad rich l
  have si : Q i ⊆ G := subset_union_left.trans subset_union_left
  have sy : Q y ⊆ G := subset_union_right.trans subset_union_left
  have sj : Disjoint H (Q j) := disjoint_union_left.mpr ⟨off pj,off xj⟩
  have bothWays (u v : I) (uv : u ≠ v) (uj : u ≠ j) (vj : v ≠ j)
      (su : Q u ⊆ G) (sv : Q v ⊆ G) (z z' : I) (hz : Q z ⊆ H) (hz' : Disjoint H (Q z')) :
      Route C R c d e Q z u z' := by
    unfold Route
    rw [eq u]
    have ax : Disjoint (A u ∪ A v ∪ A j) (B u ∪ B v) := by
      simp only [disjoint_union_left]; simp only [disjoint_union_right]
      exact ⟨⟨⟨ab _ _,ab _ _⟩,⟨ab _ _,ab _ _⟩⟩,ab _ _,ab _ _⟩
    have sub : A u ∪ A v ∪ A j ∪ (B u ∪ B v) ⊆ G :=
      union_subset (union_subset (union_subset ((sa u).trans su) ((sa v).trans sv)) subset_union_right)
        (union_subset ((sb u).trans su) ((sb v).trans sv))
    exact roadSeed h n (wa u) (wa v) (wa j) (wb u) (wb v)
      (oA u v uv) (oA u j uj) (oA v j vj) (oB u v uv) ax sub (gh.symm.mono_left hz)
      inter_subset_left sdiff_subset sdiff_subset lm lr mr (h.loc hit)
      (outsideWin h wm) (outsideWin h wr) (gh.mono_right inter_subset_right)
      disjoint_sdiff disjoint_sdiff (hz'.mono_left inter_subset_right)
  have make (z : I) (hz : Q z ⊆ H) := And.intro
    (bothWays i y iy ij yj si sy z y hz (gh.symm.mono_right sy)) (And.intro
    (bothWays i y iy ij yj si sy z j hz sj) (And.intro
    (bothWays y i (Ne.symm iy) yj ij sy si z i hz (gh.symm.mono_right si))
    (bothWays y i (Ne.symm iy) yj ij sy si z j hz sj)))
  obtain ⟨f,g,k,u⟩ := make p subset_union_left
  exact ⟨f,g,k,u,make x subset_union_right⟩


theorem countRoad (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (A B Q : I → Finset α) (eq : ∀ z, Q z = A z ∪ B z)
    (wa : ∀ i, W a (A i)) (wb : ∀ i, W b (B i)) (ab : ∀ i j, Disjoint (A i) (B j))
    (off : Pairwise fun i j => Disjoint (Q i) (Q j)) :
    (univ.filter fun t : I × I × I => [t.1,t.2.1,t.2.2].Nodup ∧
      ¬ Route C R c d e Q t.1 t.2.1 t.2.2).card ≤ 18 := by
  apply mms_transitions_count
  intro p x i y j nd
  have dn : [i,y,p,x,j].Nodup := by simp [List.nodup_cons, not_or] at nd ⊢; grind
  have sep : Disjoint (Q i ∪ Q y ∪ A j) (Q p ∪ Q x ∪ B j) := by
    have sa : A j ⊆ Q j := by rw [eq]; exact subset_union_left
    have sb : B j ⊆ Q j := by rw [eq]; exact subset_union_right
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,
      List.nodup_nil,and_true] at nd
    obtain ⟨⟨_,pi,py,pj⟩,⟨xi,xy,xj⟩,⟨_,ij⟩,yj,_⟩ := nd
    simp only [disjoint_union_left]; simp only [disjoint_union_right]
    exact ⟨⟨⟨⟨(off pi).symm,(off xi).symm⟩,(off ij).mono_right sb⟩,
      ⟨(off py).symm,(off xy).symm⟩,(off yj).mono_right sb⟩,
      ⟨(off pj).symm.mono_left sa,(off xj).symm.mono_left sa⟩,ab j j⟩
  rcases dichotomyRoad h sep c with r|r
  · exact Or.inl (sideRoad h low n A B Q eq wa wb ab off nd r)
  have n' : Roles b a c d e := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := n
    exact ⟨ab.symm,bc,bd,be,ac,ad,ae,cd,ce,de⟩
  exact Or.inr (sideRoad h low n' B A Q (fun z => (eq z).trans (union_comm _ _)) wb wa
    (fun i j => (ab j i).symm) off dn r)

theorem finishRoad (h : Counter W C R) (low : Low W) (n : Roles a b c d e)
    (p : Ten W a b) : False := by
  have pp : P W univ (List.replicate 5 a ++ List.replicate 5 b) := p
  obtain ⟨X,Y,_,xy,x,y⟩ := pp.pieces
  obtain ⟨A,wa,sa,oa⟩ := reps.mp x
  obtain ⟨B,wb,sb,ob⟩ := reps.mp y
  have ab (i j) := xy.mono (sa i) (sb j)
  let Q := fun z => A z ∪ B z
  have off : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j ij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨oa ij,ab i j⟩,
      disjoint_union_right.mpr ⟨(ab j i).symm,ob ij⟩⟩
  have rot {i j k : I} (g : Roles a b i j k) : Roles a b j k i := by
    obtain ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ := g
    exact ⟨ab,ad,ae,ac,bd,be,bc,de,cd.symm,ce.symm⟩
  obtain ⟨i,j,k,ij,ik,jk,f,g,r⟩ := mms_transitions_triangle (Route C R c d e Q)
    (Route C R d e c Q) (Route C R e c d Q)
    (countRoad h low n A B Q (fun _ => rfl) wa wb ab off)
    (countRoad h low (rot n) A B Q (fun _ => rfl) wa wb ab off)
    (countRoad h low (rot (rot n)) A B Q (fun _ => rfl) wa wb ab off)
  exact roadImpossible h n (off ij) (off ik) (off jk) f g r
end
end MmsSpares

open MmsSpares MmsNext MmsGuard MmsCube Finset

theorem mms_five_self_dual_rainbow {α : Type} [DecidableEq α] [Fintype α]
    {W : Fin 5 → Finset α → Prop} {C : Fin 5 → Fin 5 → Finset α}
    {R : Fin 5 → Fin 5 → Finset α → Prop}
    (hd : ∀ i, Pairwise fun j k => Disjoint (C i j) (C i k))
    (hr : ∀ i j, mms_self_dual (C i j) (R i j))
    (ok : ∀ i j X, X ⊆ C i j → R i j X → W i X) :
    mms_pack_slots W ∅ Finset.univ (([0,1,2,3,4] : List (Fin 5)).map fun t => (t,false)) := by
  apply shrinkAccepted hr ok
  by_contra no
  have h : Counter (Accepts R) C R := ⟨hd,hr,fun _ j _ _ w => ⟨j,w⟩,no⟩
  obtain ⟨a,b,ab,p⟩ := reachTen55 h
  obtain ⟨c,ac,bc⟩ := (show ∀ a b : I, ∃ c, a ≠ c ∧ b ≠ c by decide) a b
  obtain ⟨d,ad,bd,cd⟩ := (show ∀ a b c : I, ∃ d, a ≠ d ∧ b ≠ d ∧ c ≠ d by decide) a b c
  obtain ⟨e,_,ae,be,ce,de⟩ := missing ab ac ad bc bd cd
  have n : Roles a b c d e := ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  exact finishRoad h (lowAccepted55 h) n p
