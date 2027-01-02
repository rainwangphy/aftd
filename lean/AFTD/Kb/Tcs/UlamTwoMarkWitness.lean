import AFTD.Prelude
import AFTD.Kb.Tcs.UlamTriadLines
import AFTD.Kb.Tcs.UlamCyclicAnticode
import AFTD.Kb.Tcs.UlamTwiceOrderAnticode
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamSparseGapAlignment
import AFTD.Kb.Tcs.UlamPacketPair
import AFTD.Kb.Tcs.UlamRankTail
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamRelabelingAnticode
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders

/-!
# ulam_two_mark_witness

Topic: combinatorics   Node: d2a2f2ff4a21

Provenance: original. Related work: OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/three-marks.md. The auxiliary statement is not asserted by those papers.

Let n≥4, S a set of three labels and F a family of permutations on Fin n. Suppose every two members of F, including equal ones, agree on the relative order of a triple of distinct labels x,y,z with x and y in S. The triple may depend on the pair. Then F.card ≤ n.descFactorial (n−3). If equality holds, there is an x outside S such that at most four different orders on insert x S occur in F and there are y in insert x S and a permutation p for which F is exactly the cylinder fixing the order of p on (insert x S).erase y.
-/

open UBound UPacket UGapSpin Finset UTrio
namespace UTrio
set_option maxHeartbeats 720000
variable {n : ℕ} {S : Pool n} {F : Fam n} {a d : Word n}

abbrev Out (S : Pool n) := ↥(univ \ S)
lemma off (x : Out S) : x.val ∉ S := (mem_sdiff.mp x.property).2
def ofGap (k : ℕ) : Z := ⟨k % 4, Nat.mod_lt k (by decide)⟩
lemma small {k : ℕ} (sz : S.card = 3) (h : k ≤ S.card) : (ofGap k).val = k :=
  Nat.mod_eq_of_lt (by omega : k < 4)

noncomputable def code (S : Pool n) (b : Bool) (c : Word n → I) (a : Word n) (x : Out S) : Z :=
  tag b (c a) (ofGap (rk a S x.val))

def sendTag (b : Bool) (i : I) (k : ℕ) := (tag b i (ofGap k)).val

lemma send_inj (sz : S.card = 3) (b : Bool) (i : I) :
    ∀ u ≤ S.card, ∀ v ≤ S.card, sendTag b i u = sendTag b i v → u = v := by
  intro u hu v hv e
  have eq := congrArg (place b i) (show tag b i (ofGap u) = tag b i (ofGap v) from Fin.ext e)
  rw [inverse,inverse] at eq
  simpa only [small sz hu,small sz hv] using congrArg Fin.val eq

lemma read_code (sz : S.card = 3) (b : Bool) (c : Word n → I) (a : Word n) (x : Out S) :
    (place b (c a) (code S b c a x)).val = rk a S x.val := by
  unfold code
  rw [inverse,small sz (rk_bound _ _ _)]

lemma cut (a : Word n) {x y : Fin n} (hx : x ∈ S) :
    rk a S x < rk a S y ↔ pos a x < pos a y := by
  refine ⟨fun lt => ?_,rk_strict hx⟩
  by_contra! opp
  exact lt.not_ge (rk_mono opp)

lemma same_class (e : I ≃ ↥S) {b : Bool} {c : Word n → I}
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val)
    (ha : a ∈ F) (hd : d ∈ F) (eq : c a = c d) : Same a d S := by
  intro x hx y hy
  obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := e.surjective ⟨y,hy⟩
  have ix : (e i).val = x := congrArg Subtype.val hi
  have jy : (e j).val = y := congrArg Subtype.val hj
  rw [← cut a hx,← cut d hx,← ix,← jy,order a ha,order a ha,order d hd,order d hd,eq]

def Meet (F : Fam n) (S : Pool n) (e : I ≃ ↥S) (c : Word n → I) : Prop :=
  ∀ a ∈ F, ∀ d ∈ F, c a ≠ c d → ∃ x ∉ S, ∃ k l : I, k ≠ l ∧
      Same a d {(e k).val,(e l).val,x}

lemma test (sz : S.card = 3) (e : I ≃ ↥S) {b : Bool} {c : Word n → I}
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val)
    (meet : Meet F S e c) (ha : a ∈ F) (hd : d ∈ F) (ne : c a ≠ c d) :
    ∃ x : Out S, pass b (c a) (c d) (code S b c a x) (code S b c d x) = true := by
  obtain ⟨y,ys,k,l,kl,h⟩ := meet a ha d hd ne
  let x : Out S := ⟨y,mem_sdiff.mpr ⟨mem_univ _,ys⟩⟩
  refine ⟨x,?_⟩
  unfold pass
  apply decide_eq_true
  have first := h (e k).val (by simp) (e l).val (by simp)
  have second := h (e k).val (by simp) y (by simp)
  have third := h (e l).val (by simp) y (by simp)
  rw [← cut a (e k).property,← cut d (e k).property,order a ha,order a ha,
    order d hd,order d hd] at first
  rw [← cut a (e k).property,← cut d (e k).property,order a ha,order d hd] at second
  rw [← cut a (e l).property,← cut d (e l).property,order a ha,order d hd] at third
  refine ⟨k,l,kl,first,?_⟩
  rw [read_code sz,read_code sz]
  exact ⟨second,third⟩

lemma unique_code (sz : S.card = 3) (e : I ≃ ↥S) {b : Bool} {c : Word n → I}
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val)
    (meet : Meet F S e c) (ha : a ∈ F) (hd : d ∈ F)
    (eq : code S b c a = code S b c d) : c a = c d := by
  by_contra ne
  obtain ⟨x,h⟩ := test sz e order meet ha hd ne
  rw [eq,diagonal _ _ _ _ ne] at h
  contradiction
lemma pack (sz : S.card = 3) (e : I ≃ ↥S) {b : Bool} {c : Word n → I}
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val)
    (meet : Meet F S e c) :
    F.card ≤ n.descFactorial (n-3) ∧
    (F.card = n.descFactorial (n-3) → ∀ u : Out S → Z,
      ∃ w ∈ F, code S b c w = u) := by
  classical
  have build (w : Word n) : ∃ v ∈ reps S, Sends S (sendTag b (c w)) w v := by
    obtain ⟨v,co,hv,rev⟩ := UPacket.arrange w 1 S (sendTag b (c w)) (by
      intro i _
      unfold sendTag
      have := (tag b (c w) (ofGap i)).isLt
      omega)
    exact ⟨v,rep_iff.mpr co.symm,hv,rev⟩
  choose g hg sg using build
  have tag_eq (w : Word n) (x : Out S) :
      (code S b c w x).val = rk (g w) S x.val := ((sg w).1 _ (off x)).symm
  have inj : Set.InjOn g ↑F := by
    intro a ha d hd eq
    have same : code S b c a = code S b c d := by
      funext x
      apply Fin.ext
      rw [tag_eq,tag_eq,eq]
    have h := unique_code sz e order meet ha hd same
    have v := sg d
    rw [← eq,← h] at v
    exact UPacket.recover (same_class e order ha hd h) (sg a) v (send_inj sz _ _)
  have sub : F.image g ⊆ reps S := image_subset_iff.mpr fun w _ => hg w
  have co := card_image_of_injOn inj
  have size := size_reps S
  rw [sz] at size
  refine ⟨by rw [← co,← size]; exact card_le_card sub,fun tight u => ?_⟩
  have all : F.image g = reps S := eq_of_subset_of_card_le sub (by rw [co,tight,size])
  let r (x : Fin n) : UGapTurn.Gap S :=
    if h : x ∈ univ \ S then ⟨(u ⟨x,h⟩).val,by rw [sz]; exact (u ⟨x,h⟩).isLt⟩ else 0
  obtain ⟨v,hv,hr,_⟩ := UGapTurn.realize S 1 r
  rw [← all] at hv
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  refine ⟨w,hw,?_⟩
  funext x
  apply Fin.ext
  rw [tag_eq]
  have h := congrArg Fin.val (hr _ (off x))
  change rk (g w) S x.val = (r x.val).val at h
  simpa only [r,dif_pos x.property] using h

lemma insert_eq (co : Same a d S) {x : Fin n} (eq : rk a S x = rk d S x) :
    Same a d (insert x S) := by
  have sides (y : Fin n) (ys : y ∈ S) : pos a y < pos a x ↔ pos d y < pos d x := by
    have same : rk a S y = rk d S y := by
      unfold rk
      apply congrArg Finset.card
      exact filter_congr fun z hz => co z hz y ys
    rw [← cut a ys,← cut d ys,same,eq]
  intro y hy z hz
  rcases mem_insert.mp hy with ey|ys <;> rcases mem_insert.mp hz with ez|zs <;> try subst y
  all_goals try subst z
  · simp
  · have h := sides _ zs
    by_cases e : x = z
    · simp [e]
    have u : pos a x ≠ pos a z := fun g => e (pos_inj _ g)
    have v : pos d x ≠ pos d z := fun g => e (pos_inj _ g)
    omega
  · exact sides y ys
  exact co _ ys _ zs

lemma project (sz : S.card = 3) (e : I ≃ ↥S) {b : Bool} {c : Word n → I}
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val)
    (meet : Meet F S e c) [Nonempty (Out S)]
    (full : ∀ u : Out S → Z, ∃ w ∈ F, code S b c w = u) :
    ∃ x ∉ S, (F.image fun w => UPoint.read w (insert x S)).card ≤ 4 := by
  classical
  choose g hg eq using full
  let f := fun u => c (g u)
  have good : Consistent b f := by
    intro u v ne
    obtain ⟨x,h⟩ := test sz e order meet (hg u) (hg v) ne
    rw [eq,eq] at h
    exact ⟨x,h⟩
  obtain ⟨x,only⟩ := ulam_triad_lines b f good
  have recovers (w : Word n) (hw : w ∈ F) : c w = f (code S b c w) :=
    unique_code sz e order meet hw (hg _) (eq _).symm
  let Q := insert x.val S
  let p := fun z : Z => UPoint.read (g (fun _ => z)) Q
  have sub : F.image (fun w => UPoint.read w Q) ⊆ univ.image p := by
    refine image_subset_iff.mpr fun w hw => ?_
    let v := fun _ : Out S => code S b c w x
    have co : c (g v) = c w := (only v (code S b c w) rfl).trans (recovers w hw).symm
    refine mem_image.mpr ⟨code S b c w x,mem_univ _,?_⟩
    apply UPoint.read_same
    change Same (g v) w (insert x.val S)
    apply insert_eq (same_class e order (hg v) hw co)
    rw [← read_code sz b c (g v) x,← read_code sz b c w x,eq,co]
  refine ⟨x.val,off x,(card_le_card sub).trans (card_image_le.trans ?_)⟩
  simp [Z]

end UTrio

set_option maxHeartbeats 680000
lemma UTrio.normalized {n : ℕ} (hn : 4 ≤ n) (S : Pool n) (sz : S.card = 3)
    (e : I ≃ ↥S) (b : Bool) (c : Word n → I) (F : Fam n) (ha : Anti F (n-3))
    (order : ∀ w ∈ F, ∀ i : I, rk w S (e i).val = (UTrio.rank b (c w) i).val)
    (meet : UTrio.Meet F S e c) :
    F.card ≤ n.descFactorial (n-3) ∧ (F.card = n.descFactorial (n-3) →
      ∃ x ∉ S, (F.image fun w => UPoint.read w (insert x S)).card ≤ 4 ∧
        ∃ y ∈ insert x S, ∃ p : Word n, F = cylinder p (univ \ (insert x S).erase y)) := by
  have cuts := UTrio.pack sz e order meet
  refine ⟨cuts.1,fun tight => ?_⟩
  have pos : 0 < (univ \ S).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨z,hz⟩ := card_pos.mp pos
  let _ : Nonempty (Out S) := ⟨⟨z,hz⟩⟩
  obtain ⟨x,hx,few⟩ := UTrio.project sz e order meet (cuts.2 tight)
  have exactSize : (insert x S).card = 3+1 := by rw [card_insert_of_notMem hx,sz]
  have th := ulam_twice_order_anticode (t:=3) le_rfl (insert x S) exactSize F ha
    (few.trans (by decide))
  exact ⟨x,hx,few,th.2 tight⟩
open Finset UTrio UBound
namespace UTrio
set_option maxHeartbeats 700000

def perm (p : Fin 6) : I → I :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] p

lemma names : ∀ i j k : I, i ≠ j → i ≠ k → j ≠ k →
    ∃ p, ∀ z : I, perm p z = ![i,j,k] z := by decide +kernel

lemma perm_inj : ∀ (p : Fin 6) (i j : I), perm p i = perm p j → i = j := by decide +kernel

lemma rank_idx : ∀ (b : Bool) (i j : I), (∀ k, rank b i k = rank b j k) → i = j :=
  by decide +kernel

def ordered (p q : Fin 6) : Prop :=
  ∃ i j, perm p i < perm p j ∧ perm q i < perm q j
instance (p q : Fin 6) : Decidable (ordered p q) := by unfold ordered; infer_instance

def correct (D : Fin 6 → Bool) : Prop :=
  (∀ i j, D i = true → D j = true → ordered i j) →
    ∃ (p : Fin 6) (b : Bool), ∀ i, D i = true → ∃ k, ∀ z, perm i (perm p z) = rank b k z
instance (D : Fin 6 → Bool) : Decidable (correct D) := by unfold correct; infer_instance

lemma scan : ∀ a b c d e f : Bool, correct ![a,b,c,d,e,f] := by decide +kernel

lemma orient (D : Fin 6 → Bool) : correct D := by
  have e : D = ![D 0,D 1,D 2,D 3,D 4,D 5] := by funext i; fin_cases i <;> rfl
  rw [e]
  exact scan _ _ _ _ _ _

variable {n : ℕ} {S : Pool n} {F : Fam n}

lemma number (sz : S.card = 3) (e : I ≃ ↥S) (a : Word n) :
    ∃ p, ∀ z, rk a S (e z).val = (perm p z).val := by
  have le (i : I) : rk a S (e i).val < 3 := by
    rw [← sz]
    unfold rk
    exact card_lt_card ((ssubset_iff_of_subset (filter_subset _ _)).mpr
      ⟨(e i).val,(e i).property,by simp⟩)
  let u (i : I) : I := ⟨rk a S (e i).val,le i⟩
  have inj : Function.Injective u := by
    intro i j h
    have eq : rk a S (e i).val = rk a S (e j).val := congrArg Fin.val h
    apply e.injective
    apply Subtype.ext
    apply pos_inj a
    apply le_antisymm
    · exact le_of_not_gt fun l => ((cut a (e j).property).mpr l).ne eq.symm
    exact le_of_not_gt fun l => ((cut a (e i).property).mpr l).ne eq
  obtain ⟨p,hp⟩ := names (u 0) (u 1) (u 2) (inj.ne (by decide)) (inj.ne (by decide))
    (inj.ne (by decide))
  refine ⟨p,fun z => ?_⟩
  rw [hp]
  fin_cases z <;> rfl

def two (S : Pool n) (F : Fam n) :=
  ∀ a ∈ F, ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∃ z, z ≠ x ∧ z ≠ y ∧ Same a d {x,y,z}

lemma normalize (sz : S.card = 3) (h : two S F) :
    ∃ (e : I ≃ ↥S) (b : Bool) (c : Word n → I),
      (∀ w ∈ F, ∀ i : I, rk w S (e i).val = (rank b (c w) i).val) ∧ Meet F S e c := by
  classical
  let e : I ≃ ↥S := Fintype.equivOfCardEq (by simp [I,sz])
  choose idx hp using number sz e
  let D (i : Fin 6) := decide (∃ w ∈ F, idx w = i)
  have ord : ∀ i j, D i = true → D j = true → ordered i j := by
    intro i j hi hj
    obtain ⟨a,ha,rfl⟩ := of_decide_eq_true hi
    obtain ⟨d,hd,rfl⟩ := of_decide_eq_true hj
    obtain ⟨x,hx,y,hy,ne,z,_,_,co⟩ := h a ha d hd
    obtain ⟨k,hk⟩ := e.surjective ⟨x,hx⟩
    obtain ⟨l,hl⟩ := e.surjective ⟨y,hy⟩
    have ix : (e k).val = x := congrArg Subtype.val hk
    have iy : (e l).val = y := congrArg Subtype.val hl
    have go (k l : I) (u v : Fin n) (ku : (e k).val = u) (lv : (e l).val = v)
        (lt : pos a u < pos a v) (other : pos d u < pos d v) :
        ordered (idx a) (idx d) := by
      subst u v
      refine ⟨k,l,?_,?_⟩
      · have hh := (cut a (e k).property).mpr lt
        rw [hp,hp] at hh
        exact hh
      have hh := (cut d (e k).property).mpr other
      rw [hp,hp] at hh
      exact hh
    rcases lt_or_gt_of_ne (show pos a x ≠ pos a y from fun t => ne (pos_inj a t)) with l₁|l₁
    · exact go k l x y ix iy l₁ ((co x (by simp) y (by simp)).mp l₁)
    exact go l k y x iy ix l₁ ((co y (by simp) x (by simp)).mp l₁)
  obtain ⟨p,b,select⟩ := orient D ord
  have sel (w : Word n) (hw : w ∈ F) :
      ∃ k, ∀ z, perm (idx w) (perm p z) = rank b k z :=
    select _ (decide_eq_true ⟨w,hw,rfl⟩)
  choose! c hc using sel
  let π : I ≃ I := Equiv.ofBijective (perm p)
    (Finite.injective_iff_bijective.mp fun i j => perm_inj p i j)
  let g := π.trans e
  have fits (w) (hw : w ∈ F) (i) : rk w S (g i).val = (rank b (c w) i).val := by
    change rk w S (e (perm p i)).val = _
    rw [hp,hc w hw]
  refine ⟨g,b,c,fits,?_⟩
  intro a ha d hd ne
  obtain ⟨x,hx,y,hy,xy,z,zx,zy,co⟩ := h a ha d hd
  have zo : z ∉ S := by
    intro zs
    have eq : ({x,y,z} : Pool n) = S := eq_of_subset_of_card_le
      (by
        intro k hk
        simp only [mem_insert,mem_singleton] at hk
        rcases hk with rfl|rfl|rfl
        · exact hx
        · exact hy
        · exact zs) (by simp [sz,xy,zx.symm,zy.symm])
    rw [eq] at co
    apply ne
    apply rank_idx b
    intro k
    apply Fin.ext
    rw [← fits a ha,← fits d hd]
    unfold rk
    apply congrArg Finset.card
    exact filter_congr fun t ht => co t ht _ (g k).property
  obtain ⟨k,hk⟩ := g.surjective ⟨x,hx⟩
  obtain ⟨l,hl⟩ := g.surjective ⟨y,hy⟩
  refine ⟨z,zo,k,l,?_,?_⟩
  · intro eq
    subst l
    apply xy
    exact congrArg Subtype.val (hk.symm.trans hl)
  rw [hk,hl]
  exact co

end UTrio

theorem ulam_two_mark_witness {n : ℕ} (hn : 4 ≤ n) (S : Pool n) (sz : S.card = 3)
    (F : Fam n)
    (two : ∀ a ∈ F, ∀ d ∈ F, ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
      ∃ z, z ≠ x ∧ z ≠ y ∧ Same a d {x,y,z}) :
    F.card ≤ n.descFactorial (n-3) ∧ (F.card = n.descFactorial (n-3) →
      ∃ x ∉ S, (F.image fun w => UPoint.read w (insert x S)).card ≤ 4 ∧
        ∃ y ∈ insert x S, ∃ p : Word n, F = cylinder p (univ \ (insert x S).erase y)) := by
  have ha : Anti F (n-3) := by
    intro a af d df
    obtain ⟨x,_,y,_,xy,z,zx,zy,co⟩ := two _ af _ df
    have count : ({x,y,z} : Pool n).card = 3 := by simp [xy,zx.symm,zy.symm]
    unfold ulam_lcs
    refine le_trans (show n-(n-3) ≤ ({x,y,z} : Pool n).card by omega) ?_
    exact Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_univ _,co⟩)
  obtain ⟨e,b,c,order,meet⟩ := UTrio.normalize sz two
  exact UTrio.normalized hn S sz e b c F ha order meet
