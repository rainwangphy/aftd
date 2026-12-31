import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_insertion_card_bound

Topic: combinatorics   Node: f8e602a73ed2

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Helper for projection induction on ulam_anticode_conjecture. Experiment 96987 using ulam_insertion_cuts found this bound after the failure for spans in 96985. Uses the partition behind arXiv:2612.40620 Lemma 2.1.

Let two reference permutations a,b on n labels be at distance d after deleting label x. Let F,G be nonempty families whose members have the same order as a,b respectively off x. If every cross-pair from F,G has longest common subsequence of length at least n−d, then |F|+|G|≤d+2.
-/

namespace UBound
open Finset

lemma chain_card {n : ℕ} {α : Type} [DecidableEq α] (T : Finset α)
    (F : Finset (Pool n)) (r : Fin n → α)
    (inside : ∀ A ∈ F, ∀ x ∈ A, r x ∈ T)
    (chain : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) (hn : F.Nonempty) :
    F.card + T.card ≤ 1 + ∑ t ∈ T, (F.image (fun A => (A.filter fun x => r x = t).card)).card := by
  classical
  let f (t : α) (A : Pool n) := (A.filter fun x => r x = t).card
  change F.card + T.card ≤ 1 + ∑ t ∈ T, (F.image (f t)).card
  revert inside chain hn
  induction F using Finset.strongInductionOn with
  | _ F ih =>
    intro inside chain hn
    obtain ⟨A,af,mx⟩ := F.exists_max_image Finset.card hn
    let G := F.erase A
    have sub : G ⊆ F := erase_subset _ _
    by_cases ng : G.Nonempty
    · have gchain : ∀ C ∈ G, ∀ D ∈ G, C ⊆ D ∨ D ⊆ C :=
        fun C hc D hd => chain C (sub hc) D (sub hd)
      have ind := ih G (erase_ssubset af) (fun C hc => inside C (sub hc)) gchain ng
      obtain ⟨B,bg,mb⟩ := G.exists_max_image Finset.card ng
      have below (D : Pool n) (hd : D ∈ G) : D ⊆ B := by
        rcases gchain D hd B bg with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (mb D hd)).ge
      have ba : B ⊆ A := by
        rcases chain B (sub bg) A af with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (mx B (sub bg))).ge
      have lt : B ⊂ A := ⟨ba, fun h => (mem_erase.mp bg).1 (Subset.antisymm ba h)⟩
      obtain ⟨x,xa,xb⟩ := (ssubset_iff_of_subset ba).mp lt
      have gains (D : Pool n) (hd : D ∈ G) : f (r x) D < f (r x) A := by
        have l : (D.filter fun y => r y = r x) ⊆ (A.filter fun y => r y = r x) :=
          fun _ hy => mem_filter.mpr ⟨ba (below D hd (mem_filter.mp hy).1), (mem_filter.mp hy).2⟩
        exact card_lt_card ((ssubset_iff_of_subset l).mpr
          ⟨x, mem_filter.mpr ⟨xa, rfl⟩, fun hh => xb (below D hd (mem_filter.mp hh).1)⟩)
      have inc (t : α) : G.image (f t) ⊆ F.image (f t) := image_mono (f t) sub
      have strict : (G.image (f (r x))).card < (F.image (f (r x))).card := by
        apply card_lt_card
        refine (ssubset_iff_of_subset (inc (r x))).mpr ⟨f (r x) A, mem_image_of_mem _ af, ?_⟩
        intro hk
        obtain ⟨D,hd,eq⟩ := mem_image.mp hk
        exact (gains D hd).ne eq
      have step : (∑ t ∈ T, (G.image (f t)).card) < ∑ t ∈ T, (F.image (f t)).card :=
        sum_lt_sum (fun t _ => card_le_card (inc t)) ⟨r x, inside A af x xa, strict⟩
      have gc : G.card = F.card - 1 := card_erase_of_mem af
      omega
    · have empty : G = ∅ := not_nonempty_iff_eq_empty.mp ng
      have ins : insert A G = F := insert_erase af
      rw [empty] at ins
      rw [← ins]
      simp

end UBound

namespace UBound
open Finset
variable {n : ℕ}

def beforeX (x : Fin n) (f : Word n) : Pool n :=
  univ.filter fun y => pos f y < pos f x

lemma cut_chain (x : Fin n) (a : Word n) (F : Fam n)
    (agree : ∀ f ∈ F, Same f a (univ \ {x})) :
    (F.image (beforeX x)).card = F.card ∧
      ∀ A ∈ F.image (beforeX x), ∀ B ∈ F.image (beforeX x), A ⊆ B ∨ B ⊆ A := by
  constructor
  · apply card_image_of_injOn
    intro f hf g hg e
    apply fill f g {x} ((agree f hf).trans (agree g hg).symm)
    intro i hi
    have ix : i = x := mem_singleton.mp hi
    subst i
    have eq := congrArg Finset.card e
    unfold beforeX at eq
    rwa [count_preceding, count_preceding] at eq
  intro A hA B hB
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hA
  obtain ⟨g, hg, rfl⟩ := mem_image.mp hB
  have same := (agree f hf).trans (agree g hg).symm
  by_cases sub : beforeX x f ⊆ beforeX x g
  · exact Or.inl sub
  obtain ⟨y, yf, yg⟩ := not_subset.mp sub
  have yfx : pos f y < pos f x := (mem_filter.mp yf).2
  have yout : y ∈ univ \ ({x} : Pool n) := by
    refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
    exact fun h => yfx.ne (congrArg (pos f) (mem_singleton.mp h))
  refine Or.inr ?_
  intro z zg
  have zgx : pos g z < pos g x := (mem_filter.mp zg).2
  have zout : z ∈ univ \ ({x} : Pool n) := by
    refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
    exact fun h => zgx.ne (congrArg (pos g) (mem_singleton.mp h))
  have xgy : pos g x ≤ pos g y :=
    le_of_not_gt (fun h => yg (mem_filter.mpr ⟨mem_univ y, h⟩))
  have zfy : pos f z < pos f y := (same z zout y yout).mpr (zgx.trans_le xgy)
  exact mem_filter.mpr ⟨mem_univ z, zfy.trans yfx⟩

lemma cut_hits {x : Fin n} {a b f g : Word n} {d : ℕ}
    (ha : Same f a (univ \ {x})) (hb : Same g b (univ \ {x}))
    (eq : dist a b (univ \ {x}) = d) (near : dist f g univ ≤ d) :
    ∃ U ⊆ (univ \ {x} : Pool n), U.card + d + 1 = n ∧ Same a b U ∧
      ∀ i ∈ U, (i ∈ beforeX x f ↔ i ∈ beforeX x g) := by
  let S : Pool n := univ \ {x}
  obtain ⟨D, _, sd, align⟩ := deletion f g univ
  have upper : D.card ≤ d := sd.le.trans near
  let E := S ∩ D
  have sub : S \ E ⊆ univ \ D := by
    intro i hi
    obtain ⟨is, out⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨mem_univ i, fun h => out (mem_inter.mpr ⟨is, h⟩)⟩
  have ab : Same a b (S \ E) :=
    ((ha.symm.mono sdiff_subset).trans (align.mono sub)).trans (hb.mono sdiff_subset)
  have lower : d ≤ E.card := by
    rw [← eq]
    exact dist_le ab
  have ed : E ⊆ D := inter_subset_right
  have equal : E = D := eq_of_subset_of_card_le ed (upper.trans lower)
  have nx : x ∉ D := by
    rw [← equal]
    exact fun h => (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_singleton_self x)
  refine ⟨S \ E, sdiff_subset, ?_, ab, ?_⟩
  · have rest := card_sdiff_add_card_eq_card (show E ⊆ S from inter_subset_left)
    have full := card_sdiff_add_card_eq_card (subset_univ ({x} : Pool n))
    rw [card_singleton, card_univ, Fintype.card_fin] at full
    change S.card + 1 = n at full
    have le := card_le_card ed
    omega
  intro i hi
  simp only [beforeX, mem_filter, mem_univ, true_and]
  exact align i (sub hi) x (mem_sdiff.mpr ⟨mem_univ x, nx⟩)

end UBound

namespace UBound
open Finset
variable {n : ℕ}

lemma class_block {x : Fin n} {a b f g : Word n} {T : Pool n} (out : x ∉ T)
    (ha : Same f a (univ \ {x})) (hb : Same g b (univ \ {x}))
    (op : ∀ i ∈ T, ∀ j ∈ T, pos a i < pos a j → ¬ pos b i < pos b j)
    (hit : ∃ i ∈ T, i ∈ beforeX x f ↔ i ∈ beforeX x g) :
    (beforeX x f ∩ T).card + (beforeX x g ∩ T).card ≠ T.card := by
  let A := beforeX x f ∩ T
  let B := beforeX x g ∩ T
  have vt (i : Fin n) (hi : i ∈ T) : i ∈ univ \ {x} := by
    simp
    exact fun e => out (e ▸ hi)
  have sep (i : Fin n) (hi : i ∈ A ∩ B) (j : Fin n) (hj : j ∈ T) : j ∈ A ∪ B := by
    by_contra hn
    have me : (pos f i < pos f x ∧ i ∈ T) ∧ (pos g i < pos g x ∧ i ∈ T) := by
      simpa only [A,B,beforeX,mem_inter,mem_filter,mem_univ,true_and] using hi
    clear hi
    have hi := me
    simp [A,B,beforeX,hj] at hn
    have fa : pos f i < pos f j := lt_of_lt_of_le hi.1.1 hn.1
    have gb : pos g i < pos g j := lt_of_lt_of_le hi.2.1 hn.2
    exact op i hi.1.2 j hj ((ha i (vt i hi.1.2) j (vt j hj)).mp fa)
      ((hb i (vt i hi.1.2) j (vt j hj)).mp gb)
  have sub : A ∪ B ⊆ T := union_subset inter_subset_right inter_subset_right
  have eq := card_union_add_card_inter A B
  change A.card + B.card ≠ T.card
  obtain ⟨i,hi,both⟩ := hit
  by_cases h : i ∈ beforeX x f
  · have inc : i ∈ A ∩ B := mem_inter.mpr ⟨mem_inter.mpr ⟨h,hi⟩,mem_inter.mpr ⟨both.mp h,hi⟩⟩
    have posi := card_pos.mpr (show (A ∩ B).Nonempty from ⟨i,inc⟩)
    have sq : T ⊆ A ∪ B := fun j hj => sep i inc j hj
    have := card_le_card sq
    omega
  have ni : i ∉ A ∪ B := by
    have ng := mt both.mpr h
    simp [A,B,h,ng]
  have e : A ∩ B = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj => ni (sep j hj i hi)
  have c := card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨i,hi,ni⟩)
  rw [e,card_empty] at eq
  omega

lemma cut_packing (D E : Finset (Pool n)) (T : Pool n)
    (ok : ∀ A ∈ D, ∀ B ∈ E, (A ∩ T).card + (B ∩ T).card ≠ T.card) :
    (D.image (fun A => (A ∩ T).card)).card + (E.image (fun A => (A ∩ T).card)).card ≤
      T.card + 1 := by
  let L := D.image (fun A => (A ∩ T).card)
  let R := E.image (fun A => (A ∩ T).card)
  have bound (i : ℕ) (hi : i ∈ R) : i ≤ T.card := by
    obtain ⟨A,_,rfl⟩ := mem_image.mp hi
    exact card_le_card inter_subset_right
  let C := R.image fun y => T.card - y
  have ce : C.card = R.card := card_image_of_injOn (by
    intro i hi j hj e
    have := bound i hi
    have := bound j hj
    change T.card - i = T.card - j at e
    omega)
  have dis : Disjoint L C := by
    refine disjoint_left.mpr ?_
    intro i hi hc
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp hc
    have bj := bound j hj
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hj
    exact ok A ha B hb (by omega)
  have sub : L ∪ C ⊆ range (T.card+1) := by
    intro i hi
    apply mem_range.mpr
    rcases mem_union.mp hi with l|r
    · obtain ⟨A,_,rfl⟩ := mem_image.mp l
      exact Nat.lt_succ_of_le (card_le_card inter_subset_right)
    obtain ⟨j,_,rfl⟩ := mem_image.mp r
    omega
  have := card_le_card sub
  rwa [card_union_of_disjoint dis,ce,card_range] at this

end UBound

namespace UBound
open Finset
variable {n : ℕ} {a b : Word n} {S T : Pool n} {x y : Fin n}

private def cutPred (a b : Word n) (S : Pool n) (x : Fin n) : Pool n :=
  S.filter fun z => pos a z < pos a x ∧ pos b z < pos b x

private noncomputable def cutRank (a b : Word n) (S : Pool n) (x : Fin n) : ℕ :=
  (cutPred a b S x).card - dist a b (cutPred a b S x)

private lemma cut_chain_bound (sub : T ⊆ S) (h : Same a b T) :
    T.card ≤ S.card - dist a b S := by
  have hh : Same a b (S \ (S \ T)) := by
    refine h.mono ?_
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_contra hno
    exact hn (mem_sdiff.mpr ⟨hi,hno⟩)
  have hle := dist_le hh
  rw [card_sdiff_of_subset sub] at hle
  have := card_le_card sub
  omega

-- A longest chain in the strict common predecessors extends by its endpoint.
private lemma cut_extend (hx : x ∈ T) (hs : cutPred a b S x ⊆ T) :
    cutRank a b S x < T.card - dist a b T := by
  obtain ⟨D,sub,ed,hchain⟩ := deletion a b (cutPred a b S x)
  have lt (i : Fin n) (hi : i ∈ cutPred a b S x \ D) :
      pos a i < pos a x ∧ pos b i < pos b x :=
    (mem_filter.mp (mem_sdiff.mp hi).1).2
  have hn : x ∉ cutPred a b S x \ D := fun h => lt_irrefl _ (lt x h).1
  have h : Same a b (insert x (cutPred a b S x \ D)) := by
    intro i hi j hj
    rcases mem_insert.mp hi with hi|hi
    · subst i
      rcases mem_insert.mp hj with hj|hj
      · subst j
        simp
      exact iff_of_false (lt j hj).1.asymm (lt j hj).2.asymm
    rcases mem_insert.mp hj with hj|hj
    · subst j
      exact iff_of_true (lt i hi).1 (lt i hi).2
    exact hchain i hi j hj
  have top := cut_chain_bound (insert_subset hx (sdiff_subset.trans hs)) h
  rw [card_insert_of_notMem hn,card_sdiff_of_subset sub,ed] at top
  exact top

private lemma cut_before (hx : x ∈ S) (e : pos a x < pos a y) (f : pos b x < pos b y) :
    cutRank a b S x < cutRank a b S y := by
  refine cut_extend (T := cutPred a b S y) (mem_filter.mpr ⟨hx,e,f⟩) ?_
  intro z hz
  obtain ⟨hz,za,zb⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,za.trans e,zb.trans f⟩

private lemma cut_inj (sub : T ⊆ S) (h : Same a b T) :
    Set.InjOn (cutRank a b S) (T : Set (Fin n)) := by
  intro i hi j hj he
  rcases lt_trichotomy (pos a i) (pos a j) with lt|eq|gt
  · exact ((cut_before (sub hi) lt ((h i hi j hj).mp lt)).ne he).elim
  · exact a.symm.injective (Fin.ext eq)
  exact ((cut_before (sub hj) gt ((h j hj i hi).mp gt)).ne he.symm).elim

end UBound

namespace UBound
open Finset
variable {n : ℕ}

lemma chain_image (r : Fin n → ℕ) (T : Finset ℕ) (F : Finset (Pool n)) (S : Pool n)
    (ne : F.Nonempty) (val : ∀ i ∈ S, r i ∈ T) (sub : ∀ A ∈ F, A ⊆ S)
    (ch : ∀ A ∈ F, ∀ B ∈ F, A ⊆ B ∨ B ⊆ A) :
    F.card + T.card ≤ 1 + ∑ t ∈ T,
      (F.image (fun A => (A ∩ (S.filter fun x => r x = t)).card)).card := by
  have e (t : ℕ) : F.image (fun A => (A ∩ (S.filter fun x => r x = t)).card) =
      F.image (fun A => (A.filter fun x => r x = t).card) := by
    apply image_congr
    intro A ha
    apply congrArg Finset.card
    ext i
    have s : i ∈ A → i ∈ S := fun hi => sub A ha hi
    simp
    tauto
  simp_rw [e]
  exact chain_card T F r (fun A ha i hi => val i (sub A ha hi)) ch ne

end UBound

open Finset UBound

theorem ulam_insertion_card_bound {n : ℕ} {x : Fin n} {a b : Word n} {d : ℕ}
    (F G : Fam n) (nf : F.Nonempty) (ng : G.Nonempty)
    (af : ∀ f ∈ F, Same f a (univ \ {x})) (bg : ∀ g ∈ G, Same g b (univ \ {x}))
    (eq : UBound.dist a b (univ \ {x}) = d)
    (co : ∀ f ∈ F, ∀ g ∈ G, n - d ≤ ulam_lcs n f g) :
    F.card + G.card ≤ d+2 := by
  let S : Pool n := univ \ {x}
  have ca : S.card + 1 = n := by
    have := card_sdiff_add_card_eq_card (subset_univ ({x} : Pool n))
    simpa [S] using this
  let r := cutRank a b S
  let T := range (S.card-d)
  have val (i : Fin n) (hi : i ∈ S) : r i ∈ T := by
    apply mem_range.mpr
    have bd := cut_extend (a := a) (b := b) (S := S) hi (filter_subset _ _)
    change UBound.dist a b S = d at eq
    rw [eq] at bd
    exact bd
  let C (t : ℕ) := S.filter fun i => r i = t
  let D := F.image (beforeX x)
  let E := G.image (beforeX x)
  obtain ⟨fd,cf⟩ := cut_chain x a F af
  obtain ⟨ge,cg⟩ := cut_chain x b G bg
  have ss (Y : Fam n) (A : Pool n) (ha : A ∈ Y.image (beforeX x)) : A ⊆ S := by
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    intro i hi
    simp [S]
    exact fun e => by subst i; simp [beforeX] at hi
  have fc := chain_image r T D S (nf.image _) val (ss F) cf
  have gc := chain_image r T E S (ng.image _) val (ss G) cg
  have bound (t : ℕ) (ht : t ∈ T) :
      (D.image (fun A => (A ∩ C t).card)).card + (E.image (fun A => (A ∩ C t).card)).card ≤
        (C t).card + 1 := by
    apply cut_packing
    intro A ha B hb
    obtain ⟨f,hf,rfl⟩ := mem_image.mp ha
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hb
    obtain ⟨U,us,sz,same,cross⟩ := cut_hits (af f hf) (bg g hg) eq (dist_of_lcs (co f hf g hg))
    have top : U.image r = T := by
      apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr fun i hi => val i (us hi)
      rw [card_image_of_injOn (cut_inj us same)]
      unfold T
      rw [card_range]
      omega
    obtain ⟨i,hi,rti⟩ := mem_image.mp (show t ∈ U.image r by rw [top]; exact ht)
    refine class_block (by simp [C,S]) (af f hf) (bg g hg) ?_
      ⟨i,mem_filter.mpr ⟨us hi,rti⟩,cross i hi⟩
    intro j hj k hk ja jb
    obtain ⟨js,rj⟩ := mem_filter.mp hj
    have e : r j < r k := cut_before js ja jb
    exact e.ne (rj.trans (mem_filter.mp hk).2.symm)
  have pet := sum_le_sum bound
  have csum : ∑ t ∈ T, (C t).card = S.card := by
    exact (sum_card_fiberwise_eq_card_filter S T r).trans
      (congrArg card (filter_true_of_mem val))
  rw [sum_add_distrib, sum_add_distrib,csum,sum_const, Nat.nsmul_eq_mul,mul_one] at pet
  have tc : T.card = S.card-d := card_range _
  change D.card = F.card at fd
  change E.card = G.card at ge
  unfold C at pet
  omega
