import AFTD.Prelude
import AFTD.Kb.Tcs.UlamBloomTwo
import AFTD.Kb.Tcs.UlamBloomPlace
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRelabelingAnticode

/-!
# ulam_bloom_targets

Topic: combinatorics   Node: af2443573447

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/choices-4048.md

Suppose S and X are disjoint, |S|≥5 and |X|≥2m. In w all x of X have the same set of predecessors in S. A word a differs on S from w but is at distance at most one from w on every S plus x for x in X. Then there are (m+1)² words with pairwise different orders on S union X agreeing with w on S, reversing the a order on X, and sharing fewer than |S| letters in order with a inside S union X.
-/

set_option maxHeartbeats 1300000
open UBound Finset UPoint UBloom

namespace UBloom
variable {n : ℕ}

lemma disagree {a w : Word n} {S : Pool n} (h : ¬ Same a w S) :
    ∃ u ∈ S, ∃ v ∈ S, pos w u < pos w v ∧ pos a v < pos a u := by
  by_contra bad
  have imp (u : Fin n) (us : u ∈ S) (v : Fin n) (vs : v ∈ S) (lt : pos w u < pos w v) :
      pos a u < pos a v := by
    rcases lt_trichotomy (pos a u) (pos a v) with e|e|e
    · exact e
    · exact (lt.ne (congrArg (pos w) (UBound.pos_inj _ e))).elim
    · exact (bad ⟨u,us,v,vs,lt,e⟩).elim
  apply h
  intro u us v vs
  refine ⟨fun l => ?_,imp u us v vs⟩
  rcases lt_trichotomy (pos w u) (pos w v) with e|e|e
  · exact e
  · exact (l.ne (congrArg (pos a) (UBound.pos_inj _ e))).elim
  · exact (l.asymm (imp v vs u us e)).elim

lemma avoid {S X : Pool n} {a b : Word n} {u v : Fin n}
    (us : u ∈ S) (vs : v ∈ S) (rev : pos b u < pos b v) (flip : pos a v < pos a u)
    (back : ∀ x ∈ X, ∀ y ∈ X, pos b x < pos b y ↔ pos a y < pos a x)
    (gap : ∀ x ∈ X, profile a (S \ {u,v}) x ≠ profile b (S \ {u,v}) x) :
    (S ∪ X).card < UBound.dist a b (S ∪ X) + S.card := by
  obtain ⟨D,sub,dc,h⟩ := deletion a b (S ∪ X)
  let Z := (S ∪ X) \ D
  by_contra! no
  have large : S.card ≤ Z.card := by
    unfold Z
    rw [card_sdiff_of_subset sub]
    omega
  have lost : u ∉ Z ∨ v ∉ Z := by
    by_contra! inv
    exact flip.asymm ((h u inv.1 v inv.2).mpr rev)
  obtain ⟨x,hx,nx⟩ := not_subset.mp (show ¬ Z ⊆ S by
    intro ss
    have eq := eq_of_subset_of_card_le ss large
    rw [eq] at lost
    exact lost.elim (fun a => a us) (fun a => a vs))
  have xx := (mem_union.mp (mem_sdiff.mp hx).1).resolve_left nx
  have only (y : Fin n) (hy : y ∈ Z) (ny : y ∉ S) : x = y := by
    have yy := (mem_union.mp (mem_sdiff.mp hy).1).resolve_left ny
    rcases lt_trichotomy (pos a x) (pos a y) with lt|e|gt
    · exact (lt.asymm ((back x xx y yy).mp ((h x hx y hy).mp lt))).elim
    · exact UBound.pos_inj _ e
    · exact (gt.asymm ((back y yy x xx).mp ((h y hy x hx).mp gt))).elim
  have sg : Z ⊆ insert x S := by
    intro i hi
    by_cases is : i ∈ S
    · exact mem_insert_of_mem is
    exact mem_insert.mpr (Or.inl (only i hi is).symm)
  have one : ((insert x S) \ Z).card ≤ 1 := by
    rw [card_sdiff_of_subset sg,card_insert_of_notMem nx]
    omega
  apply gap x xx
  apply filter_congr
  intro i hi
  obtain ⟨is,notmem⟩ := mem_sdiff.mp hi
  have iz : i ∈ Z := by
    by_contra ni
    have miss : i ∈ (insert x S) \ Z := mem_sdiff.mpr ⟨mem_insert_of_mem is,ni⟩
    apply notmem
    rcases lost with uo|vo
    · exact mem_insert.mpr (Or.inl (card_le_one.mp one i miss _ (mem_sdiff.mpr
        ⟨mem_insert_of_mem us,uo⟩)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (card_le_one.mp one i miss _ (mem_sdiff.mpr
        ⟨mem_insert_of_mem vs,vo⟩))))
  exact h _ iz _ hx

private def skip (e h : ℕ) := if h < e then h else h+1

private def step (m i j r : ℕ) := if r < i then 2 else if r < m+j then 1 else 0

private lemma recover (m i j p q : ℕ) (im : i ≤ m) (jm : j ≤ m) (pm : p ≤ m) (qm : q ≤ m)
    (eq : ∀ r, r < 2*m → step m i j r = step m p q r) : i = p ∧ j = q := by
  have first : i = p := by
    rcases lt_trichotomy i p with lt|e|gt
    · have := eq i (by omega)
      unfold step at this
      split_ifs at this <;> omega
    · exact e
    · have := eq p (by omega)
      unfold step at this
      split_ifs at this <;> omega
  subst p
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j q with lt|e|gt
  · have := eq (m+j) (by omega)
    unfold step at this
    split_ifs at this <;> omega
  · exact e
  · have := eq (m+q) (by omega)
    unfold step at this
    split_ifs at this <;> omega

lemma hit (a : Word n) (X : Pool n) (r : ℕ) (hr : r < X.card) : ∃ x ∈ X, rk a X x = r := by
  have l := initial_count a X r hr.le
  have u := initial_count a X (r+1) hr
  by_contra! no
  have eq : (X.filter fun x => rk a X x < r) = (X.filter fun x => rk a X x < r+1) := by
    apply filter_congr
    intro x hx
    have := no x hx
    omega
  rw [eq] at l
  omega

end UBloom

theorem ulam_bloom_targets {n m : ℕ} (w a : Word n) (S X : Pool n)
    (ht : 5 ≤ S.card) (dis : Disjoint S X) (many : 2*m ≤ X.card)
    (gap : ∀ x ∈ X, ∀ y ∈ X, profile w S x = profile w S y)
    (close : ∀ x ∈ X, UBound.dist w a (insert x S) ≤ 1)
    (bad : ¬ Same a w S) :
    ∃ b : Fin (m+1) × Fin (m+1) → Word n,
      (∀ i, Same (b i) w S ∧ (∀ x ∈ X, ∀ y ∈ X, pos (b i) x < pos (b i) y ↔
        pos a y < pos a x) ∧ (S ∪ X).card < UBound.dist a (b i) (S ∪ X) + S.card) ∧
        ∀ i j, Same (b i) (b j) (S ∪ X) → i = j := by
  classical
  obtain ⟨u,us,v,vs,rev,flip⟩ := disagree bad
  let R := S \ {u,v}
  have rs : R ⊆ S := sdiff_subset
  have rc : 3 ≤ R.card := by
    have z := le_card_sdiff ({u,v} : Pool n) S
    have eq : ({u,v} : Pool n).card = 2 := by
      have ne : u ≠ v := fun e => rev.ne (congrArg (pos w) e)
      simp [ne]
    change 3 ≤ (S \ {u,v}).card
    omega
  have matchR := (ulam_bloom_two w a S X dis gap close us vs rev flip).2
  obtain ⟨e,he⟩ : ∃ e, ∀ x ∈ X, (profile a R x).card = e := by
    rcases X.eq_empty_or_nonempty with xx|⟨z,hz⟩
    · exact ⟨0,by simp [xx]⟩
    refine ⟨(profile w R z).card, fun x hx => ?_⟩
    rw [show profile a R x = profile w R x from matchR x hx]
    apply congrArg Finset.card
    apply filter_congr
    intro i hi
    have := congrArg (fun A => i ∈ A) (gap x hx z hz)
    simpa [profile,rs hi] using this
  let J := Fin (m+1) × Fin (m+1)
  let f (i : J) (x : Fin n) := skip e (step m i.1.val i.2.val (rk a X x))
  have make (i : J) : ∃ b : Word n, Same b w S ∧
      (∀ x ∈ X, ∀ y ∈ X, pos b x < pos b y ↔ pos a y < pos a x) ∧
      ∀ x ∈ X, (profile b R x).card = f i x := by
    apply ulam_bloom_place w a S X R dis rs (f i)
    · intro x _
      unfold f skip step
      split_ifs <;> omega
    · intro x hx y hy lt
      have z : rk a X y < rk a X x := (rk_lt hy hx).mpr lt
      unfold f skip step
      split_ifs <;> omega
  choose b hb back place using make
  refine ⟨b,fun i => ⟨hb i,back i,?_⟩,?_⟩
  · refine avoid us vs ((hb i u us v vs).mpr rev) flip (back i) ?_
    intro x hx eq
    have q := congrArg Finset.card eq
    change (profile a R x).card = (profile (b i) R x).card at q
    rw [he x hx,place i x hx] at q
    unfold f skip at q
    split_ifs at q <;> omega
  intro i j co
  have h : ∀ r, r < 2*m → step m i.1.val i.2.val r = step m j.1.val j.2.val r := by
    intro r hr
    obtain ⟨x,hx,ex⟩ := hit a X r (hr.trans_le many)
    have eq : profile (b i) R x = profile (b j) R x := by
      apply filter_congr
      intro y hy
      exact co _ (mem_union_left _ (rs hy)) _ (mem_union_right _ hx)
    have z := congrArg Finset.card eq
    rw [place i x hx,place j x hx] at z
    unfold f skip at z
    rw [ex] at z
    split_ifs at z <;> omega
  have k := recover m i.1.val i.2.val j.1.val j.2.val
    (Nat.le_of_lt_succ i.1.isLt) (Nat.le_of_lt_succ i.2.isLt)
    (Nat.le_of_lt_succ j.1.isLt) (Nat.le_of_lt_succ j.2.isLt) h
  exact Prod.ext (Fin.ext k.1) (Fin.ext k.2)
