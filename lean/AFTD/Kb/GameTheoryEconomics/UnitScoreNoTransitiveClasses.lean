import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TournamentScoresUnitBallotsOfBinaryCut
import AFTD.Kb.GameTheoryEconomics.PermCardValLt
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_score_no_transitive_classes

Topic: social_choice   Node: 0914fd6fcd42

Provenance: original. Related work: IN-3896. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2. An obstruction to a natural construction for arXiv:2612.15764 §10. The transitive two-part realization at https://people.cs.uchicago.edu/~laci/students/guiduli.dir/barry-tournaments.pdf permits arbitrary cross edges. Experiments 101303, 101405, 101412, 101415 and 101416.

For every integer u≥6 the length 6u+3 list d having its first three entries u+1 and all others 3u+2 is nondecreasing and is realized by tournament outdegrees. But no assignment of natural class labels and two permutations P,R of the candidates gives d(i) for every i as the number of other-class candidates with smaller P value plus the number of same-class candidates with smaller R value. Thus one common order for comparisons between classes and a transitive order in each class cannot always suffice, even with arbitrary classes and both orders freely chosen.
-/

open Finset

namespace UnitClasses

variable {n : ℕ}

def rank (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) (x : Fin n) :=
  (S.filter fun y => P y < P x).card

lemma rank_lt {S : Finset (Fin n)} (P : Equiv.Perm (Fin n)) {x : Fin n} (hx : x ∈ S) :
    rank S P x < S.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun h => (lt_irrefl _) (mem_filter.mp (h hx)).2⟩

lemma rank_strict {S : Finset (Fin n)} {P : Equiv.Perm (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (h : P x < P y) : rank S P x < rank S P y := by
  apply card_lt_card
  constructor
  · intro z hz
    obtain ⟨hz,lt⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,lt.trans h⟩
  · intro e
    exact (lt_irrefl _) (mem_filter.mp (e (mem_filter.mpr ⟨hx,h⟩))).2

lemma rank_all (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k < S.card) : ∃ x ∈ S, rank S P x = k := by
  have inj : Set.InjOn (rank S P) S := by
    intro x hx y hy eq
    rcases lt_trichotomy (P x) (P y) with lt|e|lt
    · exact ((rank_strict hx lt).ne eq).elim
    · exact P.injective e
    · exact ((rank_strict hy lt).ne eq.symm).elim
  have eq : S.image (rank S P) = range S.card := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro j hj
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (rank_lt _ hx)
    · rw [card_image_of_injOn inj, card_range]
  exact mem_image.mp (eq.symm ▸ mem_range.mpr hk : k ∈ S.image (rank S P))

def outside (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) (x : Fin n) :=
  (univ.filter fun y => y ∉ S ∧ P y < P x).card

lemma position (S : Finset (Fin n)) (P : Equiv.Perm (Fin n)) (x : Fin n) :
    rank S P x + outside S P x = (P x).val := by
  have h := card_filter_add_card_filter_not
    (s := univ.filter fun y => P y < P x) (fun y => y ∈ S)
  have a : ((univ.filter fun y => P y < P x).filter fun y => y ∈ S) =
      (S.filter fun y => P y < P x) := by ext; simp [and_comm]
  have b : ((univ.filter fun y => P y < P x).filter fun y => y ∉ S) =
      (univ.filter fun y => y ∉ S ∧ P y < P x) := by ext; simp [and_comm]
  rw [a,b] at h
  exact h.trans (perm_card_val_lt P (P x))

lemma earlier {S : Finset (Fin n)} {P : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : outside S P x < outside S P y) : P x < P y := by
  by_contra! e
  apply (not_le_of_gt h)
  apply card_le_card
  intro z hz
  obtain ⟨hz,a,lt⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,a,lt.trans_le e⟩

variable {u : ℕ}

def score (x : Fin (6*u+3)) := if x.val < 3 then u+1 else 3*u+2

lemma sorted (u : ℕ) : Monotone (score (u := u)) := by
  intro i j h
  unfold score
  split_ifs <;> omega

lemma real (u : ℕ) : tournament_degree_vector_realizable (6*u+3) score := by
  let H (k : ℕ) := if k = 0 then 0 else if k = 1 then u+1 else if k = 2 then 2*u+1
    else (6*u+3-k)*(k-2)/2
  refine UnitStar.realize (6*u+3) score H (sorted _) rfl ?_ ?_
  · simp [H,show 6*u+3 ≠ 1 by omega,show 6*u+3 ≠ 2 by omega]
  intro i
  by_cases low : i.val < 3
  · unfold score H
    rw [if_pos low]
    have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases cases with e|e|e <;> rw [e] <;> norm_num <;> omega
  have a : 6*u+3-(i.val+1)+1 = 6*u+3-i.val := by omega
  have b : i.val-2+1 = i.val+1-2 := by omega
  have eq : (6*u+3-i.val)*(i.val-2) + 2*(3*u+2) =
      (6*u+3-(i.val+1))*(i.val+1-2) + 2*i.val := by
    rw [← a, ← b]
    ring_nf
    omega
  have div (x y a b : ℕ) (e : x+2*a = y+2*b) : a+x/2 = b+y/2 := by omega
  simp only [score,H,if_neg low,if_neg (show i.val ≠ 0 by omega),
    if_neg (show i.val ≠ 1 by omega),if_neg (show i.val ≠ 2 by omega),
    if_neg (show i.val+1 ≠ 0 by omega),if_neg (show i.val+1 ≠ 1 by omega),
    if_neg (show i.val+1 ≠ 2 by omega)]
  exact div _ _ _ _ eq

def high (S : Finset (Fin (6*u+3))) := (S.filter fun x => ¬ x.val < 3).card

lemma low_total (hu : 6 ≤ u) : (univ.filter fun x : Fin (6*u+3) => x.val < 3).card = 3 :=
  perm_card_val_lt (n:=6*u+3) (Equiv.refl (Fin (6*u+3))) ⟨3,by omega⟩

lemma high_bounds (hu : 6 ≤ u) (S : Finset (Fin (6*u+3))) :
    high S ≤ S.card ∧ S.card ≤ high S + 3 := by
  have a : (S.filter fun x => x.val < 3).card ≤ 3 := by
    apply le_trans _ (le_of_eq (low_total hu))
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have b := card_filter_add_card_filter_not (s := S) (fun x => x.val < 3)
  unfold high
  omega

/-- Inside a class, use order R. Against all other classes, use P. -/
def Good (S : Finset (Fin (6*u+3))) (P R : Equiv.Perm (Fin (6*u+3))) :=
  ∀ x ∈ S, score x = rank S R x + outside S P x

variable {S T : Finset (Fin (6*u+3))} {P R : Equiv.Perm (Fin (6*u+3))}

lemma size (g : Good S P R) : S.card ≤ 3*u+3 := by
  by_contra! e
  obtain ⟨i,hi,a⟩ := rank_all S R e
  have h := g i hi
  unfold score at h
  split at h <;> omega

lemma pos_bound (g : Good S P R) {i} (hi : i ∈ S) :
    (P i).val < S.card + 3*u+2 := by
  have a := rank_lt P hi
  have b := position S P i
  have h := g i hi
  unfold score at h
  split at h <;> omega

/-- At the two highest positions all outsiders precede both vertices
    if the vertices are in the same class. This is impossible because
    both scores must be high and the two internal ranks are distinct. -/
lemma different (hu : 6 ≤ u) (g : Good S P R) {x y : Fin (6*u+3)}
    (hx : x ∈ S) (px : (P x).val = 6*u+2) (py : (P y).val = 6*u+1) : y ∉ S := by
  intro hy
  have eq : outside S P x = outside S P y := by
    unfold outside
    congr 1
    ext z
    simp only [mem_filter,mem_univ,true_and]
    by_cases e : z ∈ S
    · simp [e]
    have a : P z ≠ P x := fun h => e ((P.injective h).symm ▸ hx)
    have b : P z ≠ P y := fun h => e ((P.injective h).symm ▸ hy)
    exact iff_of_true ⟨e,by omega⟩ ⟨e,by omega⟩
  have a := size g
  have b := rank_lt P hx
  have d := position S P x
  have f := g x hx
  have h := g y hy
  have e : rank S R x ≠ rank S R y := by
    rcases lt_trichotomy (R x) (R y) with lt|w|lt
    · exact (rank_strict hx lt).ne
    · have := R.injective w
      subst y
      omega
    · exact (rank_strict hy lt).ne.symm
  unfold score at f h
  split at f <;> split at h <;> omega

/-- If k lies in the indicated interval, its outside contribution is
    strictly larger than any low score. Among the high scorers, a larger
    internal rank gives a strictly smaller outside contribution. -/
lemma forced (g : Good S P R) {k : ℕ} (lo : u+2 ≤ k) (hi : k ≤ 2*u)
    {i} (mem : i ∈ S) (e : rank S R i = k) :
    (P i).val + 2*k + high S = 2*S.card + 3*u+1 := by
  have h := g i mem
  unfold score at h
  rw [if_neg (show ¬ i.val < 3 from by
      intro a
      rw [if_pos a] at h
      omega)] at h
  have large : u+1 < outside S P i := by omega
  have ord (x) (hx : x ∈ S) :
      P x < P i ↔ x.val < 3 ∨ R i < R x := by
    have d := g x hx
    unfold score at d
    by_cases low : x.val < 3
    · rw [if_pos low] at d
      exact iff_of_true (earlier (S:=S) (by omega)) (.inl low)
    rw [if_neg low] at d
    rcases lt_trichotomy (R x) (R i) with a|a|a
    · have r := rank_strict hx a
      have p : P i < P x := earlier (S:=S) (by omega)
      exact iff_of_false (not_lt_of_ge p.le) (not_or.mpr ⟨low,not_lt_of_ge a.le⟩)
    · have := R.injective a
      subst x
      simp [low]
    · have r := rank_strict mem a
      exact iff_of_true (earlier (S:=S) (by omega)) (.inr a)
  have lowbefore (x) (hx : x ∈ S) (low : x.val < 3) : R x < R i := by
    have d := g x hx
    unfold score at d
    rw [if_pos low] at d
    by_contra! hle
    rcases hle.eq_or_lt with a|a
    · have := R.injective a
      subst x
      omega
    · have r := rank_strict mem a
      omega
  let A := S.filter fun x => P x < P i
  let B := S.filter fun x => R x < R i
  have union : A ∪ insert i B = S := by
    ext x
    simp only [A,B,mem_union,mem_insert,mem_filter]
    constructor
    · rintro (⟨hx,_⟩|rfl|⟨hx,_⟩) <;> assumption
    · intro hx
      rcases lt_trichotomy (R x) (R i) with a|a|a
      · exact .inr (.inr ⟨hx,a⟩)
      · exact .inr (.inl (R.injective a))
      · exact .inl ⟨hx,(ord _ hx).mpr (.inr a)⟩
  have inter : A ∩ insert i B = S.filter (fun x => x.val < 3) := by
    ext x
    simp only [A,B,mem_inter,mem_insert,mem_filter]
    constructor
    · rintro ⟨⟨hx,p⟩,rfl|⟨_,r⟩⟩
      · exact (lt_irrefl _ p).elim
      exact ⟨hx,((ord _ hx).mp p).resolve_right (not_lt_of_ge r.le)⟩
    · rintro ⟨hx,l⟩
      exact ⟨⟨hx,(ord _ hx).mpr (.inl l)⟩,.inr ⟨hx,lowbefore _ hx l⟩⟩
  have count := card_union_add_card_inter A (insert i B)
  rw [union,inter,card_insert_of_notMem (by simp [B])] at count
  have total := card_filter_add_card_filter_not (s:=S) (fun x => x.val < 3)
  have pos := position S P i
  change A.card + outside S P i = (P i).val at pos
  rw [e] at h
  change B.card = k at e
  unfold high
  omega

/-- A class of at least 3u vertices occupies one parity of the three
    central positions. -/
lemma central (hu : 6 ≤ u) (g : Good S P R) (big : 3*u ≤ S.card)
    {z : ℕ} (lo : 3*u+1 ≤ z) (hi : z ≤ 3*u+3)
    (par : (z+high S)%2 = (3*u+1)%2) : ∃ i ∈ S, (P i).val = z := by
  have a := size g
  obtain ⟨b,c⟩ := high_bounds hu S
  let k := (2*S.card+3*u+1-z-high S)/2
  have kl : u+2 ≤ k := by unfold k; omega
  have kh : k ≤ 2*u := by unfold k; omega
  have ke : z + 2*k + high S = 2*S.card+3*u+1 := by unfold k; omega
  obtain ⟨x,hx,e⟩ := rank_all S R (show k < S.card by omega)
  have := forced g kl kh hx e
  exact ⟨x,hx,by omega⟩

lemma parity (hu : 6 ≤ u) (g : Good S P R) (f : Good T P R)
    (s : 3*u ≤ S.card) (t : 3*u ≤ T.card) (d : Disjoint S T) :
    high S % 2 ≠ high T % 2 := by
  intro h
  let z := 3*u+1 + high S%2
  have a : 3*u+1 ≤ z := by unfold z; omega
  have b : z ≤ 3*u+3 := by unfold z; omega
  obtain ⟨x,hx,px⟩ := central hu g s a b (by unfold z; omega)
  obtain ⟨y,hy,py⟩ := central hu f t a b (by unfold z; omega)
  have eq := P.injective (Fin.ext (px.trans py.symm))
  subst y
  exact disjoint_left.mp d hx hy

lemma missing (hu : 6 ≤ u) (d : Disjoint S T)
    (par : high S % 2 ≠ high T % 2) :
    ∃ x, x ∉ S ∧ x ∉ T ∧ ¬ x.val < 3 := by
  by_contra! h
  let A := S.filter fun i => ¬ i.val < 3
  let B := T.filter fun i => ¬ i.val < 3
  have dis : Disjoint A B := by
    exact d.mono (filter_subset _ _) (filter_subset _ _)
  have eq : A ∪ B = univ.filter (fun i : Fin (6*u+3) => ¬ i.val < 3) := by
    ext i
    simp only [A,B,mem_union,mem_filter,mem_univ,true_and]
    specialize h i
    tauto
  have count := card_filter_add_card_filter_not (s:=univ) (fun i : Fin (6*u+3) => i.val < 3)
  rw [low_total hu,← eq,card_union_of_disjoint dis,card_univ,Fintype.card_fin] at count
  change 3 + (high S + high T) = 6*u+3 at count
  omega

lemma contradiction_of_third (hu : 6 ≤ u) (g : Good S P R) (f : Good T P R)
    (s : 3*u+1 ≤ S.card) (t : 3*u ≤ T.card) (d : Disjoint S T)
    (par : high S % 2 ≠ high T % 2)
    {U : Finset (Fin (6*u+3))} (b : Good U P R)
    (ds : Disjoint S U) (dt : Disjoint T U)
    {x} (hx : x ∈ U) (highx : ¬ x.val < 3) : False := by
  have le := card_le_univ ((S ∪ T) ∪ U)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ds,dt⟩),
    card_union_of_disjoint d,Fintype.card_fin] at le
  have q := b x hx
  unfold score at q
  rw [if_neg highx] at q
  have a := rank_lt P hx
  have c := rank_lt R hx
  have p := position U P x
  have lo : 3*u+1 ≤ (P x).val := by omega
  have hi : (P x).val ≤ 3*u+3 := by omega
  by_cases even : ((P x).val+high S)%2 = (3*u+1)%2
  · obtain ⟨i,mem,eq⟩ := central hu g (by omega) lo hi even
    have := P.injective (Fin.ext eq)
    subst i
    exact disjoint_left.mp ds mem hx
  · obtain ⟨i,mem,eq⟩ := central hu f t lo hi (by omega)
    have := P.injective (Fin.ext eq)
    subst i
    exact disjoint_left.mp dt mem hx

lemma no_classes (hu : 6 ≤ u) (c : Fin (6*u+3) → ℕ)
    (P R : Equiv.Perm (Fin (6*u+3))) (h : ∀ i, score i =
      (univ.filter fun j => c j = c i ∧ R j < R i).card +
      (univ.filter fun j => c j ≠ c i ∧ P j < P i).card) : False := by
  let F (x : Fin (6*u+3)) := univ.filter fun y => c y = c x
  have mem (x) : x ∈ F x := by simp [F]
  have dis (x y) (e : y ∉ F x) : Disjoint (F x) (F y) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    simp only [F,mem_filter,mem_univ,true_and] at hz hw e
    exact e (hw.symm.trans hz)
  have good (x) : Good (F x) P R := by
    intro y hy
    have e : c y = c x := (mem_filter.mp hy).2
    simpa [rank,outside,F,e,filter_filter] using h y
  obtain ⟨i,pi⟩ := P.surjective (⟨6*u+2,by omega⟩ : Fin (6*u+3))
  obtain ⟨j,pj⟩ := P.surjective (⟨6*u+1,by omega⟩ : Fin (6*u+3))
  have a : (P i).val = 6*u+2 := congrArg Fin.val pi
  have b : (P j).val = 6*u+1 := congrArg Fin.val pj
  have di := dis i j (different hu (good i) (mem i) a b)
  have s : 3*u+1 ≤ (F i).card := by
    have := pos_bound (good i) (mem i)
    omega
  have t : 3*u ≤ (F j).card := by
    have := pos_bound (good j) (mem j)
    omega
  have par := parity hu (good i) (good j) (by omega) t di
  obtain ⟨x,hx,hy,hz⟩ := missing hu di par
  exact contradiction_of_third hu (good i) (good j) s t di par (good x)
    (dis i x hx) (dis j x hy) (mem x) hz

end UnitClasses

theorem unit_score_no_transitive_classes (u : ℕ) (hu : 6 ≤ u) :
    ∃ d : Fin (6*u+3) → ℕ, d = (fun i => if i.val < 3 then u+1 else 3*u+2) ∧
      Monotone d ∧ tournament_degree_vector_realizable (6*u+3) d ∧
      ¬ ∃ (c : Fin (6*u+3) → ℕ) (P R : Equiv.Perm (Fin (6*u+3))), ∀ i,
        d i = (Finset.univ.filter fun j => c j = c i ∧ R j < R i).card +
          (Finset.univ.filter fun j => c j ≠ c i ∧ P j < P i).card := by
  refine ⟨UnitClasses.score,rfl,UnitClasses.sorted u,UnitClasses.real u,?_⟩
  rintro ⟨c,P,R,h⟩
  exact UnitClasses.no_classes hu c P R h
