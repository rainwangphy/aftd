import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_ball_layout_bound

Topic: combinatorics   Node: 8c351d1215dd

Provenance: helper lemma. IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

For every integer t≥4 there exists an anticode of diameter at most two on t+2 labels with at least (t+2)t+2 members in which erasing the names of any t labels leaves at most 2t+5 distinct layouts, measured by the size of any subfamily with distinct positions of the two visible labels.
-/

set_option maxHeartbeats 1200000
namespace UMarkedBall
open UBound Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {a b : Word n} {x y : Fin n}

def ball (b : Word n) : Fam n := univ.biUnion fun x => cylinder b {x}

lemma anti (b : Word n) : Anti (ball b) 2 := by
  have rad (a : Word n) (h : a ∈ ball b) : UBound.dist a b univ ≤ 1 := by
    obtain ⟨x,_,hx⟩ := mem_biUnion.mp h
    simpa using dist_le (mem_cylinder.mp hx)
  intro c hc d hd
  have step := dist_triangle c b d univ
  rw [dist_symm b d,dist_univ c d] at step
  have u := rad c hc
  have v := rad d hd
  omega

lemma shift (h : a ∈ cylinder b {x}) (ne : y ≠ x) :
    pos a y + (if pos b x < pos b y then 1 else 0) =
    pos b y + (if pos a x < pos a y then 1 else 0) := by
  have part (w : Word n) :
      pos w y = rk w (univ \ {x}) y + (if pos w x < pos w y then 1 else 0) := by
    let E := (univ : Pool n).filter fun i => pos w i < pos w y
    have eq : (univ \ {x}).filter (fun i => pos w i < pos w y) = E \ {x} := by
      ext i
      simp [E,and_comm]
    have c := card_sdiff_add_card_inter E {x}
    have sz : E.card = pos w y := count_preceding w y
    unfold rk
    rw [eq]
    by_cases g : pos w x < pos w y
    · have hx : x ∈ E := by simp [E,g]
      have sub : ({x} : Pool n) ⊆ E := singleton_subset_iff.mpr hx
      rw [inter_eq_right.mpr sub,card_singleton] at c
      rw [if_pos g,c,sz]
    · have hx : x ∉ E := by simp [E,g]
      rw [if_neg g,sdiff_singleton_eq_erase,erase_eq_of_notMem hx,add_zero,sz]
  have eq : rk a (univ \ {x}) y = rk b (univ \ {x}) y := by
    unfold rk
    refine congrArg Finset.card (filter_congr ?_)
    exact fun z hz => mem_cylinder.mp h z hz y (by simp [ne])
  have p := part a
  have q := part b
  omega

def piece (b : Word n) (x : Fin n) : Fam n :=
  (cylinder b {x}).filter fun a => pos a x ≠ pos b x ∧ pos a x + 1 ≠ pos b x

lemma separate (b : Word n) : Set.PairwiseDisjoint (↑(univ : Pool n)) (piece b) := by
  intro x _ y _ ne
  apply disjoint_left.mpr
  intro a ax ay
  obtain ⟨cx,hx,gx⟩ := mem_filter.mp ax
  obtain ⟨cy,hy,gy⟩ := mem_filter.mp ay
  have h := shift cx ne.symm
  have g := shift cy ne
  split_ifs at * <;> omega

lemma size_piece (hn : 2 ≤ n) (b : Word n) (x : Fin n) :
    n - 2 + (if pos b x = 0 then 1 else 0) ≤ (piece b x).card := by
  let C := cylinder b {x}
  let K : Finset ℕ := if pos b x = 0 then {0} else {pos b x,pos b x - 1}
  have drop : (C \ piece b x).card ≤ K.card := by
    apply card_le_card_of_injOn (fun p => pos p x)
    · intro p hp
      obtain ⟨hc,no⟩ := mem_sdiff.mp hp
      have bad : ¬ (pos p x ≠ pos b x ∧ pos p x + 1 ≠ pos b x) :=
        fun h => no (mem_filter.mpr ⟨hc,h⟩)
      change pos p x ∈ K
      unfold K
      split <;> simp only [mem_insert,mem_singleton] <;> omega
    · intro p hp q hq eq
      exact fill p q {x} ((mem_cylinder.mp (mem_sdiff.mp hp).1).trans
        (mem_cylinder.mp (mem_sdiff.mp hq).1).symm) (by simpa using eq)
  have le := le_card_sdiff (piece b x) C
  have sz : C.card = n := by simp [C,card_cylinder]
  have c := card_insert_le (pos b x) ({pos b x - 1} : Finset ℕ)
  rw [card_singleton] at c
  unfold K at drop
  split_ifs at * <;> try rw [card_singleton] at drop
  all_goals omega

lemma size_ball (hn : 2 ≤ n) (b : Word n) :
    n*(n-2)+2 ≤ (ball b).card := by
  let P := (univ : Pool n).biUnion (piece b)
  have fresh : b ∉ P := by
    intro he
    obtain ⟨x,_,h⟩ := mem_biUnion.mp he
    exact (mem_filter.mp h).2.1 rfl
  let i : Fin n := ⟨0,by omega⟩
  have sub : insert b P ⊆ ball b := by
    intro a ha
    rcases mem_insert.mp ha with e|h
    · subst a
      exact mem_biUnion.mpr ⟨b i,mem_univ _,mem_cylinder.mpr (Same.refl _ _)⟩
    obtain ⟨x,hx,ax⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨x,hx,(mem_filter.mp ax).1⟩
  have sum := sum_le_sum (s:=univ) (fun x _ => size_piece hn b x)
  have zero (x : Fin n) : pos b x = 0 ↔ x = b i := by
    change (b.symm x).val = i.val ↔ _
    rw [← Fin.ext_iff,Equiv.symm_apply_eq]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,zero,
    sum_ite_eq',mem_univ,if_true] at sum
  have h := card_le_card sub
  rw [card_insert_of_notMem fresh] at h
  unfold P at h
  rw [card_biUnion (separate b)] at h
  omega

def band (b : Word n) (x y : Fin n) (a : Word n) : Prop :=
  pos a y + (if pos b x < pos b y then 1 else 0) =
    pos b y + (if pos a x < pos a y then 1 else 0)

lemma band_unique {c : Word n} (ne : x ≠ y)
    (h : band b x y a) (g : band b x y c) (e : pos a x = pos c x) :
    pos a y = pos c y := by
  have aa : pos a x ≠ pos a y := fun he => ne (pos_inj a he)
  have cc : pos c x ≠ pos c y := fun he => ne (pos_inj c he)
  unfold band at *
  split_ifs at * <;> omega

lemma cap (S : Pool n) (G : Fam n) (sub : G ⊆ ball b)
    (inj : ∀ a ∈ G, ∀ c ∈ G, (∀ i ∉ S, pos a i = pos c i) → a = c)
    (ne : x ≠ y) (outside : univ \ S = {x,y}) : G.card ≤ 2*n+1 := by
  have unique (a) (ha : a ∈ G) (c) (hc : c ∈ G)
      (e : pos a x = pos c x) (f : pos a y = pos c y) : a = c := by
    apply inj a ha c hc
    intro i hi
    have ii : i ∈ ({x,y} : Pool n) := by rw [← outside]; simp [hi]
    simp only [mem_insert,mem_singleton] at ii
    rcases ii with rfl|rfl <;> assumption
  let A := G.filter (band b x y)
  let B := (G \ A).filter (band b y x)
  let C := (G \ A) \ B
  have ca : A.card ≤ n := by
    refine le_trans ?_ (card_range n).le
    apply card_le_card_of_injOn (fun a => pos a x)
    · exact fun a _ => mem_range.mpr (a.symm x).isLt
    intro a ha c hc e
    obtain ⟨ga,h⟩ := mem_filter.mp ha
    obtain ⟨gc,g⟩ := mem_filter.mp hc
    exact unique a ga c gc e (band_unique ne h g e)
  have cb : B.card ≤ n-1 := by
    have yin : pos b y ∈ range n := mem_range.mpr (b.symm y).isLt
    refine le_trans ?_ (show ((range n).erase (pos b y)).card ≤ n-1 by rw [card_erase_of_mem yin,card_range])
    apply card_le_card_of_injOn (fun a => pos a y)
    · intro a ha
      obtain ⟨h,g⟩ := mem_filter.mp ha
      obtain ⟨ga,no⟩ := mem_sdiff.mp h
      refine mem_erase.mpr ⟨?_,mem_range.mpr (a.symm y).isLt⟩
      intro e
      change pos a y = pos b y at e
      have eq := band_unique ne.symm g (show band b y x b from rfl) e
      apply no
      exact mem_filter.mpr ⟨ga,by unfold band; rw [eq,e]⟩
    intro a ha c hc e
    obtain ⟨ga,h⟩ := mem_filter.mp ha
    obtain ⟨gc,g⟩ := mem_filter.mp hc
    exact unique a (mem_sdiff.mp ga).1 c (mem_sdiff.mp gc).1 (band_unique ne.symm h g e) e
  have pair (a) (ac : a ∈ C) : a ∈ G ∧
      ((pos a x = pos b x+1 ∧ pos a y = pos b y+1) ∨
        (pos a x+1 = pos b x ∧ pos a y+1 = pos b y)) := by
    obtain ⟨h,no⟩ := mem_sdiff.mp ac
    obtain ⟨ga,na⟩ := mem_sdiff.mp h
    have bad : ¬ band b x y a := fun p => na (mem_filter.mpr ⟨ga,p⟩)
    have bad' : ¬ band b y x a := fun p => no (mem_filter.mpr ⟨h,p⟩)
    obtain ⟨z,_,az⟩ := mem_biUnion.mp (sub ga)
    have xz : x ≠ z := by rintro rfl; exact bad (shift az ne.symm)
    have yz : y ≠ z := by rintro rfl; exact bad' (shift az ne)
    have sx := shift az xz
    have sy := shift az yz
    have cmp := mem_cylinder.mp az x (by simp [xz]) y (by simp [yz])
    have rev := mem_cylinder.mp az y (by simp [yz]) x (by simp [xz])
    unfold band at bad bad'
    rw [if_congr cmp rfl rfl] at bad
    rw [if_congr rev rfl rfl] at bad'
    refine ⟨ga,?_⟩
    split_ifs at sx sy <;> omega
  have cc : C.card ≤ 2 := by
    rw [← card_range 2]
    apply card_le_card_of_injOn (fun a => if pos a x < pos b x then 0 else 1)
    · intro a _
      simp only [mem_range]
      split <;> decide
    intro a ha c hc e
    obtain ⟨ga,h⟩ := pair a ha
    obtain ⟨gc,g⟩ := pair c hc
    change (if pos a x < pos b x then 0 else 1 : ℕ) = (if pos c x < pos b x then 0 else 1) at e
    apply unique a ga c gc <;> split_ifs at e <;> omega
  have l := le_card_sdiff A G
  have r : (G \ A).card - B.card ≤ C.card := le_card_sdiff _ _
  have hn : 0 < n := Nat.zero_lt_of_lt x.isLt
  omega
end
end UMarkedBall

open UBound Finset

theorem ulam_ball_layout_bound (t : ℕ) (ht : 4 ≤ t) :
    ∃ F : Fam (t+2), Anti F 2 ∧ (t+2)*t+2 ≤ F.card ∧
      ∀ (S : Pool (t+2)) (G : Fam (t+2)), S.card = t → G ⊆ F →
        (∀ a ∈ G, ∀ b ∈ G, (∀ i ∉ S, pos a i = pos b i) → a = b) →
          G.card ≤ 2*t+5 := by
  let b : Word (t+2) := 1
  refine ⟨UMarkedBall.ball b,UMarkedBall.anti b,?_,?_⟩
  · simpa using UMarkedBall.size_ball (by omega : 2 ≤ t+2) b
  intro S G st gf inj
  have two : (univ \ S).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,st]
    omega
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp two
  have := UMarkedBall.cap S G gf inj ne eq
  omega
