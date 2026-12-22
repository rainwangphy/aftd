import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFiniteLabelDistances
import AFTD.Kb.GameTheoryEconomics.CondorcetRankWindowSpacing
import AFTD.Kb.GameTheoryEconomics.CondorcetRankMarkProduct
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFoldOscillation
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSparseWindow
import AFTD.Kb.GameTheoryEconomics.CondorcetRankFoldResponse
import AFTD.Kb.GameTheoryEconomics.CondorcetRankSmoothExposure
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# condorcet_rank_finite_family

Topic: social_choice   Node: 2d823b933c92

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

For any positive N and L and height D there is a positive c so that every integer convex area B with increments bounded by positive Q and B(0)=0 has a finite nonempty family of natural score columns on N times c voters. Its nested levels satisfy the local exposure bound for every family of at most L, with four previous-level columns and reserve Q times L times c. Every four columns have an activated response of total cost at least B(Nc) minus Qc that beats all four off their top levels.
-/

open Finset
set_option maxHeartbeats 9500000
set_option maxRecDepth 5500

theorem condorcet_rank_finite_family
    (N L D : ℕ) (hN : 0 < N) (hL : 0 < L) :
    ∃ c : ℕ, 0 < c ∧
    ∀ (Q : ℕ), 0 < Q → ∀ B : ℕ → ℕ, B 0 = 0 → Monotone B →
      (∀ i j : ℕ, i ≤ j → B j ≤ B i + Q * (j-i)) →
      (∀ i j t : ℕ, i ≤ j → B (i+t) + B j ≤ B i + B (j+t)) →
    ∃ m : ℕ, 0 < m ∧
    ∃ (s : Fin m → Fin (N*c) → ℕ) (H : ℕ → Fin m → Finset (Fin (N*c))),
      (∀ j < D, ∀ x, H (j+1) x ⊆ H j x) ∧
      (∀ j < D, ∀ W : Finset (Fin m), W.Nonempty → W.card ≤ L →
        ∃ x ∈ W, ∃ T : Finset (Fin m), T.card ≤ 4 ∧
          let E := (W.erase x).biUnion (H (j+1))
          let U := T.biUnion (H j)
          Q * (H (j+1) x \ E).card + B (U ∩ E).card ≤ B U.card + Q*(L*c)) ∧
      (∀ t : Fin 4 → Fin m, ∃ x, ∃ A : Finset (Fin (N*c)),
        B (N*c) ≤ Q*A.card + Q*c ∧
        ∀ v ∈ A, (∀ i, v ∉ H D (t i)) → ∀ i, s (t i) v < s x v) := by
  classical
  obtain ⟨b,P,w,z,hb,hP,hzero,hcap,hwindows,hgap⟩ := condorcet_rank_window_spacing N D
  have hp : 0 < P := by rw [hP]; positivity
  obtain ⟨A,fA,nA,d,diag,fresh,source⟩ :=
    condorcet_finite_label_distances 4 L P hL hp
  letI : Fintype A := fA
  letI : Nonempty A := nA
  obtain ⟨c,hc,mark,put,mk,keep,twice,unchanged,commute,avg⟩ :=
    condorcet_rank_mark_product A N hN
  refine ⟨c,hc,?_⟩
  intro Q hQ B h0 hm hl hcv
  let V := Fin (N*c)
  let Z := A × (V → Fin (P+1))
  let val (x : Z) (v : V) := (x.2 v).val
  have cap (x : Z) (v : V) : val x v ≤ P := Nat.le_of_lt_succ (x.2 v).isLt
  let far (a u : A) := max b (P-d a u)
  let good (x : Z) : Prop :=
    (∀ v i k, i ≤ k → val x (put x.1 v k) ≤ val x (put x.1 v i)) ∧
    ∀ u v i, Nat.dist (val x v) (val x (put u v i)) ≤ far x.1 u
  have chooseLevel (x : Z) (j : ℕ) : ∃ i : Fin N, j ≠ 0 →
      (univ.filter fun v => w j i-b ≤ val x v ∧ val x v ≤ w j i+b).card ≤ c := by
    by_cases hj : j=0
    · exact ⟨⟨0,hN⟩,fun h => (h hj).elim⟩
    obtain ⟨i,hi⟩ := condorcet_rank_sparse_window (val x) N hN
      (fun i => w j i - b) (fun i => w j i + b)
      (fun i l hil => (hwindows _ (Nat.pos_of_ne_zero hj) i l hil).1)
    rw [Fintype.card_fin] at hi
    exact ⟨i,fun _ => Nat.le_of_mul_le_mul_left hi hN⟩
  choose idx thin using chooseLevel
  let ht (j : ℕ) (x : Z) := w j (idx x j)
  let H (j : ℕ) (x : Z) := univ.filter fun v => ht j x ≤ val x v
  have nest (j : ℕ) (hj : j < D) (x : Z) : H (j+1) x ⊆ H j x := by
    intro v hv
    apply mem_filter.mpr
    refine ⟨mem_univ _, le_trans ?_ (mem_filter.mp hv).2⟩
    have hh := hgap j hj (idx x j) (idx x j) (idx x (j+1))
    unfold ht
    rcases hh.1 with rfl|h
    · rw [(hzero _).1]
      omega
    omega
  let cover (j : ℕ) (t : Fin 4 → Z) := univ.biUnion fun i => H j (t i)
  let cost (x : Z) (t : Fin 4 → Z) : Prop :=
    ∀ j < D, ∀ E : Finset V, (∀ v i k, i ≤ k → put x.1 v k ∈ E → put x.1 v i ∈ E) →
       Q*(H (j+1) x \ E).card + B (cover j t ∩ E).card ≤ B (cover j t).card + Q*c
  let stable (S : Set Z) : Prop := ∀ x ∈ S, good x ∧
    ∃ t : Fin 4 → Z, (∀ i, t i ∈ S) ∧ cost x t
  let M : Set Z := {x | ∃ S : Set Z, stable S ∧ x ∈ S}
  have ok : stable M := by
    intro x hx
    obtain ⟨S,hS,hx'⟩ := hx
    obtain ⟨g,t,hs,k⟩ := hS x hx'
    exact ⟨g,t,fun i => ⟨S,hS,hs i⟩,k⟩
  have add (x : Z) (g : good x) (t : Fin 4 → Z) (hs : ∀ i, t i ∈ M) (k : cost x t) : x ∈ M := by
    refine ⟨insert x M, ?_,Set.mem_insert x _⟩
    intro y hy
    rcases hy with rfl|hy
    · exact ⟨g,t,fun i => Set.mem_insert_of_mem _ (hs i),k⟩
    obtain ⟨g',t',h',k'⟩ := ok y hy
    exact ⟨g',t',fun i => Set.mem_insert_of_mem _ (h' i),k'⟩
  have start : M.Nonempty := by
    let x : Z := (Classical.arbitrary A,fun _ => 0)
    refine ⟨x,{x},?_,Set.mem_singleton _⟩
    intro y hy
    have hy' : y=x := hy
    subst y
    refine ⟨?_,fun _ => x,fun _ => Set.mem_singleton _,?_⟩
    · simp [good,val,x,Nat.dist]
    intro j hj E he
    have emp : H (j+1) x = ∅ := by
      have hhi : 0 < ht (j+1) x :=
        lt_of_le_of_lt (Nat.zero_le _) (hgap j hj (idx x j) (idx x j) (idx x (j+1))).2
      exact eq_empty_iff_forall_notMem.mpr fun v hv => Nat.not_lt_of_ge
        (show ht (j+1) x ≤ 0 from (mem_filter.mp hv).2) hhi
    rw [emp,empty_sdiff,card_empty,Nat.mul_zero,zero_add]
    exact le_trans (hm (card_le_card inter_subset_left)) (Nat.le_add_right _ _)
  have extend (t : Fin 4 → Z) (hs : ∀ i, t i ∈ M) :
      ∃ x ∈ M, ∃ G : Finset V, B (N*c) ≤ Q*G.card + Q*c ∧
        ∀ v ∈ G, (∀ i, v ∉ H D (t i)) → ∀ i, val (t i) v < val x v := by
    obtain ⟨a,ha⟩ := fresh fun i => (t i).1
    let zero : Fin N := ⟨0,hN⟩
    let m (v : V) := univ.sup' univ_nonempty fun i => val (t i) (put a v zero)
    have att (v : V) : ∃ i, m v = val (t i) (put a v zero) := by
      obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α:=Fin 4))
        (fun i => val (t i) (put a v zero))
      exact ⟨i,hi⟩
    have le (v : V) (i) : val (t i) (put a v zero) ≤ m v :=
      le_sup' (fun i => val (t i) (put a v zero)) (mem_univ i)
    have mp (v) : m v ≤ P := by
      obtain ⟨i,hi⟩ := att v
      rw [hi]
      exact cap _ _
    have close (v : V) (i) : Nat.dist (val (t i) v) (val (t i) (put a v zero)) ≤ b := by
      have h := (ok _ (hs i)).1.2 a v zero
      have k := (ha i).1
      unfold far at h
      exact h.trans (max_le le_rfl (by omega))
    have frozen (v i) : m (put a v i) = m v := by simp [m,twice]
    obtain ⟨T,ta,pay,gate⟩ := condorcet_rank_fold_response hN hQ
      (Fintype.card_fin (N*c)) B h0 hm hl hcv (mark a) (put a) (mk a) (avg a)
      m mp frozen w z (fun i => (hzero i).2)
      (fun j hj i l hi => (hwindows j hj i l hi).2) (fun j hj l i => (hgap j hj i l i).2)
    let fold (n r : ℕ) := min P (min n (2*r-n) + 8*b - min n (2*r-n)/b)
    let x : Z := (a,fun v => ⟨fold (m v) (T (mark a v)),Nat.lt_succ_of_le (min_le_left _ _)⟩)
    have formula (v : V) : val x v = fold (m v) (T (mark a v)) := rfl
    have gx : good x := by
      constructor
      · intro v i k hk
        change val x (put a v k) ≤ val x (put a v i)
        rw [formula,formula,mk,mk,frozen,frozen]
        have mono : Monotone (fun s : ℕ => s+8*b-s/b) := by
          apply monotone_nat_of_le_succ
          intro s
          have hh : (s+1)/b < s/b + 2 := by
            apply (Nat.div_lt_iff_lt_mul hb).mpr
            have h1 := Nat.mod_add_div s b
            have h2 := Nat.mod_lt s hb
            rw [Nat.add_mul,mul_comm (s/b)]
            omega
          omega
        exact min_le_min le_rfl (mono (min_le_min le_rfl
          (Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (ta hk)) _)))
      intro u v i
      change Nat.dist (val x v) (val x (put u v i)) ≤ far a u
      by_cases hua : u = a
      · subst u
        have h1 := cap x v
        have h2 := cap x (put a v i)
        unfold far Nat.dist
        rw [diag]
        omega
      have hchild (r : Fin 4) :
          Nat.dist (val (t r) (put a v zero)) (val (t r) (put a (put u v i) zero)) ≤ far a u + 1 := by
        rw [commute a u hua]
        apply ((ok _ (hs r)).1.2 u (put a v zero) i).trans
        have hdu := (ha r).2 u
        unfold far
        omega
      have mm : Nat.dist (m v) (m (put u v i)) ≤ far a u + 1 := by
        obtain ⟨r,hr⟩ := att v
        obtain ⟨l,hl'⟩ := att (put u v i)
        have h1 := le v l
        have h2 := le (put u v i) r
        have h3 := hchild r
        have h4 := hchild l
        unfold Nat.dist at h3 h4 ⊢
        omega
      rw [formula,formula,unchanged a u hua]
      exact Nat.le_of_lt_succ (condorcet_rank_fold_oscillation b P (far a u+1)
        _ _ (T (mark a v)) hb (le_trans (le_max_left _ _) (Nat.le_succ _)) mm)
    have cx : cost x t := by
      intro j hj E he
      apply gate j hj (idx x (j+1)) (cover j t) E _ he
      intro i v hv
      obtain ⟨l,hv'⟩ := att v
      refine mem_biUnion.mpr ⟨l,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rcases (hgap j hj (idx (t l) j) i i).1 with hj0|big
      · rw [hj0]
        simp [ht,(hzero _).1]
      have e := close v l
      unfold Nat.dist at e
      unfold ht
      omega
    rw [Fintype.card_fin] at pay
    refine ⟨x,add x gx t hs cx,_,pay,?_⟩
    intro v hv avoid i
    have hn := (mem_filter.mp hv).2
    have e := close v i
    have h1 := le v i
    have h2 : val (t i) v < P := lt_of_lt_of_le
      (lt_of_not_ge fun h => avoid i (mem_filter.mpr ⟨mem_univ _,h⟩)) (hcap D le_rfl _)
    have md : m v / b ≤ 4*b := by
      have h := Nat.div_le_div_right (c:=b) (mp v)
      rw [hP,Nat.mul_div_cancel _ hb] at h
      exact h
    rw [formula]
    unfold Nat.dist at e
    unfold fold
    rw [min_eq_left (show m v ≤ 2*T (mark a v)-m v by omega)]
    omega
  letI : Nonempty M := ⟨⟨start.choose,start.choose_spec⟩⟩
  let e := (Fintype.equivFin M).symm
  let p (i : Fin (Fintype.card M)) : Z := (e i).val
  have mem (i) : p i ∈ M := (e i).property
  refine ⟨Fintype.card M,Fintype.card_pos,fun i => val (p i),fun j i => H j (p i),
    fun j hj i => nest j hj (p i),?_,?_⟩
  · intro j hj W hw hW
    let lab (i : Fin (Fintype.card M)) := (p i).1
    obtain ⟨a,ha,source'⟩ := source (W.image lab) (hw.image _) (card_image_le.trans hW)
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨_,t,ht',cost'⟩ := ok (p x) (mem x)
    let r (i : Fin 4) := e.symm ⟨t i, ht' i⟩
    let R := W.erase x
    let T := univ.image r
    have pr (i) : p (r i) = t i := by simp [p,r]
    have eq : T.biUnion (fun l => H j (p l)) = cover j t := by
      ext v
      simp only [T,cover,mem_biUnion,mem_image,mem_univ,true_and]
      constructor
      · rintro ⟨l,⟨i,rfl⟩,h⟩
        rw [pr] at h
        exact ⟨i,h⟩
      rintro ⟨i,h⟩
      exact ⟨r i,⟨i,rfl⟩,by rwa [pr]⟩
    refine ⟨x,hx,T,card_image_le.trans (by simp),?_⟩
    dsimp only
    rw [eq]
    have cross (i) (hi : i ∈ R) :
        (∀ v l k, l ≤ k → val (p i) (put (lab x) v k) ≤ val (p i) (put (lab x) v l)) ∨
        (∀ v l, Nat.dist (val (p i) v) (val (p i) (put (lab x) v l)) ≤ b) := by
      have g := (ok (p i) (mem i)).1
      by_cases h : lab i = lab x
      · left
        rw [← h]
        exact g.1
      right
      have big := source' _ (mem_image_of_mem _ (mem_of_mem_erase hi)) h
      intro v l
      apply (g.2 _ _ _).trans
      change max b (P - d (lab i) (lab x)) ≤ b
      omega
    have pass := condorcet_rank_smooth_exposure B hl (mark (lab x)) (put (lab x))
      (mk _) (keep _) (twice _) (fun i => val (p i)) (fun i => ht (j+1) (p i)) R
      (fun i _ => thin _ _ (Nat.succ_ne_zero _)) cross (H (j+1) (p x)) (cover j t)
      (cost' j hj)
    have rle : R.card+1 ≤ L := by
      unfold R
      rw [card_erase_of_mem hx]
      have := hw.card_pos
      omega
    exact le_trans pass (Nat.add_le_add_left (Nat.mul_le_mul_left Q
      (Nat.mul_le_mul_right c rle)) _)
  · intro t
    obtain ⟨x,hx,G,pay,win⟩ := extend (fun i => p (t i)) (fun i => mem _)
    refine ⟨e.symm ⟨x,hx⟩,G,pay,?_⟩
    have eq : p (e.symm ⟨x,hx⟩) = x := by simp [p]
    dsimp only
    rw [eq]
    exact win
