import AFTD.Prelude

/-!
# condorcet_rank_cube_zero

Topic: social_choice   Node: aff3cdae1366

Provenance: helper lemma. OP-4157, IN-2651. Four-seat opposition as in https://hexagonmath.org/pdf/2611.00898v1 and the lottery approach in https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/product_lottery.md.

If a continuous vector field on real n-space has each component nonnegative on the corresponding lower face of the unit cube and nonpositive on its upper face, it has a zero in the cube.
-/

open Finset
namespace RankLattice
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
abbrev Point := ℕ → ℕ
abbrev Label := Point → ℕ

def inc (x : Point) (i : ℕ) : Point := fun j => x j + if j=i then 1 else 0
lemma inc_le (x : Point) (i : ℕ) : x ≤ inc x i := fun _ => Nat.le_add_right _ _
lemma commute (x : Point) (i j : ℕ) : inc (inc x i) j = inc (inc x j) i := by
  funext k
  simp only [inc]
  omega

def paths (c : Label) : ℕ → Finset ℕ → Finset ℕ → Point → ZMod 2
  | 0, _, L, x => if c x ∈ L then 1 else 0
  | k+1, D, L, x => if c x ∈ L then
        ∑ i ∈ D, paths c k (D.erase i) (L.erase (c x)) (inc x i)
      else 0

lemma twice (a : ZMod 2) : a+a=0 := by
  rw [← two_mul, show (2:ZMod 2)=0 by decide,zero_mul]

lemma off (D : Finset ℕ) (F : ℕ → ℕ → ZMod 2) (sym : ∀ i j, F i j=F j i) :
    ∑ i ∈ D, ∑ j ∈ D.erase i, F i j = 0 := by
  have row (i : ℕ) : ∑ j ∈ D.erase i, F i j =
      (∑ j ∈ D, if i<j then F i j else 0) + ∑ j ∈ D, if j < i then F i j else 0 := by
    rw [← sum_add_distrib,show D.erase i = D.filter (fun j => j ≠ i) by ext; simp [and_comm],
      sum_filter]
    apply sum_congr rfl
    intro j _
    split_ifs <;> try omega
    all_goals simp
  simp_rw [row]
  rw [sum_add_distrib,sum_comm]
  conv_lhs =>
    lhs
    arg 2
    ext j
    arg 2
    ext i
    rw [sym i j]
  exact twice _

lemma boundary (c : Label) (k : ℕ) (D L T : Finset ℕ) (x : Point)
    (dc : D.card=k+1) (lc : L.card=k+1) (lt : L ⊆ T)
    (ok : ∀ y, x ≤ y → c y ∈ T) :
    (∑ b ∈ T \ L, paths c (k+1) D (insert b L) x) =
    ∑ i ∈ D, (paths c k (D.erase i) L (inc x i) + paths c k (D.erase i) L x) := by
  induction k generalizing D L x with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp dc
    obtain ⟨j,rfl⟩ := card_eq_one.mp lc
    have cx := ok x le_rfl
    have cy := ok _ (inc_le x i)
    by_cases h : c x=j
    · have f (b : ℕ) (hb : b ∈ T \ {j}) :
          paths c 1 {i} (insert b {j}) x = if c (inc x i)=b then 1 else 0 := by
        have ne : b ≠ j := by simpa using (mem_sdiff.mp hb).2
        rw [paths,if_pos (by simp [h]),sum_singleton,h,erase_insert_of_ne ne]
        simp [paths]
      rw [sum_congr rfl f]
      by_cases a : c (inc x i)=j <;> simp [paths,h,a,cy,twice]
    · rw [sum_eq_single (c x)]
      · simp [paths,h]
      · intro b _ ne
        simp [paths,h,Ne.symm ne]
      · simp [cx,h]
  | succ k ih =>
    have cx := ok x le_rfl
    by_cases h : c x ∈ L
    · let A := L.erase (c x)
      have al : A.card=k+1 := by simp [A,card_erase_of_mem h,lc]
      have at' : A ⊆ T := (erase_subset _ _).trans lt
      have parts : T \ A = insert (c x) (T \ L) := by
        ext b
        by_cases p : b=c x
        · simp [p,A,cx]
        simp [A,p]
      have first (b : ℕ) (hb : b ∈ T \ L) :
          paths c (k+2) D (insert b L) x =
          ∑ i ∈ D, paths c (k+1) (D.erase i) (insert b A) (inc x i) := by
        have ne : c x ≠ b := by exact fun e => (mem_sdiff.mp hb).2 (e ▸ h)
        rw [paths,if_pos (mem_insert_of_mem h),erase_insert_of_ne (Ne.symm ne)]
      have mid (i : ℕ) (hi : i ∈ D) :
          ∑ b ∈ T \ L, paths c (k+1) (D.erase i) (insert b A) (inc x i) =
            paths c (k+1) (D.erase i) L (inc x i) +
            (∑ j ∈ D.erase i, (paths c k ((D.erase i).erase j) A (inc (inc x i) j) +
              paths c k ((D.erase i).erase j) A (inc x i))) := by
        have q := ih (D.erase i) A (inc x i) (by simp [card_erase_of_mem hi,dc]) al at'
          (fun y hy => ok y ((inc_le x i).trans hy))
        rw [parts,sum_insert (by simp [h]),show insert (c x) A=L from insert_erase h] at q
        rw [← q,← add_assoc,twice,zero_add]
      rw [sum_congr rfl first,sum_comm,sum_congr rfl mid,sum_add_distrib,sum_add_distrib]
      apply congrArg (_+·)
      simp_rw [sum_add_distrib]
      have a := off D (fun i j => paths c k ((D.erase i).erase j) A (inc (inc x i) j))
        (fun i j => by rw [erase_right_comm,commute])
      rw [a,zero_add]
      -- reverse the ordered pairs i,j
      have rev (F : ℕ → ℕ → ZMod 2) :
          (∑ i ∈ D, ∑ j ∈ D.erase i, F i j) = ∑ j ∈ D, ∑ i ∈ D.erase j, F i j := by
        simp_rw [show ∀ i, D.erase i = D.filter (fun j => j ≠ i) by intro i;ext;simp [and_comm],
          sum_filter]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by split_ifs <;> first | rfl | omega
      rw [rev]
      apply sum_congr rfl
      intro i _
      rw [paths,if_pos h]
      exact sum_congr rfl fun j _ => by rw [erase_right_comm]
    · rw [sum_eq_single (c x)]
      · rw [paths,if_pos (mem_insert_self _ _),erase_insert h]
        apply sum_congr rfl
        intro i _
        rw [show paths c (k+1) (D.erase i) L x = 0 from by rw [paths,if_neg h],add_zero]
      · intro b _ ne
        simp only [paths,mem_insert,Ne.symm ne,h,or_self,if_false]
      · simp [cx,h]

lemma witness (c : Label) (k : ℕ) (D L : Finset ℕ) (x : Point)
    (lc : L.card=k+1) (ne : paths c k D L x ≠ 0) :
    ∀ b ∈ L, ∃ y : Point, x ≤ y ∧ (∀ j, y j ≤ x j + if j ∈ D then 1 else 0) ∧ c y=b := by
  induction k generalizing D L x with
  | zero =>
    obtain ⟨i,rfl⟩ := card_eq_one.mp lc
    have ci : c x=i := by by_contra a; simp [paths,a] at ne
    intro b hb
    exact ⟨x,le_rfl,fun _ => Nat.le_add_right _ _,ci.trans (mem_singleton.mp hb).symm⟩
  | succ k ih =>
    rw [paths] at ne
    split at ne
    next h =>
      obtain ⟨i,hi,q⟩ := exists_ne_zero_of_sum_ne_zero ne
      intro b hb
      by_cases bx : b=c x
      · exact ⟨x,le_rfl,fun _ => Nat.le_add_right _ _,bx.symm⟩
      obtain ⟨y,u,v,w⟩ := ih _ _ _ (by simp [card_erase_of_mem h,lc]) q b (mem_erase.mpr ⟨bx,hb⟩)
      refine ⟨y,(inc_le x i).trans u,?_,w⟩
      intro j
      have z := v j
      by_cases p : j=i
      · simpa [inc,p,hi] using z
      simpa [inc,p] using z
    contradiction

def box (N : ℕ) (D : Finset ℕ) : Finset Point :=
  univ.image (fun p : D → Fin N => fun i => if h : i ∈ D then (p ⟨i,h⟩).val else N)

lemma box_iff (N : ℕ) (D : Finset ℕ) (x : Point) :
    x ∈ box N D ↔ ∀ i, if i ∈ D then x i<N else x i=N := by
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := mem_image.mp h
    intro i
    by_cases hi : i ∈ D <;> simp [hi]
  intro h
  let p : D → Fin N := fun i => ⟨x i,by simpa [i.property] using h i⟩
  refine mem_image.mpr ⟨p,mem_univ _,?_⟩
  funext i
  by_cases hi : i ∈ D
  · simp [hi,p]
  simpa [hi] using (show N=x i from (by simpa [hi] using h i : x i=N).symm)

def put (x : Point) (i a : ℕ) : Point := Function.update x i a

lemma separate (N : ℕ) (D : Finset ℕ) (i : ℕ) (hi : i ∈ D) (f : Point → ZMod 2) :
    ∑ x ∈ box N D, f x = ∑ x ∈ box N (D.erase i), ∑ v ∈ range N, f (put x i v) := by
  symm
  rw [← sum_product']
  refine sum_bij' (fun p _ => put p.1 i p.2) (fun x _ => (put x i N,x i)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    refine (box_iff ..).mpr fun j => ?_
    by_cases ji : j=i
    · simp [ji,put,hi,mem_range.mp b]
    simpa [ji,put] using (box_iff ..).mp a j
  · intro x hx
    have a := (box_iff ..).mp hx
    refine mem_product.mpr ⟨(box_iff ..).mpr fun j => ?_,mem_range.mpr (by simpa [hi] using a i)⟩
    by_cases ji : j=i
    · simp [ji,put]
    simpa [ji,put] using a j
  · rintro ⟨x,b⟩ hx
    have u := (box_iff ..).mp (mem_product.mp hx).1 i
    simp only [notMem_erase,if_false] at u
    simp [put,← u]
  · intro x _
    simp [put]
  · exact fun _ _ => rfl

lemma sweep (N : ℕ) (D : Finset ℕ) (i : ℕ) (hi : i ∈ D) (f : Point → ZMod 2) :
    ∑ x ∈ box N D, (f (inc x i)+f x) =
      ∑ x ∈ box N (D.erase i), (f x+f (put x i 0)) := by
  rw [separate N D i hi]
  apply sum_congr rfl
  intro x hx
  have u : x i=N := by simpa using (box_iff ..).mp hx i
  have p (v : ℕ) : inc (put x i v) i = put x i (v+1) := by
    funext j
    by_cases ji : j=i <;> simp [inc,put,ji]
  have q : put x i N = x := by rw [← u]; simp [put]
  simp_rw [p]
  have a := sum_range_sub (fun v => f (put x i v)) N
  simpa only [q,sub_eq_add_neg,ZMod.neg_eq_self_mod_two] using a

lemma absent (c : Label) (k : ℕ) (D L : Finset ℕ) (x : Point)
    (lc : L.card=k+1) (b : ℕ) (hb : b ∈ L) (i : ℕ) (hi : i ∉ D)
    (hide : ∀ y : Point, y i=x i → c y ≠ b) : paths c k D L x=0 := by
  by_contra h
  obtain ⟨y,a,p,r⟩ := witness c k D L x lc h b hb
  exact hide y (le_antisymm (by simpa [hi] using p i) (a i)) r

lemma parity (N : ℕ) (c : Label) (n : ℕ)
    (bot : ∀ x : Point, ∀ j<n, x j=0 → c x≠j)
    (top : ∀ x : Point, ∀ j≤n, N≤x j → c x≤j) :
    ∑ x ∈ box N (range n), paths c n (range n) (range (n+1)) x = 1 := by
  induction n with
  | zero =>
    have a : box N (range 0) = {fun _ => N} := by
      ext x
      simp [box_iff,funext_iff]
    rw [a,sum_singleton,paths,if_pos (mem_range.mpr (Nat.lt_succ_of_le (top _ 0 le_rfl le_rfl)))]
  | succ n ih =>
    let D := range (n+1)
    let T := range (n+2)
    have dc : D.card=n+1 := card_range _
    have nd : n ∈ D := mem_range.mpr (by omega)
    let f := fun i => paths c n (D.erase i) D
    have xstep (x : Point) (hx : x ∈ box N D) :
        paths c (n+1) D T x = ∑ i ∈ D, (f i (inc x i)+f i x) := by
      have a : x (n+1)=N := by simpa [D] using (box_iff ..).mp hx (n+1)
      have ok : ∀ y : Point, x≤y → c y ∈ T := by
        intro y hy
        exact mem_range.mpr (Nat.lt_succ_of_le (top y (n+1) le_rfl (a ▸ hy (n+1))))
      have eq := boundary c n D D T x dc dc (range_mono (Nat.le_succ _)) ok
      have u : T \ D = {n+1} := by ext k; simp [T,D]; omega
      rwa [u,sum_singleton,show insert (n+1) D=T from range_add_one.symm] at eq
    change ∑ x ∈ box N D, paths c (n+1) D T x = 1
    rw [sum_congr rfl xstep,sum_comm]
    have faces (i : ℕ) (hi : i ∈ D) :
        (∑ x ∈ box N D, (f i (inc x i)+f i x)) = ∑ x ∈ box N (D.erase i), f i x := by
      rw [sweep N D i hi (f i)]
      apply sum_congr rfl
      intro x _
      have b : f i (put x i 0)=0 := absent c n _ _ _ dc i hi i (notMem_erase _ _)
        (fun y hy => bot y i (mem_range.mp hi) (by simpa [put] using hy))
      rw [b,add_zero]
    rw [sum_congr rfl faces,sum_eq_single_of_mem n nd]
    · have eq : D.erase n=range n := by
        simp [D,range_add_one]
      unfold f
      rw [eq]
      exact ih (fun x j h => bot x j (by omega)) (fun x j h => top x j (by omega))
    intro i hi ne
    have il : i<n := by have := mem_range.mp hi; omega
    apply sum_eq_zero
    intro x hx
    have a : x i=N := by simpa using (box_iff ..).mp hx i
    exact absent c n _ _ _ dc n nd i (notMem_erase _ _) (fun y hy =>
      ne_of_lt (lt_of_le_of_lt (top y i (mem_range.mp hi).le (hy.trans a).ge) il))

end
end RankLattice
theorem condorcet_rank_grid_label (N n : ℕ) (c : (ℕ → ℕ) → ℕ)
    (bot : ∀ x, ∀ j<n, x j=0 → c x≠j)
    (top : ∀ x, ∀ j≤n, N≤x j → c x≤j) :
    ∃ x : ℕ → ℕ, (∀ i<n, x i<N) ∧
      ∀ j≤n, ∃ y : ℕ → ℕ, (∀ i<n, x i≤y i ∧ y i≤x i+1) ∧ c y=j := by
  have p := RankLattice.parity N c n bot top
  obtain ⟨x,hx,h⟩ := exists_ne_zero_of_sum_ne_zero (p.trans_ne one_ne_zero)
  refine ⟨x,fun i hi => ?_,?_⟩
  · simpa [hi] using (RankLattice.box_iff ..).mp hx i
  intro j hj
  obtain ⟨y,a,b,r⟩ := RankLattice.witness c n _ _ x (card_range _) h j (mem_range.mpr (by omega))
  exact ⟨y,fun i hi => ⟨a i,by simpa [hi] using b i⟩,r⟩
open Finset Filter Topology
namespace RankZero
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
abbrev R (n : ℕ) := Fin n → ℝ
def cube (n : ℕ) := Set.Icc (0 : R n) (fun _ => (1:ℝ))
def liftPt {n : ℕ} (N : ℕ) (x : ℕ → ℕ) : R n :=
  fun i => (min (x i) (N+1) : ℕ) / ((N:ℝ)+1)
lemma lift_mem {n : ℕ} (N : ℕ) (x : ℕ → ℕ) : liftPt N x ∈ cube n := by
  constructor
  · intro i
    change (0:ℝ) ≤ _
    unfold liftPt
    positivity
  · intro i
    unfold liftPt
    apply (div_le_iff₀ (by positivity : 0<(N:ℝ)+1)).mpr
    rw [one_mul]
    exact_mod_cast min_le_right _ _

variable {n : ℕ} {F : R n → R n}

lemma cell (bot : ∀ u ∈ cube n, ∀ i, u i=0 → 0≤F u i)
    (top : ∀ u ∈ cube n, ∀ i, u i=1 → F u i≤0) (N : ℕ) :
    ∃ a : ℕ → R n, (∀ j, a j ∈ cube n) ∧
      (∀ j i, a j i ≤ a n i+1/((N:ℝ)+1) ∧ a n i ≤ a j i+1/((N:ℝ)+1)) ∧
      ∀ i : Fin n, F (a i) i ≤ 0 ∧ 0 ≤ F (a n) i := by
  let ok := fun (x : ℕ → ℕ) (j : ℕ) => ∀ h : j<n,
    N+1 ≤ x j ∨ F (liftPt N x) ⟨j,h⟩ < 0
  have has (x : ℕ → ℕ) : ∃ j, ok x j := ⟨n,fun h => (lt_irrefl n h).elim⟩
  let c := fun x => Nat.find (has x)
  have low (x : ℕ → ℕ) (j : ℕ) (h : j<n) (z : x j=0) : c x≠j := by
    intro e
    have q : ok x j := e ▸ (show ok x (c x) from Nat.find_spec (has x))
    rcases q h with p|p
    · omega
    exact (bot _ (lift_mem N x) ⟨j,h⟩ (by simp [liftPt,z])).not_gt p
  have high (x : ℕ → ℕ) (j : ℕ) (_ : j≤n) (h : N+1≤x j) : c x≤j :=
    Nat.find_min' (has x) (fun _ => Or.inl h)
  obtain ⟨x,hx,g⟩ := condorcet_rank_grid_label (N+1) n c low high
  have all (j : ℕ) : ∃ y : ℕ → ℕ, (∀ i<n, x i≤y i ∧ y i≤x i+1) ∧ c y=min j n :=
    g _ (min_le_right _ _)
  choose y hy col using all
  refine ⟨fun j => liftPt N (y j),fun _ => lift_mem N _,?_,?_⟩
  · have aux (j k : ℕ) (i : Fin n) : liftPt N (y j) i ≤ liftPt N (y k) i+1/((N:ℝ)+1) := by
      have a := hy j i i.isLt
      have b := hy k i i.isLt
      unfold liftPt
      rw [← add_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (show min (y j i) (N+1) ≤ min (y k i) (N+1)+1 by omega)
    exact fun j i => ⟨aux j n i,aux n j i⟩
  intro i
  constructor
  · have cc : c (y i) = i := (col i).trans (min_eq_left i.isLt.le)
    have q : ok (y i) i := (congrArg (ok (y i)) cc).mp (Nat.find_spec (has _))
    rcases q i.isLt with a|a
    · apply top _ (lift_mem N _)
      unfold liftPt
      rw [min_eq_right a]
      push_cast
      exact div_self (by positivity)
    exact a.le
  have cc : c (y n) = n := (col n).trans (min_self n)
  by_contra! bad
  have r : c (y n) ≤ i := Nat.find_min' (has _) (fun _ => Or.inr bad)
  omega

end
end RankZero
open RankZero

theorem condorcet_rank_cube_zero (n : ℕ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (cont : Continuous F)
    (bot : ∀ u ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => 1), ∀ i, u i=0 → 0≤F u i)
    (top : ∀ u ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => 1), ∀ i, u i=1 → F u i≤0) :
    ∃ u ∈ Set.Icc (0 : Fin n → ℝ) (fun _ => 1), F u=0 := by
  choose a mem near signs using (RankZero.cell bot top)
  have cp : IsCompact (cube n) := isCompact_Icc
  obtain ⟨x,hx,σ,ms,lim⟩ := cp.tendsto_subseq (fun N => mem N n)
  have lim' (j : ℕ) : Tendsto (fun k => a (σ k) j) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have e : Tendsto (fun k => (1:ℝ)/((σ k:ℝ)+1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp ms.tendsto_atTop
    have t := tendsto_pi_nhds.mp lim i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun k => a (σ k) n i-1/((σ k:ℝ)+1)) atTop (𝓝 (x i)) by
        simpa using t.sub e)
      (show Tendsto (fun k => a (σ k) n i+1/((σ k:ℝ)+1)) atTop (𝓝 (x i)) by
        simpa using t.add e)
    · exact fun k => sub_le_iff_le_add.mpr (near (σ k) j i).2
    exact fun k => (near (σ k) j i).1
  refine ⟨x,hx,?_⟩
  funext i
  have t (j : ℕ) := tendsto_pi_nhds.mp ((cont.tendsto x).comp (lim' j)) i
  exact le_antisymm (le_of_tendsto (t i) (Eventually.of_forall fun k => (signs (σ k) i).1))
    (ge_of_tendsto (t n) (Eventually.of_forall fun k => (signs (σ k) i).2))
