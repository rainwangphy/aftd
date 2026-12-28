import AFTD.Prelude

/-!
# op_3013_batch_cluster_obstruction

Topic: automata   Node: ed69c4effac1

Provenance: helper lemma. OP-3013, arXiv:2612.05989 §§4–5. Toward op_3013_late_marker_cover. IN-3245, experiments 87407, 87408, 87409 and 87415 after correcting the sign of the exit correction in 87404. Timing limitation of the backward criterion in op_3013_reverse_batches. Different exit corrections may have different grids.

Take a finite family of reverse grids with block widths at most W≤L/2, arbitrary offsets, and total fee at most JL, counting each exit correction separately. Assume e≥2L+6J(2^(3J)+W)+W. There is a final age h in [3L,4L) and a common list of at most 6J·2^(3J) gaps, each shorter than 2L, forcing all compatible reverse tests to reach the left edge, starting with lag e−1−u for any u below their own width. This concerns the batch selection algorithm on local pulse lists.
-/

namespace GateWidth.Trains
open Finset
open scoped Classical
set_option maxHeartbeats 2000000

/-- One grid at one fixed exit correction. Block j counts from the right.
It can be the first reverse block if the final pulse has age a+jB. -/
structure Grid where
  B : ℕ
  K : ℕ
  a : ℕ
  m : ℕ → ℕ
  bp : 0 < B
  live : ∀ j, j < K → 0 < m j

namespace Grid
variable (G : Grid)

def fee := ∑ j ∈ range G.K, G.m j
def age (j : ℕ) := G.a+j*G.B
def atAge (h : ℕ) := (h-G.a)/G.B
def charge (j : ℕ) := if j < G.K then G.m j else 0
def activeAt (h : ℕ) := ∃ j < G.K, G.age j=h

/-- A sufficient test for failure of the reverse search. Gaps give
numbers of misses between successive pulses in reverse order. At depth
j and lag δ the current pulse is δ letters after the grid point.
The count c tracks pulses passed inside a cluster. Every gap must
leave another pulse at or after the grid point until the grid ends.
A positive gap is used only at the end of a complete batch. -/
def fails : List ℕ → ℕ → ℕ → ℕ → Prop
  | [], j, _, _ => G.K ≤ j
  | g::gs, j, δ, c => G.K ≤ j ∨
      g < δ ∧ (if g=0 then fails gs j (δ-1) (c+1)
        else G.m j ∣ c+1 ∧ fails gs (j+g/G.B) (δ-(1+g%G.B)) 0)

lemma endGrid {j : ℕ} (h : G.K ≤ j) (l : List ℕ) (δ c : ℕ) : G.fails l j δ c := by
  cases l <;> simp [fails,h]

lemma zeroes {δ p j c : ℕ} {l : List ℕ} (h : p ≤ δ)
    (next : G.fails l j (δ-p) (c+p)) : G.fails (List.replicate p 0 ++ l) j δ c := by
  induction p generalizing c δ with
  | zero => simpa using next
  | succ p ih =>
    rw [List.replicate_succ,List.cons_append,fails]
    refine Or.inr ⟨by omega,?_⟩
    rw [if_pos rfl]
    apply ih (δ:=δ-1) (c:=c+1) (by omega)
    rw [show δ-1-p=δ-(p+1) by omega,show c+1+p=c+(p+1) by omega]
    exact next

lemma size : G.K ≤ G.fee := by
  have : ∑ _ ∈ range G.K, 1 ≤ ∑ j ∈ range G.K, G.m j :=
    sum_le_sum (fun j h => G.live _ (mem_range.mp h))
  simpa [fee] using this

lemma loc (j : ℕ) : G.atAge (G.age j)=j := by
  simp [atAge,age,G.bp]

lemma upper (t : ℕ) {b : ℕ} (hb : 0 < b) : t < b*(t/b+1) := by
  have := Nat.mod_add_div t b
  have := Nat.mod_lt t hb
  rw [Nat.mul_add,Nat.mul_one]
  omega

lemma stepAvg (a L : ℕ) :
    ∑ t ∈ Ico L (2*L), G.charge (a+t/G.B) ≤ G.B*G.fee := by
  have expand (i : ℕ) : G.charge i = ∑ j ∈ range G.K, if i=j then G.m j else 0 := by
    simp [charge]
  simp_rw [expand]
  rw [sum_comm,fee,mul_sum]
  apply sum_le_sum
  intro j _
  rw [← sum_filter,sum_const,smul_eq_mul]
  apply Nat.mul_le_mul_right
  let I := Ico ((j-a)*G.B) ((j-a)*G.B+G.B)
  have sub : ((Ico L (2*L)).filter fun t => a+t/G.B=j) ⊆ I := by
    intro t ht
    have eq := (mem_filter.mp ht).2
    have lo := Nat.div_mul_le_self t G.B
    have hi := upper t G.bp
    unfold I
    rw [show j-a=t/G.B by rw [←eq,Nat.add_sub_cancel_left],mem_Ico]
    rw [Nat.mul_comm G.B, Nat.succ_mul] at hi
    omega
  exact (card_le_card sub).trans (by simp [I])

lemma initSum (L : ℕ) :
    ∑ t ∈ Ico (3*L) (4*L), (if G.activeAt t then G.charge (G.atAge t) else 0)
      ≤ G.fee := by
  let I := (Ico (3*L) (4*L)).filter fun t => G.activeAt t
  rw [← sum_filter]
  have sub : I ⊆ (range G.K).image G.age := by
    intro t ht
    obtain ⟨j,hj,eq⟩ := (mem_filter.mp ht).2
    exact mem_image.mpr ⟨j,mem_range.mpr hj,eq⟩
  apply (sum_le_sum_of_subset sub (f:=fun i => G.charge (G.atAge i))).trans
  have inj : Function.Injective G.age := Function.LeftInverse.injective G.loc
  rw [sum_image inj.injOn]
  exact sum_le_sum (fun j hj => by rw [G.loc,charge,if_pos (mem_range.mp hj)])

lemma initSize {L : ℕ} (fit : 2*G.B ≤ L) :
    ∑ t ∈ Ico (3*L) (4*L), (if G.activeAt t then G.B*G.fee else 0)
      ≤ 2*L*G.fee := by
  let I := (Ico (3*L) (4*L)).filter fun t => G.activeAt t
  let lo := (3*L-G.a)/G.B
  have sub : I ⊆ (Ico lo (lo+L/G.B+2)).image G.age := by
    intro t ht
    obtain ⟨h,j,hj,eq⟩ := mem_filter.mp ht
    obtain ⟨l,u⟩ := mem_Ico.mp h
    refine mem_image.mpr ⟨j,mem_Ico.mpr ⟨?_,?_⟩,eq⟩
    · have v := Nat.div_le_div_right (c:=G.B) (show 3*L-G.a ≤ t-G.a by omega)
      exact v.trans (by rw [← eq]; exact (G.loc j).le)
    have near := upper (3*L-G.a) G.bp
    have above := upper L G.bp
    by_contra! bad
    have le := Nat.mul_le_mul_right G.B bad
    rw [Nat.add_mul,Nat.add_mul] at le
    rw [Nat.mul_comm G.B,Nat.succ_mul ((3*L-G.a)/G.B) G.B] at near
    rw [Nat.mul_comm G.B,Nat.succ_mul (L/G.B) G.B] at above
    unfold lo at le
    unfold age at eq
    omega
  have b := (card_le_card sub).trans card_image_le
  rw [Nat.card_Ico, Nat.add_assoc lo, Nat.add_sub_cancel_left] at b
  have m := Nat.mul_le_mul_right G.B b
  rw [Nat.add_mul] at m
  have := Nat.div_mul_le_self L G.B
  rw [←sum_filter,sum_const,smul_eq_mul,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by change I.card*G.B ≤ 2*L; omega)
end Grid


variable {ι : Type} {F : Finset ι} {G : ι → Grid} {L J W : ℕ}

lemma avg {a cap : ℕ} (pos : 0 < L) (cost : ℕ → ℕ)
    (low : ∑ h ∈ Ico a (a+L), cost h ≤ L*cap) :
    ∃ h ∈ Ico a (a+L), cost h ≤ cap := by
  by_contra! bad
  have h : ∑ _ ∈ Ico a (a+L), (cap+1) ≤ L*cap :=
    (sum_le_sum (fun j hj => show cap+1 ≤ cost j from bad j hj)).trans low
  rw [sum_const,Nat.card_Ico,smul_eq_mul,Nat.add_sub_cancel_left,Nat.mul_succ] at h
  omega

noncomputable def enabled (F : Finset ι) (G : ι → Grid) (h : ℕ) :=
    F.filter fun i => (G i).activeAt h

def loadAt (F : Finset ι) (G : ι → Grid) (a : ι → ℕ) :=
    ∑ i ∈ F, (G i).charge (a i)

def total (F : Finset ι) (G : ι → Grid) :=
    ∑ i ∈ F, (G i).B*(G i).fee

lemma initial (pos : 0 < L) (bound : ∀ i ∈ F, 2*(G i).B ≤ L)
    (budget : ∑ i ∈ F, (G i).fee ≤ L*J) :
    ∃ h ∈ Ico (3*L) (4*L),
      loadAt (enabled F G h) G (fun i => (G i).atAge h) ≤ 3*J ∧
      total (enabled F G h) G ≤ L*(3*J) := by
  let c (h : ℕ) := loadAt (enabled F G h) G (fun i => (G i).atAge h)
  let d (h : ℕ) := total (enabled F G h) G
  have csum : ∑ h ∈ Ico (3*L) (4*L), c h ≤ L*J := by
    simp only [c,loadAt,enabled,sum_filter]
    rw [sum_comm]
    exact (sum_le_sum fun i _ => (G i).initSum L).trans budget
  have dsum : ∑ h ∈ Ico (3*L) (4*L), d h ≤ 2*L*(L*J) := by
    simp only [d,total,enabled,sum_filter]
    rw [sum_comm]
    apply le_trans _ (Nat.mul_le_mul_left _ budget)
    rw [mul_sum]
    exact sum_le_sum fun i hi => (G i).initSize (bound i hi)
  have co : ∑ h ∈ Ico (3*L) (3*L+L), (L*c h+d h) ≤ L*(L*(3*J)) := by
    rw [show 3*L+L=4*L by omega,sum_add_distrib,←mul_sum]
    exact (Nat.add_le_add (Nat.mul_le_mul_left L csum) dsum).trans (by exact le_of_eq (by ring))
  obtain ⟨h,r,s⟩ := avg pos (fun h => L*c h+d h) co
  rw [show 3*L+L=4*L by omega] at r
  exact ⟨h,r,(Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.le_add_right _ _) s) pos),
    Nat.le_trans (Nat.le_add_left _ _) s⟩

lemma move (pos : 0 < L) (budget : total F G ≤ L*(3*J)) (a : ι → ℕ) :
    ∃ g ∈ Ico L (2*L), loadAt F G (fun i => a i+g/(G i).B) ≤ 3*J := by
  rw [show 2*L=L+L by omega]
  apply avg pos
  unfold loadAt
  rw [sum_comm,show L+L=2*L by omega]
  exact (sum_le_sum fun i _ => (G i).stepAvg (a i) L).trans budget

lemma sync (a : ι → ℕ) (weight : loadAt F G a ≤ 3*J) :
    ∃ u, 0 < u ∧ u ≤ 2^(3*J) ∧
      ∀ i ∈ F, a i < (G i).K → (G i).m (a i) ∣ u := by
  let P i := max 1 ((G i).charge (a i))
  refine ⟨∏ i ∈ F, P i,prod_pos (fun i _ => Nat.lt_of_lt_of_le (by omega : 0 < 1)
    (le_max_left _ _)),?_,?_⟩
  · have key (z : ℕ) : max 1 z ≤ 2^z := by
      have h := Nat.lt_two_pow_self (n:=z)
      omega
    have b : ∏ i ∈ F, P i ≤ ∏ i ∈ F, (2:ℕ)^((G i).charge (a i)) :=
      prod_le_prod' fun i _ => key _
    rw [prod_pow_eq_pow_sum] at b
    exact b.trans (Nat.pow_le_pow_right (by decide) weight)
  intro i hi h
  have v := dvd_prod_of_mem P hi
  simpa [P,Grid.charge,h,max_eq_right (show 1 ≤ (G i).m (a i) from (G i).live _ h)] using v


lemma spend (G : Grid) (fit : G.B ≤ W) (wsmall : 2*W ≤ L)
    {j g k : ℕ} (l : L ≤ g)
    (prev : 2*((G.K-j)*G.B) ≤ (k+1)*L) :
    2*((G.K-(j+g/G.B))*G.B) ≤ k*L := by
  by_cases more : j+g/G.B ≤ G.K
  · have keep := Nat.mod_add_div g G.B
    rw [Nat.mul_comm G.B] at keep
    have := Nat.mod_lt g G.bp
    have h : (G.K-j)*G.B = (G.K-(j+g/G.B))*G.B+g/G.B*G.B := by
      rw [← Nat.add_mul,show G.K-(j+g/G.B)+g/G.B=G.K-j by have h0 := Nat.zero_le (g/G.B); omega]
    rw [Nat.succ_mul k L] at prev
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : G.K ≤ j+g/G.B)]
  simp

lemma cluster (G : Grid) (fit : G.B ≤ W)
    {j u g δ T : ℕ} {rest : List ℕ} (up : 0 < u) (hi : u ≤ T)
    (gs : 0 < g) (gh : g < 2*L)
    (lag : 2*L+(T+W) ≤ δ)
    (div : j < G.K → G.m j ∣ u)
    (later : ∀ d, δ ≤ d+(T+W) → G.fails rest (j+g/G.B) d 0) :
    G.fails (List.replicate (u-1) 0 ++ g::rest) j δ 0 := by
  apply G.zeroes (by omega)
  rw [Grid.fails]
  by_cases done : G.K ≤ j
  · exact Or.inl done
  refine Or.inr ⟨by omega,?_⟩
  rw [if_neg gs.ne',zero_add,Nat.sub_add_cancel up]
  have := Nat.mod_lt g G.bp
  exact ⟨div (by omega),later _ (by omega)⟩

lemma train (pos : 0 < L) (wsmall : 2*W ≤ L) (fit : ∀ i ∈ F, (G i).B ≤ W)
    (budget : total F G ≤ L*(3*J)) (k : ℕ) (a : ι → ℕ)
    (weight : loadAt F G a ≤ 3*J)
    (room : ∀ i ∈ F, 2*(((G i).K-a i)*(G i).B) ≤ k*L) :
    ∃ l : List ℕ, (∀ g ∈ l, g < 2*L) ∧ l.length ≤ k*2^(3*J) ∧
      ∀ i ∈ F, ∀ δ, 2*L+k*(2^(3*J)+W) ≤ δ → (G i).fails l (a i) δ 0 := by
  induction k generalizing a with
  | zero =>
    refine ⟨[],by simp,by simp,?_⟩
    intro i hi δ _
    have h := room i hi
    have hb := (G i).bp
    change (G i).K ≤ a i
    by_contra! bad
    have := Nat.mul_pos (Nat.sub_pos_of_lt bad) hb
    rw [Nat.zero_mul] at h
    omega
  | succ k ih =>
    obtain ⟨u,up,hi,div⟩ := sync a weight
    obtain ⟨g,hg,wt⟩ := move pos budget a
    obtain ⟨lo,gh⟩ := mem_Ico.mp hg
    obtain ⟨rest,small,len,go⟩ := ih _ wt
      (fun i h => spend _ (fit i h) wsmall lo (room i h))
    refine ⟨List.replicate (u-1) 0 ++ g::rest,?_,?_,?_⟩
    · intro b hb
      rcases List.mem_append.mp hb with h|h
      · have := (List.mem_replicate.mp h).2
        omega
      rcases List.mem_cons.mp h with h|h
      · omega
      exact small _ h
    · rw [List.length_append,List.length_replicate,List.length_cons,Nat.succ_mul]
      omega
    intro i h δ lag
    rw [Nat.succ_mul k (2^(3*J)+W)] at lag
    apply cluster _ (fit i h) up hi (by omega) gh (by omega) (div i h)
    exact fun d hd => go i h d (by omega)
end GateWidth.Trains

open GateWidth.Trains Finset in

theorem op_3013_batch_cluster_obstruction {ι : Type} (F : Finset ι) (G : ι → Grid)
    (e L J W : ℕ) (pos : 0 < L) (wsmall : 2*W ≤ L) (fit : ∀ i ∈ F, (G i).B ≤ W)
    (budget : ∑ i ∈ F, (G i).fee ≤ L*J)
    (big : 2*L+6*J*(2^(3*J)+W)+W ≤ e) :
    ∃ h ∈ Ico (3*L) (4*L), ∃ l : List ℕ, (∀ g ∈ l, g < 2*L) ∧
      l.length ≤ 6*J*2^(3*J) ∧
      ∀ i ∈ F, ∀ j < (G i).K, (G i).age j=h →
        ∀ u < (G i).B, (G i).fails l j (e-1-u) 0 := by
  classical
  obtain ⟨h,hb,wt,tot⟩ := initial pos (fun i hi => (Nat.mul_le_mul_left 2 (fit i hi)).trans wsmall) budget
  have room : ∀ i ∈ enabled F G h,
      2*(((G i).K-(G i).atAge h)*(G i).B) ≤ 6*J*L := by
    intro i hi
    have elt := single_le_sum
      (f:=fun i => (G i).B*(G i).fee) (fun _ _ => Nat.zero_le _) hi
    have left := Nat.mul_le_mul_right (G i).B (Nat.le_trans
      (Nat.sub_le (G i).K ((G i).atAge h)) (G i).size)
    rw [Nat.mul_comm ((G i).fee)] at left
    change ∑ i ∈ enabled F G h, (G i).B*(G i).fee ≤ L*(3*J) at tot
    have eq : 6*J*L=2*(L*(3*J)) := by ring
    rw [eq]
    exact Nat.mul_le_mul_left _ (left.trans (elt.trans tot))
  obtain ⟨l,a,b,go⟩ := train pos wsmall (fun i hi => fit _ (mem_filter.mp hi).1)
    tot _ _ wt room
  refine ⟨h,hb,l,a,b,?_⟩
  intro i hi j hj eq u ub
  have iw := fit i hi
  have run := go i (mem_filter.mpr ⟨hi,j,hj,eq⟩) (e-1-u) (by omega)
  rw [←eq,(G i).loc] at run
  exact run
