import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileProjectionDifferences
import AFTD.Kb.Tcs.ColoringProfileProjectionStep
import AFTD.Kb.Tcs.ColoringProfileRunningToNested

/-!
# coloring_profile_projection_kernel

Topic: information   Node: 4a2881918831

Provenance: helper lemma. OP-4256, IN-3473, toward coloring_profile_nested_shared_optimum and the ordered block test. The growth formula in arXiv:2612.27023 and the bounded-size regime of arXiv:2612.29650, Theorem 11. Extends the earlier three-row projection by squarefree subset convolution. See state/campaigns/color3473/Projection.md.

For a finite family F of rows at 0 < z < 1, take W satisfying the signed deletion recurrence and suppose Safe F z E. There are weights h(G,t), indexed by a base G and a set t of marked letters. They vanish at empty t, are nonnegative with nonnegative iterated deletion differences in G, and on {x} equal z times the deletion ratio at x. Write M(G,t) for zero if t contains a conflicting pair, otherwise (−z)^|t| times W of G with the neighborhoods of t deleted. For x outside s, M(G,s plus x) is minus the sum over t contained in s of h(G,t plus x) times M(G,s minus t). For pairwise disjoint G,D,O the sum over x in O and t contained in D of h(G,t plus x) divided by (1−z)^|t| is at most z|O|+E.
-/

namespace ColoringKernel
noncomputable section
open Finset ColoringDiff ColoringProjection ColoringScan
variable {n : ℕ} {s t : Finset (Fin n)} {a : Fin n} {f g h : SetFn n}

def conv (f g : SetFn n) (s : Finset (Fin n)) : ℝ :=
  ∑ t ∈ s.powerset, f t * g (s \ t)

def liftAt (a : Fin n) (f : SetFn n) : SetFn n := fun t => f (insert a t)

lemma step (ha : a ∉ s) (f g : SetFn n) :
    conv f g (insert a s) = conv f (liftAt a g) s + conv (liftAt a f) g s := by
  rw [conv, sum_powerset_insert ha]
  unfold conv liftAt
  congr 1
  · refine sum_congr rfl fun t ht => ?_
    have h := notMem_mono (mem_powerset.mp ht) ha
    have e : insert a s \ t = insert a (s \ t) := by
      ext i
      simp only [mem_insert,mem_sdiff]
      by_cases u : i = a
      · simp [u,h]
      · simp [u]
    rw [e]
  · refine sum_congr rfl fun t _ => ?_
    have e : insert a s \ insert a t = s \ t := by
      ext i
      simp only [mem_insert,mem_sdiff]
      by_cases u : i = a
      · simp [u,ha]
      · simp [u]
    rw [e]

lemma cComm (f g : SetFn n) : conv f g = conv g f := by
  ext s
  induction s using Finset.induction_on generalizing f g with
  | empty => simp [conv,mul_comm]
  | @insert a s ha ih =>
    rw [step ha,step ha,ih f,ih (liftAt a f),add_comm]

lemma cEq (s : Finset (Fin n)) {f g p q : SetFn n}
    (l : ∀ t ⊆ s, f t = p t) (r : ∀ t ⊆ s, g t = q t) : conv f g s = conv p q s := by
  refine sum_congr rfl fun t ht => ?_
  rw [l t (mem_powerset.mp ht), r (s \ t) sdiff_subset]

lemma cAssoc (f g h : SetFn n) : conv (conv f g) h = conv f (conv g h) := by
  ext s
  induction s using Finset.induction_on generalizing f g h with
  | empty => simp [conv, mul_assoc]
  | @insert a s ha ih =>
    rw [step ha,step ha]
    have e (p q r : SetFn n) : conv (liftAt a (conv p q)) r s =
        conv (conv p (liftAt a q)) r s + conv (conv (liftAt a p) q) r s := by
      unfold conv
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t ht => ?_
      rw [← add_mul]
      exact congrArg (· * r (s \ t)) (step (notMem_mono (mem_powerset.mp ht) ha) p q)
    rw [e,cComm f (liftAt a (conv g h)),e g h f,
      cComm (conv g (liftAt a h)) f, cComm (conv (liftAt a g) h) f,
      ih f g (liftAt a h), ih f (liftAt a g) h, ih (liftAt a f) g h,add_assoc]

lemma cCancel (hg : g ∅ ≠ 0) (eq : ∀ t ⊆ s, conv f g t = conv h g t) :
    f s = h s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have e := eq s (Subset.refl _)
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl _)
    have r : ∑ t ∈ s.powerset.erase s, f t * g (s \ t) =
        ∑ t ∈ s.powerset.erase s, h t * g (s \ t) := by
      refine sum_congr rfl fun t ht => ?_
      have st := mem_powerset.mp (mem_of_mem_erase ht)
      rw [ih t (Finset.ssubset_iff_subset_ne.mpr ⟨st,ne_of_mem_erase ht⟩)
        (fun u hu => eq u (hu.trans st))]
    unfold conv at e
    rw [← add_sum_erase _ _ hs, ← add_sum_erase _ (fun t => h t * g (s \ t)) hs,
      r,sdiff_self,add_left_inj] at e
    exact mul_right_cancel₀ hg e

lemma cExists (g : SetFn n) (hg : g ∅ ≠ 0) (h : SetFn n) : ∃ f, conv f g = h := by
  let L : SetFn n →ₗ[ℝ] SetFn n :=
    { toFun := fun f => conv f g
      map_add' := by
        intro u v
        ext s
        simp [conv,add_mul,sum_add_distrib]
      map_smul' := by
        intro c u
        ext s
        simp [conv,mul_sum,mul_assoc] }
  have hinj : Function.Injective L := by
    intro u v eq
    exact funext fun s => cCancel hg (fun t _ => congrFun eq t)
  exact (LinearMap.injective_iff_surjective.mp hinj) h

variable {F : Finset (Finset (Fin n))} {z : ℝ} {W : SetFn n} {G : Finset (Fin n)}

def clean (F : Finset (Finset (Fin n))) (s : Finset (Fin n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → y ∉ N F x

def moment (F : Finset (Finset (Fin n))) (z : ℝ) (W : SetFn n)
    (G : Finset (Fin n)) : SetFn n := by
  classical
  exact fun s => if clean F s then (-z)^s.card * W (G \ s.biUnion (N F)) else 0

def mask (R : Finset (Fin n)) (f : SetFn n) : SetFn n :=
  fun s => if Disjoint s R then f s else 0

lemma mask_mul (R : Finset (Fin n)) (f g : SetFn n) :
    conv (mask R f) (mask R g) = mask R (conv f g) := by
  ext s
  by_cases h : Disjoint s R
  · change _ = if Disjoint s R then _ else _
    rw [if_pos h]
    exact cEq s (fun t ht => if_pos (h.mono_left ht)) (fun t ht => if_pos (h.mono_left ht))
  change _ = if Disjoint s R then _ else _
  rw [if_neg h]
  refine sum_eq_zero fun t ht => ?_
  by_cases e : Disjoint t R
  · have g' : ¬Disjoint (s \ t) R := by
      intro d
      apply h
      refine disjoint_left.mpr fun x hx hy => ?_
      by_cases m : x ∈ t
      · exact disjoint_left.mp e m hy
      · exact disjoint_left.mp d (mem_sdiff.mpr ⟨hx,m⟩) hy
    simp [mask,g']
  · simp [mask,e]

lemma clean_ins (ha : a ∉ s) :
    clean F (insert a s) ↔ clean F s ∧ Disjoint s (N F a) := by
  constructor
  · intro h
    exact ⟨fun x hx y hy => h _ (mem_insert_of_mem hx) _ (mem_insert_of_mem hy),
      disjoint_left.mpr fun x hx => h a (mem_insert_self ..) x (mem_insert_of_mem hx)
        (ne_of_mem_of_not_mem hx ha).symm⟩
  · rintro ⟨h,e⟩ x hx y hy ne
    rcases mem_insert.mp hx with rfl|hx1 <;> rcases mem_insert.mp hy with rfl|hy1
    · exact (ne rfl).elim
    · exact disjoint_left.mp e hy1
    · exact fun m => disjoint_left.mp e hx1 (covNeighbor m)
    · exact h x hx1 y hy1 ne

@[simp] lemma moment_nil : moment F z W G ∅ = W G := by simp [moment,clean]

lemma moment_ins (ha : a ∉ s) :
    moment F z W G (insert a s) =
      -z * mask (N F a) (moment F z W (G \ N F a)) s := by
  classical
  have e : G \ ((N F a) ∪ s.biUnion (N F)) = (G \ N F a) \ s.biUnion (N F) := by
    ext i
    simp only [mem_sdiff,mem_union]
    tauto
  simp only [moment,mask,clean_ins ha,card_insert_of_notMem ha,biUnion_insert,e,pow_succ]
  split_ifs <;> first | ring1 | tauto

def kernel (F : Finset (Finset (Fin n))) (z : ℝ) (W : SetFn n)
    (K : Finset (Fin n) → Fin n → SetFn n) : Prop :=
  ∀ G x, conv (K G x) (moment F z W G) =
    fun t => z * mask (N F x) (moment F z W (G \ N F x)) t

variable {K : Finset (Fin n) → Fin n → SetFn n}

lemma kernel_exists (F : Finset (Finset (Fin n))) (z : ℝ) (pos : ∀ G, 0 < W G) :
    ∃ K, kernel F z W K := by
  unfold kernel
  choose K h using fun G x => cExists (moment F z W G)
    (by rw [moment_nil]; exact (pos G).ne')
    (fun t => z * mask (N F x) (moment F z W (G \ N F x)) t)
  exact ⟨K,h⟩

lemma root (k : kernel F z W K) (ha : a ∉ s) :
    moment F z W G (insert a s) = -conv (K G a) (moment F z W G) s := by
  rw [moment_ins ha, k]
  simp only [neg_mul]

lemma cNeg (f g : SetFn n) : conv f (-g) = -conv f g := by
  ext s
  simp [conv, sum_neg_distrib]

lemma cSub (f g h : SetFn n) : conv (f-g) h = conv f h - conv g h := by
  ext s
  simp [conv,sub_mul,sum_sub_distrib]

lemma deriv (k : kernel F z W K) (ha : a ∉ s) (x : Fin n) :
    conv (liftAt a (K G x)) (moment F z W G) s =
      conv (conv (K G a) (K G x)) (moment F z W G) s +
      conv (K G x) (moment F z W G) (insert a s) := by
  let m := moment F z W G
  have eq : conv (K G x) (liftAt a m) s = conv (K G x) (-(conv (K G a) m)) s :=
    cEq _ (fun _ _ => rfl) (fun _ h => root k (notMem_mono h ha))
  dsimp [m] at eq
  rw [step ha,eq,cNeg,Pi.neg_apply,← cAssoc,cComm (K G x) (K G a)]
  ring

lemma symmetry (pos : ∀ G, 0 < W G) (k : kernel F z W K) {x : Fin n}
    (ha : a ∉ s) (hx : x ∉ s) (ne : x ≠ a) :
    K G x (insert a s) = K G a (insert x s) := by
  apply cCancel (g := moment F z W G) (f := liftAt a (K G x)) (h := liftAt x (K G a))
    (s := s) (by rw [moment_nil]; exact (pos G).ne')
  intro t ht
  have a' := notMem_mono ht ha
  have x' := notMem_mono ht hx
  have h1 := root (G := G) k (show x ∉ insert a t by simp [ne,x'])
  have h2 := root (G := G) k (show a ∉ insert x t by simp [ne.symm,a'])
  rw [insert_comm] at h1
  rw [deriv k a',deriv k x',cComm (K G x) (K G a),neg_injective (h1.symm.trans h2)]

def restrictK (F : Finset (Finset (Fin n))) (K : Finset (Fin n) → Fin n → SetFn n)
    (G : Finset (Fin n)) (x a : Fin n) : SetFn n :=
  if a ∈ N F x then 0 else mask (N F x) (K (G \ N F x) a)

lemma deriv2 (k : kernel F z W K) (ha : a ∉ s) (x : Fin n) :
    conv (K G x) (moment F z W G) (insert a s) =
      -conv (restrictK F K G x a) (conv (K G x) (moment F z W G)) s := by
  rw [k G x,restrictK]
  by_cases e : a ∈ N F x
  · simp [e,conv,mask,disjoint_insert_left]
  rw [if_neg e]
  have fac (p q : SetFn n) : conv p (fun t => z * q t) s = z * conv p q s := by
    simp [conv,mul_sum,mul_left_comm]
  rw [fac,mask_mul]
  simp only [mask,disjoint_insert_left,e,not_false_eq_true,true_and]
  rw [root k ha]
  split <;> ring

lemma recK (pos : ∀ G, 0 < W G) (k : kernel F z W K) (ha : a ∉ s) (x : Fin n) :
    K G x (insert a s) = conv (K G a - restrictK F K G x a) (K G x) s := by
  apply cCancel (g := moment F z W G) (f := liftAt a (K G x)) (s := s)
    (by rw [moment_nil]; exact (pos G).ne')
  intro t ht
  have a' := notMem_mono ht ha
  rw [deriv k a',deriv2 k a', cSub, cSub,← cAssoc (restrictK F K G x a), Pi.sub_apply, sub_eq_add_neg]

lemma baseK (k : kernel F z W K) (pos : ∀ G, 0 < W G) (x : Fin n) :
    K G x ∅ = z * ratio F W G x := by
  unfold ratio
  rw [← mul_div_assoc,eq_div_iff (pos G).ne']
  simpa [conv,mask] using congrFun (k G x) ∅

lemma totalSum {α : Type} (t : Finset α) (f : α → SetFn n)
    (h : ∀ a ∈ t, total (f a)) : total (fun G => ∑ a ∈ t, f a G) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact fun _ => good.const _ le_rfl
  | @insert a t ha ih =>
    simp only [sum_insert ha]
    exact (h _ (mem_insert_self ..)).add (ih (fun b hb => h b (mem_insert_of_mem hb)))

lemma totalK (zp : 0 < z) (r : Rec F z W) (pos : ∀ G, 0 < W G) (k : kernel F z W K)
    (s : Finset (Fin n)) (x : Fin n) : total (fun G => K G x s) := by
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    cases s using Finset.induction_on with
    | empty =>
      simp only [baseK k pos]
      simpa only [sdiff_empty] using (total_ratio zp r pos ∅ x).scale zp.le
    | @insert a s ha =>
      simp only [recK pos k ha, conv]
      apply totalSum s.powerset (fun t G =>
        (K G a - restrictK F K G x a) t * K G x (s \ t))
      intro t ht
      have sm (u : Finset (Fin n)) (us : u ⊆ s) : u ⊂ insert a s :=
        ⟨us.trans (subset_insert ..), fun e => ha (us (e (mem_insert_self ..)))⟩
      apply total.mul _ (ih _ (sm _ sdiff_subset) x)
      have h := ih t (sm _ (mem_powerset.mp ht)) a
      simp only [Pi.sub_apply,restrictK]
      by_cases e : a ∈ N F x
      · simpa only [e,if_pos,Pi.zero_apply,sub_zero] using h
      simp only [if_neg e,mask]
      by_cases w : Disjoint t (N F x)
      · simp only [if_pos w]
        exact (h.restrict _).2
      simpa only [if_neg w,sub_zero] using h

def weight (K : Finset (Fin n) → Fin n → SetFn n) (G : Finset (Fin n)) : SetFn n :=
  fun s => if h : s.Nonempty then K G h.choose (s.erase h.choose) else 0

lemma wt_ins (pos : ∀ G, 0 < W G) (k : kernel F z W K) (ha : a ∉ s) :
    weight K G (insert a s) = K G a s := by
  unfold weight
  rw [dif_pos (insert_nonempty ..)]
  generalize hx : (insert_nonempty a s).choose = x
  have hm : x ∈ insert a s := hx ▸ (insert_nonempty a s).choose_spec
  rcases mem_insert.mp hm with rfl|h
  · rw [erase_insert ha]
  have ne := ne_of_mem_of_not_mem h ha
  rw [erase_insert_of_ne ne.symm, symmetry pos k (notMem_mono (erase_subset x s) ha)
    (notMem_erase x s) ne,insert_erase h]

lemma wt_good (zp : 0 < z) (r : Rec F z W) (pos : ∀ G, 0 < W G) (k : kernel F z W K)
    (s : Finset (Fin n)) : total (fun G => weight K G s) := by
  cases s using Finset.induction_on with
  | empty =>
    simp only [weight,Finset.not_nonempty_empty,dif_neg,not_false_eq_true]
    exact fun _ => good.const _ le_rfl
  | @insert a s ha =>
    simp only [wt_ins pos k ha]
    exact totalK zp r pos k _ _

lemma mask_sum (R s : Finset (Fin n)) (f : SetFn n) :
    ∑ t ∈ s.powerset, mask R f t = ∑ t ∈ (s \ R).powerset, f t := by
  have eq : (s.powerset.filter (fun t => Disjoint t R)) = (s \ R).powerset := by
    ext t
    simp only [mem_filter,mem_powerset,disjoint_left,subset_iff,mem_sdiff]
    aesop
  simp only [mask,← sum_filter,eq]

lemma sum_moment (r : Rec F z W) (d : Disjoint G s) :
    ∑ t ∈ s.powerset, moment F z W G t = W (G ∪ s) := by
  induction s using Finset.strongInductionOn generalizing G with
  | _ s ih =>
    cases s using Finset.induction_on with
    | empty => simp
    | @insert a s ha =>
      rw [sum_powerset_insert ha]
      have sm (u : Finset (Fin n)) (us : u ⊆ s) : u ⊂ insert a s :=
        ⟨us.trans (subset_insert ..), fun e => ha (us (e (mem_insert_self ..)))⟩
      have da := disjoint_insert_right.mp d
      rw [ih _ (sm s (Subset.refl _)) da.2]
      have w : a ∉ G ∪ s := by simp [ha,da.1]
      have e : G ∪ insert a s = insert a (G ∪ s) := by ext; simp
      rw [e,r.2 _ _ w]
      have h2 : ∑ t ∈ s.powerset, moment F z W G (insert a t) =
          -z * ∑ t ∈ s.powerset, mask (N F a) (moment F z W (G \ N F a)) t := by
        rw [mul_sum]
        exact sum_congr rfl fun t ht => moment_ins (notMem_mono (mem_powerset.mp ht) ha)
      have eq : (G ∪ s) \ N F a = (G \ N F a) ∪ (s \ N F a) := by
        ext i; simp only [mem_sdiff,mem_union]; tauto
      rw [h2,mask_sum,ih _ (sm (s \ N F a) sdiff_subset) (da.2.mono sdiff_subset sdiff_subset),
        eq,neg_mul,sub_eq_add_neg]

lemma flip (s : Finset (Fin n)) (p : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ∑ b ∈ s.powerset, ∑ t ∈ b.powerset, p t (b \ t) =
      ∑ t ∈ s.powerset, ∑ u ∈ (s \ t).powerset, p t u := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun x _ => ⟨x.2,x.1 \ x.2⟩)
      (fun y _ => ⟨y.1 ∪ y.2,y.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨b,t⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨h.2.trans h.1,sdiff_subset_sdiff h.1 (Subset.refl _)⟩
  · rintro ⟨t,u⟩ h
    simp only [mem_sigma,mem_powerset] at h ⊢
    exact ⟨union_subset h.1 (h.2.trans sdiff_subset),subset_union_left⟩
  · rintro ⟨b,t⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have e : t ∪ (b \ t) = b := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun p => p.elim (@h.2 i) And.left,fun e => or_iff_not_imp_left.mpr fun k => ⟨e,k⟩⟩
    simp [e]
  · rintro ⟨t,u⟩ h
    simp only [mem_sigma,mem_powerset] at h
    have e : (t ∪ u) \ t = u := by
      ext i
      simp only [mem_union,mem_sdiff]
      exact ⟨fun p => p.1.resolve_left p.2,fun a => ⟨Or.inr a,(mem_sdiff.mp (h.2 a)).2⟩⟩
    simp [e]
  · intros; rfl

lemma ratio_sum (r : Rec F z W) (k : kernel F z W K) (d : Disjoint G s) (x : Fin n) :
    ∑ t ∈ s.powerset, K G x t * W (G ∪ (s \ t)) = z * W ((G ∪ s) \ N F x) := by
  have e := flip s (fun t u => K G x t * moment F z W G u)
  have eq : (G ∪ s) \ N F x = (G \ N F x) ∪ (s \ N F x) := by
    ext i; simp only [mem_sdiff,mem_union]; tauto
  calc
    _ = ∑ t ∈ s.powerset, ∑ u ∈ (s \ t).powerset, K G x t * moment F z W G u := by
      refine sum_congr rfl fun t _ => ?_
      rw [← mul_sum,sum_moment r (d.mono_right sdiff_subset)]
    _ = ∑ b ∈ s.powerset, conv (K G x) (moment F z W G) b := e.symm
    _ = _ := by
      rw [k,← mul_sum,mask_sum,sum_moment r (d.mono sdiff_subset sdiff_subset),eq]

lemma shrink (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (pos : ∀ G, 0 < W G)
    (d : Disjoint G s) :
    W (G ∪ s) ≤ (1-z)^s.card * W G := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have da := disjoint_insert_right.mp d
    have w : a ∉ G ∪ s := by simp [ha,da.1]
    have e : G ∪ insert a s = insert a (G ∪ s) := by ext; simp
    have ge := (le_div_iff₀ (pos (G ∪ s))).mp (ratio_ge zp r pos (G ∪ s) a)
    rw [e,r.2 _ _ w,card_insert_of_notMem ha,pow_succ',mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (ih da.2) (sub_nonneg.mpr zz.le))
    linarith only [mul_le_mul_of_nonneg_left ge zp.le]

lemma marked_bound (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (pos : ∀ G, 0 < W G)
    (k : kernel F z W K) (d : Disjoint G s) (x : Fin n) :
    ∑ t ∈ s.powerset, K G x t / (1-z)^t.card ≤ z * ratio F W (G ∪ s) x := by
  unfold ratio
  rw [← mul_div_assoc,le_div_iff₀ (pos _),← ratio_sum r k d x,sum_mul]
  apply sum_le_sum
  intro t ht
  have st := mem_powerset.mp ht
  have off : Disjoint (G ∪ (s \ t)) t := by
    rw [disjoint_union_left]
    exact ⟨d.mono_right st,disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2⟩
  have a := shrink zp zz r pos off
  have eq : (G ∪ (s \ t)) ∪ t = G ∪ s := by
    ext i
    simp only [mem_union,mem_sdiff]
    have u : i ∈ t → i ∈ s := @st i
    tauto
  rw [eq] at a
  have hp : 0 ≤ K G x t := totalK zp r pos k t x 0 G
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity : 0 < (1-z)^t.card)).mpr
    (by rw [mul_comm]; exact a)) hp

lemma cut_bound (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (pos : ∀ G, 0 < W G)
    (k : kernel F z W K) {E : ℝ} (safe : Safe F z E) {D O : Finset (Fin n)}
    (d : Disjoint G D) (od : Disjoint O (G ∪ D)) :
    ∑ x ∈ O, ∑ t ∈ D.powerset, weight K G (insert x t) / (1-z)^t.card ≤
      (O.card:ℝ)*z + E := by
  let U := G ∪ D
  have sub : O ⊆ univ \ U :=
    fun x hx => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp od hx⟩
  have b : z * ∑ x ∈ O, (ratio F W U x - 1) ≤ E := by
    apply le_trans _ (safe _ r U).2
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
      (fun x _ _ => sub_nonneg.mpr (ratio_ge zp r pos U x))) zp.le
  have le : ∑ x ∈ O, ∑ t ∈ D.powerset, weight K G (insert x t) / (1-z)^t.card ≤
      ∑ x ∈ O, z * ratio F W U x := by
    apply sum_le_sum
    intro x hx
    apply le_trans _ (marked_bound zp zz r pos k d x)
    refine le_of_eq (sum_congr rfl fun t ht => ?_)
    rw [wt_ins pos k (notMem_mono ((mem_powerset.mp ht).trans subset_union_right)
      (disjoint_left.mp od hx))]
  apply le.trans
  rw [← mul_sum]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at b
  linarith

end
end ColoringKernel

open Finset ColoringKernel ColoringProjection ColoringDiff in
theorem coloring_profile_projection_kernel
    {n : ℕ} {F : Finset (Finset (Fin n))} {z E : ℝ} {W : Finset (Fin n) → ℝ}
    (zp : 0 < z) (zz : z < 1) (r : Rec F z W) (safe : Safe F z E) :
    ∃ h : Finset (Fin n) → Finset (Fin n) → ℝ,
      (∀ G, h G ∅ = 0) ∧
      (∀ t, total (fun G => h G t)) ∧
      (∀ G x, h G {x} = z * ratio F W G x) ∧
      (∀ G s x, x ∉ s → moment F z W G (insert x s) =
        -∑ t ∈ s.powerset, h G (insert x t) * moment F z W G (s \ t)) ∧
      ∀ G D O, Disjoint G D → Disjoint O (G ∪ D) →
        ∑ x ∈ O, ∑ t ∈ D.powerset, h G (insert x t) / (1-z)^t.card ≤
          (O.card:ℝ)*z + E := by
  have pos (G) := (safe _ r G).1
  obtain ⟨K,k⟩ := kernel_exists F z pos
  refine ⟨ColoringKernel.weight K,fun G => by simp [ColoringKernel.weight],wt_good zp r pos k,?_,?_,?_⟩
  · intro G x
    exact (wt_ins pos k (notMem_empty x)).trans (baseK k pos x)
  · intro G s x hx
    rw [root k hx]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    rw [wt_ins pos k (notMem_mono (mem_powerset.mp ht) hx)]
  · exact fun _ _ _ h d => cut_bound zp zz r pos k safe h d
