import AFTD.Prelude
import AFTD.Kb.Tcs.HasStableSampleCompression
import AFTD.Kb.Tcs.HasTraceNoClashTeaching
import AFTD.Kb.Tcs.IsRealizableSample
import AFTD.Kb.Tcs.StableCompressionOfDomainCardLeTwoMul
import AFTD.Kb.Tcs.TraceNoClashTeachingOfStableCompression
import AFTD.Kb.Tcs.F

/-!
# trace_teaching_two_missing_pair_not_stable_two

Topic: learning   Node: b1bbbab9acbb

Provenance: original. Related work: OP-3800. Counterexample to a sufficient condition for five-coordinate leaves in the adaptive pair strategy. Experiments 69122–69124 and 69126–69127. Uses the projection argument of trace_no_clash_teaching_five_attains_twenty_five and a stable_interval_dual certificate.

There exists a set H of exactly 22 binary functions on Fin 5 with projected no-clash teaching at budget 2 such that every h in H satisfies h(0) = true or h(1) = true, and H admits no stable learner of size 2. Projected no-clash teaching at budget p means that on every finite coordinate subset U separately each distinct restriction to U is assigned at most p points of U, with every two different restrictions disagreeing at a point assigned to one of them. A stable learner of size k assigns one total Boolean prediction to each finite labeled sample. On every sample S realizable by the class it agrees with S, and some C ⊆ S of size at most k keeps the entire prediction fixed on every intermediate sample R with C ⊆ R ⊆ S. Predictions need not belong to the class.
-/

open Finset
set_option maxRecDepth 4400
set_option maxHeartbeats 4700000
namespace StableFive
abbrev X := Fin 5
abbrev Lit := X × Bool
abbrev Sample := Finset Lit
abbrev Row := Fin 28
abbrev Face := Fin 52
def bits (t : ℕ) (x : X) := t.testBit x.val
def rows (i : Fin 22) := bits ([1,2,3,5,6,7,9,10,11,13,14,17,18,19,21,22,23,25,26,27,29,31] : List ℕ)[i.val]!
def first (i : Fin 22) := ([1,3,0,2,0,1,1,0,3,2,0,2,0,1,1,2,0,2,0,1,1,2] : List X)[i.val]!
def second (i : Fin 22) := ([3,4,4,3,2,2,4,2,4,4,3,4,3,2,4,4,4,3,4,3,3,3] : List X)[i.val]!
def tests (i : Fin 22) : Finset X := {first i, second i}
def large (i : Row) := bits ([29,29,29,30,30,30,30,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31,31] : List ℕ)[i.val]!
def label (i : Row) := bits ([0,16,24,0,14,16,24,1,2,3,5,6,7,9,10,11,13,17,18,19,21,22,23,25,26,27,29,31] : List ℕ)[i.val]!
def need (i : Row) := ([2,1,1,2,4,2,2,2,2,4,4,2,4,4,2,4,4,2,1,4,4,2,5,2,1,4,4,4] : List ℕ)[i.val]!
def witness (i : Row) := ([1,12,18,0,10,11,17,0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,19,20,21] : List (Fin 22))[i.val]!
def small (j : Face) := bits ([13,13,14,14,14,15,15,15,15,15,15,15,15,15,15,17,19,21,22,22,22,23,23,23,23,23,23,23,23,25,26,26,26,26,27,27,27,27,27,27,27,27,28,28,28,28,28,29,29,29,29,30] : List ℕ)[j.val]!
def valAt (j : Face) := bits ([0,8,0,8,14,1,2,3,5,6,7,9,10,11,13,16,18,0,0,6,16,1,2,3,5,17,19,21,23,0,0,10,16,24,1,2,3,9,17,19,25,27,0,12,16,20,24,5,9,21,29,22] : List ℕ)[j.val]!
def cap (j : Face) := ([1,1,1,1,2,1,1,2,2,2,2,1,1,2,2,1,1,1,1,2,1,1,1,2,2,1,2,2,2,1,1,2,1,1,1,1,2,2,1,2,1,2,2,2,2,1,2,2,2,1,2,1] : List ℕ)[j.val]!
def pay (i : Row) (j : Face) : ℕ :=
  (([19342813402064460126879745,
    309485009821345069798522881,
    4951760157141521100670238724,
    19342814266755640121622544,
    154742514134045120972980736,
    309485028268090241945960464,
    4951760230928498493946331200,
    19343108261743644194636800,
    19343993705472376392650752,
    38695070960774610369413120,
    39614081553433558430685200384,
    1180879851643319353344,
    39614090701865135085820313600,
    158456362807460542611019792448,
    9223389646237466628,
    158456325037752187961565249536,
    154780283843098442014392320,
    309560567686196882955043840,
    309485009821345073019752448,
    619574482561504651291688960,
    318150665672689229434126991360,
    5071840340952202986267081179136,
    5388753595472314259138553053184,
    4952969082962261628682240000,
    4951760157141521103908241408,
    9913191720848966431979601920,
    2535302409456101422714975158272,
    2535310871863159835214879916544] : List ℕ)[i.val]! >>> (2*j.val)) &&& 3
def big (i : Row) := univ.filter fun e : Lit => large i e.1 = true ∧ label i e.1=e.2
def little (j : Face) := univ.filter fun e : Lit => small j e.1 = true ∧ valAt j e.1=e.2
def fits (f : X → Bool) (i : Row) := (List.finRange 5).all fun x =>
  !(large i x) || (label i x == f x)
def tally {n : ℕ} (f : Fin n → ℕ) := ((List.finRange n).map f).sum

lemma tall {n : ℕ} (f : Fin n → ℕ) : ∑ i, f i = tally f := by
  simpa [tally] using List.sum_toFinset f (List.nodup_finRange n)

lemma cert : ∀ i j : Fin 22, i ≠ j →
    rows i (first i) ≠ rows j (first i) ∨ rows i (second i) ≠ rows j (second i) ∨
    rows i (first j) ≠ rows j (first j) ∨ rows i (second j) ≠ rows j (second j) := by
  decide +kernel
lemma misses : ∀ i, rows i 0 = true ∨ rows i 1 = true := by decide +kernel
lemma real : ∀ i x, large i x = true → rows (witness i) x=label i x := by decide +kernel
lemma sub : ∀ i j, pay i j ≠ 0 → ∀ x, small j x = true →
    large i x = true ∧ label i x = valAt j x := by decide +kernel
lemma lower : ∀ i x y, large i x = true → large i y = true →
    need i ≤ tally (fun j => if small j x && small j y then pay i j else 0) := by
  decide +kernel
lemma upper : ∀ j (b : Fin 32),
    tally (fun i => if fits (bits b.val) i then pay i j else 0) ≤ cap j := by
  decide +kernel
lemma gap : tally cap < tally need := by decide +kernel
lemma onto (f : X → Bool) : ∃ b : Fin 32, bits b.val = f := by
  have h : ∀ a b c d e : Bool, ∃ t : Fin 32,
      bits t.val 0 = a ∧ bits t.val 1 = b ∧ bits t.val 2 = c ∧ bits t.val 3 = d ∧ bits t.val 4 = e := by
    decide +kernel
  obtain ⟨b,u,v,w,y,z⟩ := h (f 0) (f 1) (f 2) (f 3) (f 4)
  exact ⟨b,by funext i; fin_cases i <;> assumption⟩

lemma sep (i j : Fin 22) (h : i≠j) :
    ∃ x, (x∈tests i ∨ x∈tests j) ∧ rows i x ≠ rows j x := by
  rcases cert i j h with q|q|q|q
  · exact ⟨first i,by simp [tests],q⟩
  · exact ⟨second i,by simp [tests],q⟩
  · exact ⟨first j,by simp [tests],q⟩
  · exact ⟨second j,by simp [tests],q⟩

lemma inj : Function.Injective rows := by
  intro i j eq
  by_contra ne
  obtain ⟨x,_,u⟩ := sep i j ne
  exact u (congrFun eq x)

lemma teaching : has_trace_no_clash_teaching (Set.range rows) 2 := by
  classical
  intro U
  by_cases e : U = univ
  · subst U
    let F := (univ : Finset (Fin 5))
    let emb : Fin 5 → F := fun x => ⟨x,mem_univ _⟩
    let recov := Function.invFun rows
    let idx := fun g : F → Bool => recov (fun i => g (emb i))
    have recover (i : Fin 22) : idx (F.restrict (rows i)) = i :=
      Function.leftInverse_invFun inj i
    refine ⟨fun g => (tests (idx g)).image emb,?_,?_⟩
    · intro g _
      exact card_image_le.trans (by
        unfold tests
        exact (card_insert_le _ _).trans (by simp))
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩ _ ⟨_,⟨j,rfl⟩,rfl⟩ ne
    obtain ⟨x,m,b⟩ := sep i j (by rintro rfl; exact ne rfl)
    refine ⟨emb x,?_,b⟩
    change emb x ∈ (tests (idx (F.restrict (rows i)))).image emb ∨ emb x ∈ (tests (idx (F.restrict (rows j)))).image emb
    rw [recover,recover]
    exact m.imp (mem_image_of_mem _) (mem_image_of_mem _)
  have n : Fintype.card U ≤ 2*2 := by
    rw [Fintype.card_coe]
    have h := card_lt_card (ssubset_univ_iff.mpr e)
    simp at h; omega
  let R := U.restrict '' Set.range rows
  have st := stable_compression_of_domain_card_le_two_mul R 2 n
  let W := (univ : Finset U)
  let f : (U → Bool) → (W → Bool) := W.restrict
  obtain ⟨T,q,a⟩ := trace_no_clash_teaching_of_stable_compression R _ st W
  have m (g : U → Bool) (hg : g∈R) : f g ∈ W.restrict '' R := ⟨g,hg,rfl⟩
  refine ⟨fun g => (T (f g)).image Subtype.val,fun g h => card_image_le.trans (q _ (m _ h)),?_⟩
  intro g hg h hh ne
  have r : f g ≠ f h := fun he => ne (funext fun i => congrFun he ⟨i,mem_univ _⟩)
  obtain ⟨i,u,v⟩ := a _ (m _ hg) _ (m _ hh) r
  exact ⟨i.val,u.imp (mem_image_of_mem _) (mem_image_of_mem _),v⟩

lemma valid (i : Row) : is_realizable_sample (Set.range rows) (big i) := by
  refine ⟨_,⟨witness i,rfl⟩,fun e he => ?_⟩
  obtain ⟨x,y⟩ := (mem_filter.mp he).2
  exact (real _ _ x).trans y

lemma include_small (i : Row) (j : Face) (m : pay i j ≠ 0) : little j ⊆ big i := by
  intro e h
  obtain ⟨x,y⟩ := (mem_filter.mp h).2
  obtain ⟨a,b⟩ := sub i j m e.1 x
  exact mem_filter.mpr ⟨mem_univ _,a,b.trans y⟩

lemma fits_of_ok (i : Row) (g : X → Bool) (y : ∀ e∈big i,g e.1=e.2) : fits g i = true := by
  apply List.all_eq_true.mpr
  intro x _
  by_cases t : large i x=true
  · have a : g x=label i x := y (x,label i x) (mem_filter.mpr ⟨mem_univ _,t,rfl⟩)
    simp [a]
  simp [t]

lemma demand (A : Sample → X → Bool) (i : Row)
    (ok : ∀ e∈big i,A (big i) e.1=e.2)
    (C : Sample) (c : C ⊆ big i) (n : C.card ≤ 2)
    (keep : ∀ R,C ⊆ R → R ⊆ big i → A R=A (big i)) :
    need i ≤ ∑ j, if fits (A (little j)) i then pay i j else 0 := by
  obtain ⟨x,y,mx,my,h⟩ : ∃ x y, large i x=true ∧ large i y=true ∧
      ∀ e∈C,e.1=x ∨ e.1=y := by
    have hit (e : Lit) (h : e∈C) : large i e.1=true := (mem_filter.mp (c h)).2.1
    rcases n.eq_or_lt with t|t
    · obtain ⟨a,b,_,u⟩ := card_eq_two.mp t
      subst C
      exact ⟨a.1,b.1,hit a (by simp),hit b (by simp),by simp⟩
    rcases C.eq_empty_or_nonempty with m|⟨e,he⟩
    · have h : ∀ i, ∃ x, large i x = true := by decide +kernel
      obtain ⟨x,mx⟩ := h i
      exact ⟨x,x,mx,mx,by simp [m]⟩
    exact ⟨e.1,e.1,hit _ he,hit _ he,fun a ha =>
      Or.inl (congrArg Prod.fst (card_le_one.mp (show C.card≤1 by omega) a ha e he))⟩
  have u := lower i x y mx my
  rw [← tall] at u
  refine u.trans (sum_le_sum fun j _ => ?_)
  by_cases w : pay i j=0
  · simp [w]
  split
  next s =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp s
    have l : C ⊆ little j := by
      intro e m
      have t : small j e.1=true := (h e m).elim (fun f => f.symm ▸ a) (fun f => f.symm ▸ b)
      exact mem_filter.mpr ⟨mem_univ _,t,
        (sub i j w e.1 t).2.symm.trans (mem_filter.mp (c m)).2.2⟩
    rw [keep _ l (include_small i j w),if_pos (fits_of_ok i _ ok)]
  exact Nat.zero_le _

lemma impossible : ¬has_stable_sample_compression (Set.range rows) 2 := by
  rintro ⟨A,h⟩
  have hi (j : Face) : (∑ i, if fits (A (little j)) i then pay i j else 0) ≤ cap j := by
    obtain ⟨b,hb⟩ := onto (A (little j))
    rw [tall,←hb]
    exact upper j b
  have lo (i : Row) : need i ≤ ∑ j, if fits (A (little j)) i then pay i j else 0 := by
    obtain ⟨a,C,c,n,k⟩ := h _ (valid i)
    exact demand A i a C c n k
  have u := sum_le_sum (s:=univ) fun i _ => lo i
  rw [sum_comm] at u
  have v := u.trans (sum_le_sum fun j _ => hi j)
  rw [tall,tall] at v
  exact (not_le.mpr gap) v

end StableFive

open StableFive in
theorem trace_teaching_two_missing_pair_not_stable_two :
    ∃ H : Set (Fin 5 → Bool), H.ncard=22 ∧ has_trace_no_clash_teaching H 2 ∧
      (∀ h∈H,h 0=true ∨ h 1=true) ∧ ¬has_stable_sample_compression H 2 := by
  refine ⟨Set.range rows,?_,teaching,?_,impossible⟩
  · rw [Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  rintro h ⟨i,rfl⟩
  exact misses i
