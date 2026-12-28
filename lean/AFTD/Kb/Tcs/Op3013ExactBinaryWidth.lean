import AFTD.Prelude
import AFTD.Kb.Tcs.Op3013BinaryNearIndexWidth
import AFTD.Kb.Tcs.Op3013FactorSpine
import AFTD.Kb.Tcs.Op3013InternalRejectionWidthBound
import AFTD.Kb.Tcs.Op3013ProgressBaseCover
import AFTD.Kb.Tcs.Op3013SingleWaitResidualCover
import AFTD.Kb.Tcs.Op3013JumpResidualCover
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.IsLanguageDecomposition
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.LanguageWidth

/-!
# op_3013_exact_binary_width

Topic: automata   Node: a712e9c9de2a

Provenance: original. Related work: OP-3013, arXiv:2612.05989, Theorem 4.2 and Appendix D.2, and §5. Exact value for the witnesses of op_3013_binary_near_index_width. Experiment 85525 suggested adding two unary words. The two end factors specialize the internal constructions of op_3013_progress_base_cover to the only possible jump sites.

For every natural number n at least 3 there is a finite composite language over Fin 2 with Myhill-Nerode index n+2 and width exactly n.
-/

namespace WidthAtZero
open GateWidth

def ones (j : ℕ) : Word := List.replicate j 1
def mixed (n j : ℕ) : Word := ones (n-1) ++ zeros j

variable {n : ℕ} {K : Lang}

lemma ones_run (j : ℕ) (hj : j < n) : (ones j).foldl (move n) 0 = j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have step : move n j 1 = j+1 := by simp [move,show j+1 ≠ n by omega]
    rw [show ones (j+1)=ones j ++ [1] from List.replicate_succ',
      List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil,step]

lemma mix_run (hn : 3 ≤ n) (j : ℕ) :
    (mixed n j).foldl (move n) 0=n-1+j := by
  rw [mixed,List.foldl_append,ones_run _ (by omega),zeros_run _ _ _ (by omega)]

lemma uni_no (hn : 3 ≤ n) (j : ℕ) (hj : n ≤ j) : ones j ∉ family n := by
  change (ones j).foldl (move n) 0 ∉ Set.Icc 1 n
  by_cases eq : j=n
  · subst j
    have a : move n (n-1) 1=n+1 := by simp [move,show n-1+1=n by omega]
    rw [show ones n=ones (n-1) ++ [1] by
      rw [← show ones (n-1+1) = ones (n-1) ++ [1] from List.replicate_succ',
        show n-1+1=n by omega],
      List.foldl_append,ones_run _ (by omega),List.foldl_cons,List.foldl_nil,a]
    simp
  have := progress n (ones j)
  simp only [ones,List.length_replicate] at this
  rw [Set.mem_Icc]
  unfold ones
  omega

lemma transfer {u v z : Word} (eq : K.leftQuotient u=K.leftQuotient v) :
    u++z ∈ K ↔ v++z ∈ K := by
  rw [← Language.mem_leftQuotient,eq,Language.mem_leftQuotient]

lemma unary_clash (hn : 3 ≤ n) (ok : admissible (move n) n 0 K)
    (miss : ones n ∉ K ∨ ones (n+1) ∉ K) {i : ℕ} (hi : i+2 ≤ n)
    (no : probe n i ∉ K) : i=0 ∧ (ones n ∈ K ∨ ones (n+1) ∈ K) := by
  classical
  have accept (u : Word) (hu : u.foldl (move n) 0 ∈ Set.Icc 1 n) : u ∈ K :=
    ok.2.2 u (Set.mem_Icc.mp hu).2 (by have := (Set.mem_Icc.mp hu).1; omega)
  have yes (j : ℕ) (pos : 0 < j) (lt : j < n) : ones j ∈ K := by
    apply accept
    rw [ones_run _ lt,Set.mem_Icc]
    omega
  have step (a b : ℕ) (eq : K.leftQuotient (ones a)=K.leftQuotient (ones b)) (l : ℕ) :
      ones (a+l) ∈ K ↔ ones (b+l) ∈ K := by
    simpa only [ones,List.replicate_add] using (transfer (z:=ones l) eq)
  have distinct (a b : ℕ) (lt : a < b) (bn : b < n)
      (eq : K.leftQuotient (ones a)=K.leftQuotient (ones b)) : False := by
    have ns : ones n ∈ K := by
      have := (step a b eq (n-b)).mp (yes _ (by omega) (by omega))
      rwa [show b+(n-b)=n by omega] at this
    have y : ones (a+(n+1-b)) ∈ K := by
      by_cases e : a+(n+1-b)=n
      · rwa [e]
      exact yes _ (by omega) (by omega)
    have := (step a b eq (n+1-b)).mp y
    rw [show b+(n+1-b)=n+1 by omega] at this
    tauto
  have mix : mixed n (i+2) ∉ K := no
  have one (j : ℕ) (lt : j < n) : ones j ++ [0] ∈ K := by
    apply accept
    rw [List.foldl_append,ones_run _ lt,List.foldl_cons,List.foldl_nil,Set.mem_Icc,move]
    split_ifs <;> omega
  have two (j : ℕ) (lt : j+1 < n) : ones j ++ [0,0] ∈ K := by
    apply accept
    rw [List.foldl_append,ones_run _ (by omega)]
    change (zeros 2).foldl (move n) j ∈ Set.Icc 1 n
    by_cases j0 : j=0
    · subst j
      have a : move n 0 0=2 := by simp [move]
      rw [show zeros 2 = 0 :: zeros 1 by rfl,List.foldl_cons,a,zeros_run _ _ _ (by omega),
        Set.mem_Icc]
      omega
    rw [zeros_run _ _ _ (by omega),Set.mem_Icc]
    omega
  have pre : mixed n (i+1) ∈ K := by
    by_cases ix : i=0
    · apply accept
      rw [mix_run hn,Set.mem_Icc]
      omega
    by_contra h
    have bad : probe n (i-1) ∉ K := by
      change mixed n (i-1+2) ∉ K
      rwa [show i-1+2=i+1 by omega]
    exact no (exclusive hn (by omega : i-1 < i) hi K ok bad)
  have nxt (j : ℕ) : mixed n (j+1)=mixed n j ++ [0] := by
    simp only [mixed,zeros,List.replicate_succ',List.append_assoc]
  let v (j : Fin (n+1)) := if j.val=n then mixed n (i+1) else ones j.val
  let G (j : Fin (n+1)) := Set.rangeFactorization K.leftQuotient (v j)
  have fresh (j : ℕ) (lt : j < n) :
      K.leftQuotient (ones j) ≠ K.leftQuotient (mixed n (i+1)) := by
    intro eq
    have a := (transfer (z:=[0]) eq).mp (one j lt)
    exact mix (by rw [nxt (i+1)]; exact a)
  have inj : Function.Injective G := by
    intro j k h
    have eq : K.leftQuotient (v j)=K.leftQuotient (v k) := congrArg Subtype.val h
    apply Fin.ext
    unfold v at eq
    split_ifs at eq with a b c
    · omega
    · exact (fresh _ (by omega : k.val < n) eq.symm).elim
    · exact (fresh _ (by omega : j.val < n) eq).elim
    rcases lt_trichotomy j.val k.val with e|e|e
    · exact (distinct _ _ e (by omega) eq).elim
    · exact e
    exact (distinct _ _ e (by omega) eq.symm).elim
  let _ : Finite (Set.range K.leftQuotient) := ok.1.finite_range_leftQuotient
  have full : Function.Surjective G :=
    (inj.bijective_of_nat_card_le (by rw [Nat.card_fin]; exact ok.2.1)).2
  have covers (w : Word) : (∃ j < n, K.leftQuotient w=K.leftQuotient (ones j)) ∨
      K.leftQuotient w=K.leftQuotient (mixed n (i+1)) := by
    obtain ⟨j,h⟩ := full (Set.rangeFactorization K.leftQuotient w)
    have eq : K.leftQuotient w=K.leftQuotient (v j) := congrArg Subtype.val h.symm
    unfold v at eq
    split at eq
    · exact Or.inr eq
    exact Or.inl ⟨j,by omega,eq⟩
  have only (w : Word) (hw : w ∉ K) : K.leftQuotient w=K.leftQuotient (ones 0) := by
    rcases covers w with ⟨j,lt,eq⟩|eq
    · by_cases iz : j=0
      · rwa [iz] at eq
      have h := (transfer (z:=[]) eq).mpr (by simpa using yes j (by omega) lt)
      exact (hw (by simpa using h)).elim
    have h := (transfer (z:=[]) eq).mpr (by simpa using pre)
    exact (hw (by simpa using h)).elim
  constructor
  · have back : K.leftQuotient (mixed n i)=K.leftQuotient (ones (n-1)) := by
      rcases covers (mixed n i) with ⟨j,lt,eq⟩|eq
      · by_cases jn : j=n-1
        · rwa [jn] at eq
        have a := (transfer (z:=[0,0]) eq).mpr (two j (by omega))
        exact (mix (by rw [nxt (i+1),nxt i,List.append_assoc]; exact a)).elim
      have a := (transfer (z:=[0]) eq).mp (by rw [← nxt]; exact pre)
      exact (mix (by rw [nxt (i+1)]; exact a)).elim
    by_contra bad
    have first : probe n 0 ∉ K := by
      intro h
      have a := (transfer (z:=[0,0]) back).mpr h
      exact mix (by rw [nxt (i+1),nxt i,List.append_assoc]; exact a)
    exact no (exclusive hn (by omega : 0 < i) hi K ok first)
  by_cases hit : ones n ∈ K
  · exact Or.inl hit
  right
  exact (step n 0 (only (ones n) hit) 1).mpr (yes 1 (by omega) (by omega))

lemma lower (hn : 3 ≤ n) (comp : is_composite_language (family n))
    (idx : myhill_nerode_index (family n)=n+2) : n ≤ language_width (family n) := by
  classical
  obtain ⟨S₀,h₀⟩ := comp.2
  have ne : Set.Nonempty {k | ∃ S, S.card=k ∧ is_language_decomposition (family n) S} :=
    ⟨S₀.card,S₀,rfl,h₀⟩
  obtain ⟨S,card,_,good,same⟩ := Nat.sInf_mem ne
  change S.card = language_width (family n) at card
  have adm (K : S) : admissible (move n) n 0 K.val := by
    obtain ⟨reg,small⟩ := good K.val K.property
    rw [idx] at small
    refine ⟨reg,by omega,?_⟩
    intro w live nz
    exact (same w).mp (show w.foldl (move n) 0 ∈ Set.Icc 1 n from
      Set.mem_Icc.mpr ⟨by omega,live⟩) _ K.property
  have rejected (i : Fin (n-1)) : ∃ K : S, probe n i.val ∉ (K.val : Lang) := by
    by_contra! h
    have yes := (same (probe n i.val)).mpr (fun K hk => h ⟨K,hk⟩)
    have bad := (progress n (probe n i.val)).trans (Set.mem_Icc.mp yes).2
    rw [size n i.val hn] at bad
    omega
  choose F hF using rejected
  have diff (i j : Fin (n-1)) (lt : i.val < j.val) : F i ≠ F j := by
    intro eq
    have ni := hF i
    rw [eq] at ni
    exact hF j (exclusive hn lt (by omega) _ (adm _) ni)
  have inj : Function.Injective F := by
    intro i j h
    rcases lt_trichotomy i.val j.val with a|a|a
    · exact (diff i j a h).elim
    · exact Fin.ext a
    · exact (diff j i a h.symm).elim
  by_contra! less
  have full : Function.Surjective F :=
    (inj.bijective_of_nat_card_le (by rw [Nat.card_fin,Nat.card_eq_fintype_card,Fintype.card_coe,card]; omega)).2
  let i₀ : Fin (n-1) := ⟨0,by omega⟩
  have forces (j : ℕ) (lo : n ≤ j) (up : j ≤ n+1) : ones j ∉ (F i₀).val := by
    intro yes
    apply uni_no hn j lo
    apply (same _).mpr
    intro K hk
    obtain ⟨i,eq⟩ := full ⟨K,hk⟩
    have h : ones j ∈ (F i).val := by
      by_contra no
      have test : ones n ∉ (F i).val ∨ ones (n+1) ∉ (F i).val := by
        rcases show j=n ∨ j=n+1 by omega with h|h <;> subst j <;> tauto
      have iz := (unary_clash hn (adm _) test (by omega) (hF i)).1
      exact no (by rw [show i=i₀ from Fin.ext iz]; exact yes)
    rw [eq] at h
    exact h
  have a := forces n le_rfl (by omega)
  have b := forces (n+1) (by omega) le_rfl
  exact ((unary_clash hn (adm (F i₀)) (Or.inl a) (by omega) (hF i₀)).2).elim a b

-- Specialize the compression argument in op_3013_progress_base_cover.
-- Its internal lemmas are private. Here the last jump has just two possible sites.
section
variable {α : Type}
/-- Collapse the two states i and i+1, then count the remaining letters.
Above i the compressed label is one less than the chain label. -/
private def baseStep (f : ℕ → α → ℕ) (n i q : ℕ) (a : α) : ℕ :=
  min n (if q < i then (if f q a ≤ i then f q a else f q a - 1)
    else if q = i ∧ f i a = i+1 then i else q+1)

private lemma base_tracks (f : ℕ → α → ℕ) (n i : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n) (w : List α) :
    (w.foldl (baseStep f n i) 0 = w.foldl f 0 ∧ w.foldl f 0 ≤ i) ∨
    (i ≤ w.foldl (baseStep f n i) 0 ∧ w.foldl (baseStep f n i) 0 < w.foldl f 0) := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hg := hf (w.foldl f 0) a
    rw [baseStep]
    rcases ih with ⟨h, hle⟩ | ⟨h, hlt⟩
    · rw [h]
      by_cases heq : w.foldl f 0 = i
      · rw [heq] at hg ⊢
        split_ifs <;> omega
      split_ifs <;> omega
    · rw [if_neg (not_lt.mpr h)]
      split_ifs <;> omega

/-- Before the compressed state the counter gains at least one per letter. -/
private lemma base_reach (f : ℕ → α → ℕ) (n i : ℕ)
    (hf : ∀ q a, q+1 ≤ f q a) (hi : i < n) (w : List α) :
    min i w.length ≤ w.foldl (baseStep f n i) 0 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    have hg := hf (w.foldl (baseStep f n i) 0) a
    rw [baseStep]
    split_ifs <;> omega

private lemma base_after (f : ℕ → α → ℕ) (n i q : ℕ)
    (hi : i < n) (hq : i < q) (w : List α) :
    min n (q + w.length) ≤ w.foldl (baseStep f n i) q := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    have e : baseStep f n i q a = min n (q+1) := by
      rw [baseStep, if_neg (by omega), if_neg (by omega)]
    rw [List.foldl_cons, List.length_cons, e]
    have ht := ih (min n (q+1)) (by omega)
    omega

private lemma base_window (f : ℕ → α → ℕ) (n i : ℕ) (hf : ∀ q a, q+1 ≤ f q a)
    (hi : i < n) (w : List α) (hw : w.foldl (baseStep f n i) 0 < n)
    (p : ℕ) (hp : p < w.length) (hip : i ≤ p)
    (hl : p+n ≤ w.length+i) : f i w[p] = i+1 := by
  by_contra hm
  have hr := base_reach f n i hf hi (w.take p)
  rw [List.length_take] at hr
  have hj : i < baseStep f n i ((w.take p).foldl (baseStep f n i) 0) w[p] := by
    rw [baseStep, if_neg (by omega), if_neg (by omega)]
    omega
  have h := base_after f n i _ hi hj (w.drop (p+1))
  rw [List.length_drop] at h
  rw [← List.take_append_drop p w, List.drop_eq_getElem_cons hp,
    List.foldl_append, List.foldl_cons] at hw
  omega

/-- After a jump, the factor at the last skipped state witnesses the progress
made by the original run, up to saturation at the rejecting sink. -/
private lemma base_jump (f : ℕ → α → ℕ) (n : ℕ) (hf : ∀ q a, q+1 ≤ f q a)
    (single : ∀ q < n, ∀ a, q+1 < f q a → (q=0 ∨ q=n-1) ∧ f q a=q+2)
    (w : List α) :
    min (n+1) (w.foldl f 0) ≤ w.length ∨
      ∃ i < n, (i=0 ∨ i=n-1) ∧ i < w.foldl (baseStep f n i) 0 ∧
        min (n+1) (w.foldl f 0) ≤ w.foldl (baseStep f n i) 0 + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.length_append, List.length_singleton]
    by_cases hj : w.foldl f 0 < n ∧ w.foldl f 0 + 1 < f (w.foldl f 0) a
    · let i := w.foldl f 0
      have hi : i < n := hj.1
      have hg : i + 1 < f i a := hj.2
      have ht := base_tracks f n i hf hi w
      change (w.foldl (baseStep f n i) 0 = i ∧ i ≤ i) ∨
        (i ≤ w.foldl (baseStep f n i) 0 ∧ w.foldl (baseStep f n i) 0 < i) at ht
      have he : w.foldl (baseStep f n i) 0 = i := by omega
      have jump := single i hi a hg
      refine Or.inr ⟨i, hi, jump.1, ?_⟩
      rw [he, baseStep,if_neg (lt_irrefl i),if_neg (by omega)]
      change i < _ ∧ min (n+1) (f i a) ≤ _
      omega
    · rcases ih with hl | ⟨i, hi, endpt, ht, hb⟩
      · left
        omega
      · refine Or.inr ⟨i, hi, endpt, ?_⟩
        rw [baseStep, if_neg (by omega), if_neg (by omega)]
        omega


end

private def B (n i : ℕ) : Lang := {w | w.foldl (baseStep (move n) n i) 0 < n}
private def t (n : ℕ) (a : Fin 2) : ℕ := if a=0 then 0 else n+1
private def G (n j : ℕ) : Lang := {w | w.foldl (gate (move n) (t n) n 0 0 j) 0 ≠ 0}

private lemma gate_hit (hn : 3 ≤ n) (w : Word) (hl : n < w.length)
    (b₀ : w ∈ B n 0) (b₁ : w ∈ B n (n-1)) : ∃ j ∈ Finset.Ico 2 n, w ∉ G n j := by
  have up := fun q a => (bounds n q a).1
  let e := w.length-n-1
  have len : w.length=n+e+1 := by unfold e; omega
  have endp : n-1 < w.length := by omega
  have hit : w[n-1]=0 := by
    have u := base_window (move n) n (n-1) up (by omega) w b₁ (n-1) endp le_rfl (by omega)
    unfold move at u
    split_ifs at u <;> omega
  let marker (i : ℕ) := ∃ hi : i < w.length, w[i]=0
  have ex : ∃ i, marker i := ⟨n-1,endp,hit⟩
  let p := Nat.find ex
  have pt : p ≤ n-1 := Nat.find_min' ex ⟨endp,hit⟩
  obtain ⟨hp,z⟩ : marker p := Nat.find_spec ex
  have lo : e+2 ≤ p := by
    by_contra! h
    have u := base_window (move n) n 0 up (by omega) w b₀ p hp (by omega) (by omega)
    simp [move,z] at u
  let j := p-e
  have jp : 2 ≤ j ∧ j < n ∧ p=j+e := by unfold j; omega
  let g := gate (move n) (t n) n 0 0 j
  have pre : (w.take j).foldl g 0 = j := by
    apply segment w g (fun i => i) 0 _ rfl (by omega) (by omega)
    intro i _ hi _
    dsimp only [g,gate]
    split_ifs <;> omega
  have wait : (w.take p).foldl g 0 = j := by
    apply segment w g (fun _ => j) j _ pre (by omega) (by omega)
    intro i hi hip hw
    have miss : w[i] ≠ 0 := fun he => hip.not_ge (Nat.find_min' ex ⟨hw,he⟩)
    unfold g gate t
    rw [if_neg miss,if_neg (show ¬ j < 0 by omega),
      if_pos (show j=j ∧ ¬ (0 ≤ n+1+0 ∧ n+1 ≤ j+1) by omega)]
  have count : (w.take (n+e)).foldl g 0 = n := by
    have h := segment w g (fun i => i-e) p (n+e) (by omega) (by omega) (by omega)
    refine (h ?_).trans (by omega)
    intro i hi hil hw
    dsimp only [g,gate,t]
    by_cases eq : i=p
    · subst i
      simp only [if_pos z]
      split_ifs <;> omega
    split_ifs <;> omega
  have stop : (w.take (n+e+1)).foldl g 0 = 0 := by
    rw [List.take_succ_eq_append_getElem (by omega : n+e < w.length), List.foldl_append,
      count,List.foldl_cons,List.foldl_nil]
    dsimp only [g,gate]
    split_ifs <;> omega
  refine ⟨j,Finset.mem_Ico.mpr ⟨jp.1,jp.2.1⟩,fun bad => bad ?_⟩
  rw [← len,List.take_length] at stop
  exact stop

lemma upper (hn : 3 ≤ n) (idx : myhill_nerode_index (family n)=n+2) :
    language_width (family n) ≤ n := by
  classical
  let S := insert (B n 0) (insert (B n (n-1)) ((Finset.Ico 2 n).image (G n)))
  have card : S.card ≤ n := by
    have := Finset.card_image_le (f:=G n) (s:=Finset.Ico 2 n)
    rw [Nat.card_Ico] at this
    unfold S
    exact (Finset.card_insert_le _ _).trans ((Nat.succ_le_succ
      (Finset.card_insert_le _ _)).trans (by omega))
  have up := fun q a => (bounds n q a).1
  have safe (K : Lang) (hk : K ∈ S) :
      K.IsRegular ∧ myhill_nerode_index K ≤ n+1 ∧ ∀ w ∈ family n, w ∈ K := by
    have edges (i : ℕ) (hi : i < n) : (B n i).IsRegular ∧ myhill_nerode_index (B n i) ≤ n+1 ∧
        ∀ w ∈ family n, w ∈ B n i := by
      have b := small (baseStep (move n) n i) {q | q < n} n (fun _ _ _ => min_le_left _ _)
      refine ⟨b.1,b.2,?_⟩
      intro w hw
      have hb := (Set.mem_Icc.mp hw).2
      have tracks := base_tracks (move n) n i up hi w
      change w.foldl (baseStep (move n) n i) 0 < n
      omega
    simp only [S,Finset.mem_insert,Finset.mem_image,Finset.mem_Ico] at hk
    rcases hk with rfl|rfl|⟨j,⟨lo,hi⟩,rfl⟩
    · exact edges _ (by omega)
    · exact edges _ (by omega)
    have b := small (gate (move n) (t n) n 0 0 j) {q | q ≠ 0} n
      (by intros; unfold gate; split_ifs <;> omega)
    refine ⟨b.1,b.2,?_⟩
    intro w hw
    have h := Set.mem_Icc.mp hw
    exact gate_safe (move n) (t n) n 0 0 j (by omega) (by omega) up w h.2 (by omega)
  have dec : is_language_decomposition (family n) S := by
    refine ⟨⟨B n 0,Finset.mem_insert_self _ _⟩,fun K hk => ⟨(safe K hk).1,?_⟩,?_⟩
    · rw [idx]
      exact Nat.lt_succ_of_le (safe K hk).2.1
    intro w
    refine ⟨fun h K hk => (safe K hk).2.2 w h,?_⟩
    intro yes
    have b₀ := yes (B n 0) (Finset.mem_insert_self _ _)
    have b₁ := yes (B n (n-1)) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have gates (j : ℕ) (hj : j ∈ Finset.Ico 2 n) := yes (G n j)
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (G n) hj)))
    have nonempty : w ≠ [] := by
      intro empty
      have := gates 2 (Finset.mem_Ico.mpr ⟨le_rfl,hn⟩)
      rw [empty] at this
      exact this rfl
    have short : w.length ≤ n := by
      by_contra! long
      obtain ⟨j,hj,bad⟩ := gate_hit hn w long b₀ b₁
      exact bad (gates j hj)
    have st (q : ℕ) (hq : q < n) (a : Fin 2) (jump : q+1 < move n q a) :
        (q=0 ∨ q=n-1) ∧ move n q a=q+2 := by
      unfold move at *
      split_ifs at * <;> omega
    apply Set.mem_Icc.mpr
    refine ⟨(List.length_pos_iff.mpr nonempty).trans_le (progress n w),?_⟩
    rcases base_jump (move n) n up st w with ok|⟨i,_,hi,_,big⟩
    · omega
    have bi : w.foldl (baseStep (move n) n i) 0 < n := by
      rcases hi with rfl|rfl
      · exact b₀
      exact b₁
    omega
  refine le_trans ?_ card
  exact Nat.sInf_le ⟨S,rfl,dec⟩

end WidthAtZero

open WidthAtZero in
theorem op_3013_exact_binary_width (n : ℕ) (hn : 3 ≤ n) :
    ∃ L : Language (Fin 2), (L : Set (List (Fin 2))).Finite ∧ is_composite_language L ∧
      myhill_nerode_index L = n+2 ∧ language_width L = n := by
  obtain ⟨fin,reg,idx⟩ := model n hn
  have miss (a : Fin 2) : ∃ i < n, move n i a ≠ i+1 := by
    fin_cases a
    · exact ⟨0,by omega,by simp [move]⟩
    exact ⟨n-1,by omega,by simp [move,show n-1+1=n by omega]; omega⟩
  obtain ⟨⟨S,dec,_⟩,_⟩ := op_3013_internal_rejection_width_bound
    (family n) (move n) (Set.Icc 1 n) n 0 (fun _ => Iff.rfl)
    (fun q a => (bounds n q a).1) (Set.mem_Icc.mpr ⟨by omega,le_rfl⟩)
    (fun _ h => (Set.mem_Icc.mp h).2) (by omega) (by simp) miss idx
  have comp : is_composite_language (family n) := ⟨reg,S,dec⟩
  exact ⟨family n,fin,comp,idx,le_antisymm (upper hn idx) (lower hn comp idx)⟩
