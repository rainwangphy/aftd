import AFTD.Prelude
import AFTD.Kb.Tcs.MyhillNerodeIndex
import AFTD.Kb.Tcs.IsCompositeLanguage
import AFTD.Kb.Tcs.IsLanguageDecomposition

/-!
# binary_progress_language_composite

Topic: automata   Node: eabcb11fa1e2

Provenance: helper lemma. Helper for arXiv:2612.05989, Theorem 21 and Appendix D.2, Lemma 57. A direct threshold-counter construction specializing the decomposition argument in Appendix D.1.3.

Let n be at least two. Start a counter at zero on binary words and accept when its final value is at most n. Each step advances by at least one, with a jump of at least two when reading zero at state zero or one at state one. This language is finite and regular with index at most n+2. If its index equals n+2 it is composite.
-/

set_option maxHeartbeats 1800000
set_option maxRecDepth 3000

namespace BinaryProgress

abbrev Letter := Fin 2
abbrev Word := List Letter
abbrev Lang := Language Letter
abbrev Step := ℕ → Letter → ℕ

def cut (f : Step) (k : ℕ) : Lang := {w | w.foldl f 0 < k}

private lemma bounded (L : Lang) {n : ℕ} (g : Fin n → Lang)
    (h : ∀ x, ∃ i, g i = L.leftQuotient x) :
    L.IsRegular ∧ myhill_nerode_index L ≤ n := by
  have sub : Set.range L.leftQuotient ⊆ g '' Set.univ := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,hi⟩ := h x
    exact ⟨i,Set.mem_univ _,hi⟩
  have fin := (Set.finite_univ (α := Fin n)).image g
  refine ⟨Language.IsRegular.of_finite_range_leftQuotient (fin.subset sub),?_⟩
  unfold myhill_nerode_index
  rw [Nat.card_coe_set_eq]
  refine (Set.ncard_le_ncard sub fin).trans ((Set.ncard_image_le (f := g) (Set.finite_univ (α := Fin n))).trans ?_)
  simp

lemma growing {f : Step} (hf : ∀ q a, q ≤ f q a) (q : ℕ) (w : Word) :
    q ≤ w.foldl f q := by
  induction w generalizing q with
  | nil => exact le_rfl
  | cons a w ih => exact (hf q a).trans (ih _)

lemma cut_size (f : Step) (hf : ∀ q a, q ≤ f q a) (k : ℕ) :
    (cut f k).IsRegular ∧ myhill_nerode_index (cut f k) ≤ k+1 := by
  apply bounded _ (fun i : Fin (k+1) => {w | w.foldl f i.val < k})
  intro x
  refine ⟨⟨min (x.foldl f 0) k,by omega⟩,Language.ext fun y => ?_⟩
  change y.foldl f (min (x.foldl f 0) k) < k ↔ (x++y).foldl f 0 < k
  rw [List.foldl_append]
  rcases le_total (x.foldl f 0) k with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact iff_of_false (not_lt.mpr (growing hf k y)) (not_lt.mpr (h.trans (growing hf _ y)))

lemma progress {f : Step} (hf : ∀ q a, q+1 ≤ f q a) (q : ℕ) (w : Word) :
    q+w.length ≤ w.foldl f q := by
  induction w generalizing q with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [List.length_cons,List.foldl_cons]
    have := ih (f q a)
    have := hf q a
    omega

-- Short rejected prefixes can be excluded one at a time.
private def avoid (v : Word) : Lang := {w | ¬v <+: w}

private lemma avoid_cases (v u : Word) :
    (avoid v).leftQuotient u = ⊤ ∨
      ∃ i ≤ v.length, (avoid v).leftQuotient u = avoid (v.drop i) := by
  induction v generalizing u with
  | nil =>
    right
    refine ⟨0,le_rfl,Language.ext fun x => ?_⟩
    change (¬([] : Word) <+: u++x) ↔ ¬([] : Word) <+: x
    simp
  | cons a v ih =>
    cases u with
    | nil => exact Or.inr ⟨0,Nat.zero_le _,rfl⟩
    | cons b u =>
      by_cases h : a=b
      · subst b
        have e : (avoid (a::v)).leftQuotient (a::u) = (avoid v).leftQuotient u := by
          apply Language.ext
          intro x
          change (¬a::v <+: (a::u)++x) ↔ ¬v <+: u++x
          simp
        rw [e]
        rcases ih u with he|⟨i,hi,hx⟩
        · exact Or.inl he
        · exact Or.inr ⟨i+1,Nat.succ_le_succ hi,hx⟩
      · left
        apply Language.ext
        intro x
        change (¬a::v <+: (b::u)++x) ↔ True
        simp [h]

private lemma avoid_size (v : Word) :
    (avoid v).IsRegular ∧ myhill_nerode_index (avoid v) ≤ v.length+2 := by
  apply bounded _ (fun i : Fin (v.length+2) =>
    if i.val ≤ v.length then avoid (v.drop i.val) else ⊤)
  intro u
  rcases avoid_cases v u with h|⟨i,hi,h⟩
  · exact ⟨⟨v.length+1,by omega⟩,by simp [h]⟩
  · exact ⟨⟨i,by omega⟩,by simp [hi,h]⟩

-- This counter waits at position i for the letter c.
private def waitAt (i : ℕ) (c : Letter) : Step :=
  fun q a => if q=i ∧ a≠c then q else q+1

private lemma slow (i : ℕ) (c : Letter) (q : ℕ) (w : Word) :
    w.foldl (waitAt i c) q ≤ q+w.length := by
  induction w generalizing q with
  | nil => exact le_rfl
  | cons a w ih =>
    simp only [List.length_cons,List.foldl_cons]
    apply (ih _).trans
    unfold waitAt
    split <;> omega

private lemma before (i : ℕ) (c : Letter) (q : ℕ) (w : Word) (h : q+w.length ≤ i) :
    w.foldl (waitAt i c) q = q+w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rw [List.length_cons] at h
    have e : waitAt i c q a = q+1 := if_neg (fun h => by omega)
    rw [List.foldl_cons,e,ih _ (by omega),List.length_cons]
    omega

private lemma after (i : ℕ) (c : Letter) (q : ℕ) (w : Word) (h : i<q) :
    w.foldl (waitAt i c) q = q+w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    have e : waitAt i c q a = q+1 := if_neg (fun h => by omega)
    rw [List.foldl_cons,e,ih _ (by omega),List.length_cons]
    omega

private lemma trigger (u v : Word) (a : Letter) :
    (u++a::v).foldl (waitAt u.length a) 0 = (u++a::v).length := by
  rw [List.foldl_append,before _ _ 0 u (by omega),Nat.zero_add,List.foldl_cons]
  have e : waitAt u.length a u.length a = u.length+1 := by simp [waitAt]
  rw [e,after _ _ _ _ (by omega),List.length_append,List.length_cons]
  omega

private lemma wait_sound (f : Step) (hf : ∀ q a, q+1 ≤ f q a)
    (n i : ℕ) (a : Letter) (hi : i<n) (jump : i+1 < f i a) (w : Word)
    (hw : w ∈ cut f (n+1)) : w ∈ cut (waitAt i a) n := by
  change w.foldl f 0 < n+1 at hw
  change w.foldl (waitAt i a) 0 < n
  by_contra fail
  have lo := progress hf 0 w
  have up := slow i a 0 w
  have len : w.length=n := by omega
  have h : i<w.length := by omega
  obtain ⟨u,b,v,rfl,he⟩ : ∃ (u : Word) (b : Letter) (v : Word), w=u++b::v ∧ u.length=i := by
    refine ⟨w.take i,w[i],w.drop (i+1),?_,by simp [h.le]⟩
    rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
  rw [List.length_append,List.length_cons] at len
  rw [List.foldl_append,List.foldl_cons] at hw fail
  by_cases e : b=a
  · subst b
    have := progress hf 0 u
    have := progress hf (f (u.foldl f 0) a) v
    have := hf (u.foldl f 0) a
    have eq : u.foldl f 0 = i := by omega
    rw [eq] at hw
    have := progress hf (f i a) v
    omega
  · rw [before _ _ 0 u (by omega),Nat.zero_add,he,show waitAt i a i b=i from
        if_pos ⟨rfl,e⟩] at fail
    have := slow i a i v
    omega

private lemma run_exact (f : Step) (w : Word)
    (h : ∀ (u : Word) a (v : Word), w=u++a::v → f u.length a = u.length+1) :
    w.foldl f 0 = w.length := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    have e := ih fun u b v hv => h u b (v++[a]) (by simp [hv])
    rw [List.foldl_append,e]
    simpa using h w a [] rfl

private lemma all_wait (f : Step) (hf : ∀ q a, q+1 ≤ f q a)
    (ha : 1 < f 0 0) (hb : 2 < f 1 1) (n : ℕ) (hn : 2 ≤ n) (w : Word)
    (hw : n ≤ w.length)
    (pass : ∀ i a, i<n → i+1 < f i a → w ∈ cut (waitAt i a) n) :
    w ∈ cut f (n+1) := by
  have le : w.length ≤ n := by
    have e := pass 0 0 (by omega) ha
    have g := pass 1 1 (by omega) hb
    change w.foldl (waitAt 0 0) 0 < n at e
    change w.foldl (waitAt 1 1) 0 < n at g
    match w with
    | [] => simp
    | [a] => simp; omega
    | a::b::v =>
      simp only [List.length_cons]
      by_cases h : a=0
      · subst a
        rw [List.foldl_cons,show waitAt 0 0 0 0=1 by decide,
          after _ _ _ _ (by decide),List.length_cons] at e
        omega
      by_cases j : b=0
      · subst b
        rw [List.foldl_cons,show waitAt 0 0 0 a=0 from if_pos ⟨rfl,h⟩,
          List.foldl_cons,show waitAt 0 0 0 0=1 by decide,after _ _ _ _ (by decide)] at e
        omega
      have j' : b=1 := (show ∀ z : Fin 2, z≠0 → z=1 by decide) b j
      subst b
      rw [List.foldl_cons,show waitAt 1 1 0 a=1 from if_neg (by simp),
        List.foldl_cons,show waitAt 1 1 1 1=2 by decide,after _ _ _ _ (by decide)] at g
      omega
  change w.foldl f 0 < n+1
  suffices w.foldl f 0 = w.length by omega
  apply run_exact
  rintro u a v rfl
  have hi : u.length<n := by rw [List.length_append,List.length_cons] at le; omega
  by_contra h
  have bad := pass u.length a hi (lt_of_le_of_ne (hf _ _) (Ne.symm h))
  change (u++a::v).foldl (waitAt u.length a) 0 < n at bad
  rw [trigger] at bad
  omega

end BinaryProgress
open BinaryProgress

theorem binary_progress_language_composite
    (n : ℕ) (f : ℕ → Fin 2 → ℕ) (hn : 2 ≤ n)
    (hf : ∀ q a, q+1 ≤ f q a) (ha : 1 < f 0 0) (hb : 2 < f 1 1) :
    let L : Language (Fin 2) := {w | w.foldl f 0 < n+1}
    (L : Set (List (Fin 2))).Finite ∧ L.IsRegular ∧ myhill_nerode_index L ≤ n+2 ∧
      (myhill_nerode_index L = n+2 → is_composite_language L) := by
  classical
  change (cut f (n+1) : Set Word).Finite ∧ (cut f (n+1)).IsRegular ∧
    myhill_nerode_index (cut f (n+1)) ≤ n+2 ∧
    (myhill_nerode_index (cut f (n+1)) = n+2 → is_composite_language (cut f (n+1)))
  let L := cut f (n+1)
  have mono : ∀ q a, q ≤ f q a := fun q a => (Nat.le_succ _).trans (hf q a)
  obtain ⟨reg,size⟩ := cut_size f mono (n+1)
  refine ⟨(List.finite_length_le Letter n).subset ?_,reg,size,?_⟩
  · intro w hw
    change w.foldl f 0 < n+1 at hw
    change w.length ≤ n
    have := progress hf 0 w
    omega
  intro idx
  let A : Set Word := {v | v.length < n ∧ v ∉ L}
  let B : Set (ℕ × Letter) := {p | p.1<n ∧ p.1+1 < f p.1 p.2}
  let F := fun p : ℕ × Letter => cut (waitAt p.1 p.2) n
  have af : A.Finite := (List.finite_length_lt Letter n).subset fun _ h => h.1
  have bf : B.Finite := ((Set.finite_Iio n).prod (Set.finite_univ (α := Letter))).subset
    fun p h => ⟨h.1,Set.mem_univ _⟩
  let T := (avoid '' A) ∪ (F '' B)
  have tf : T.Finite := (af.image avoid).union (bf.image F)
  let S := tf.toFinset
  have mem (M : Lang) : M ∈ S ↔ M ∈ T := Set.Finite.mem_toFinset tf
  refine ⟨reg,S,⟨F (0,0),(mem _).mpr (Or.inr ⟨(0,0),⟨by change 0<n; omega,ha⟩,rfl⟩)⟩,?_,?_⟩
  · intro M hM
    rw [idx]
    rcases (mem _).mp hM with ⟨v,hv,rfl⟩|⟨p,_,rfl⟩
    · obtain ⟨r,s⟩ := avoid_size v
      have h : v.length<n := hv.1
      exact ⟨r,by omega⟩
    · have slowMono : ∀ q a, q ≤ waitAt p.1 p.2 q a := by
        intro q a
        unfold waitAt
        split <;> omega
      obtain ⟨r,s⟩ := cut_size _ slowMono n
      exact ⟨r,s.trans_lt (Nat.lt_succ_self _)⟩
  · intro w
    constructor
    · intro hw M hM
      rcases (mem _).mp hM with ⟨v,hv,rfl⟩|⟨⟨i,a⟩,hi,rfl⟩
      · change ¬v <+: w
        rintro ⟨y,rfl⟩
        apply hv.2
        change v.foldl f 0 < n+1
        change (v++y).foldl f 0 < n+1 at hw
        rw [List.foldl_append] at hw
        exact lt_of_le_of_lt (growing mono _ _) hw
      · exact wait_sound f hf n i a hi.1 hi.2 w hw
    intro h
    by_cases hw : w.length<n
    · by_contra bad
      have a := h (avoid w) ((mem _).mpr (Or.inl ⟨w,⟨hw,bad⟩,rfl⟩))
      exact a (List.prefix_refl w)
    exact all_wait f hf ha hb n hn w (le_of_not_gt hw) fun i a hi hj =>
      h (F (i,a)) ((mem _).mpr (Or.inr ⟨(i,a),⟨hi,hj⟩,rfl⟩))
