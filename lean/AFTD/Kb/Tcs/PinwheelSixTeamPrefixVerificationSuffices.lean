import AFTD.Prelude
import AFTD.Kb.Tcs.PinwheelSixTeamPrefixCheck
import AFTD.Kb.Tcs.PinwheelSevenCalendarsForSixPeriodReduction
import AFTD.Kb.Tcs.PinwheelSevenCoreThresholdGap
import AFTD.Kb.Tcs.PinwheelTeamFoldPeriod
import AFTD.Kb.Tcs.PinwheelLargeSecondPeriodFirstFold
import AFTD.Kb.Tcs.PinwheelCoverSchedulable
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Rate
import AFTD.Kb.Tcs.G
import AFTD.Kb.GameTheoryEconomics.Strict

/-!
# pinwheel_six_team_prefix_verification_suffices

Topic: algorithms   Node: f72063e22fde

Provenance: helper lemma. Finite proof reduction for OP-2742, arXiv:2612.00099, Conjecture 8.1. AFTD experiments 48951 and 49041.

If the six-team prefix checker accepts each first period from 2 through 44, then every six-team instance above density 30221/24480, outside the leading 3/5 core and with all proper subfamilies and rounded folds below their arity-specific thresholds, has a covering schedule omitting one team.
-/

section
set_option autoImplicit false
namespace TemplateMatch2742

theorem embed {α : Type} [Fintype α] [DecidableEq α] (required : α → ℕ) {n : ℕ} (cap : Fin n → ℕ)
    (counts : ∀ j : Fin n,j.val+1 ≤ (Finset.univ.filter (fun i => required i ≤ cap j)).card) :
    ∃ e : Fin n ↪ α, ∀ j,required (e j) ≤ cap j := by
  induction n with
  | zero =>
    exact ⟨⟨Fin.elim0,fun i => Fin.elim0 i⟩,fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨e,small⟩ := ih (fun j => cap j.castSucc) (fun j => counts j.castSucc)
    let pool := Finset.univ.filter (fun i => required i ≤ cap (Fin.last n))
    let used := Finset.univ.map e
    have large : n+1 ≤ pool.card := counts (Fin.last n)
    have usedCard : used.card=n := by simp [used]
    have outside : ¬pool ⊆ used := by
      intro h
      have le := Finset.card_le_card h
      omega
    obtain ⟨v,pv,uv⟩ := Finset.not_subset.mp outside
    have fresh : v ∉ Set.range e := by
      rintro ⟨j,rfl⟩
      exact uv (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    refine ⟨Fin.Embedding.snoc e fresh,?_⟩
    intro j; refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.Embedding.coe_snoc] using (Finset.mem_filter.mp pv).2
    · intro i; simpa [Fin.Embedding.coe_snoc] using small i

theorem schedule {α : Type} [Fintype α] [DecidableEq α] (required : α → ℕ) {n : ℕ} (cap : Fin n → ℕ)
    (counts : ∀ j : Fin n,j.val+1 ≤ (Finset.univ.filter (fun i => required i ≤ cap j)).card)
    (known : pinwheel_cover_schedulable cap) :
    ∃ f : ℕ → α, ∀ t u, t < u → f t=f u → required (f t) ≤ u-t := by
  obtain ⟨e,small⟩:=embed required cap counts
  obtain ⟨f,spacing⟩:=known
  exact ⟨fun t=>e (f t),fun t u h eq => (small (f t)).trans (spacing t u h (e.injective eq))⟩

theorem team_count {ι : Type} [Fintype ι] [DecidableEq ι] (p x : ι→ℕ) (b : ℕ) :
    (Finset.univ.filter (fun u : (i : ι) × Fin (x i) => p u.1 ≤ b)).card =
      ∑ i,if p i ≤ b then x i else 0 := by
  classical
  rw [Finset.card_eq_sum_ones,Finset.sum_filter,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : p i ≤ b <;> simp [h]

theorem team_schedule {ι : Type} [Fintype ι] [DecidableEq ι] (p x : ι→ℕ) {n : ℕ} (cap : Fin n→ℕ)
    (counts : ∀ j : Fin n,j.val+1 ≤ ∑i,if p i ≤ cap j then x i else 0)
    (known : pinwheel_cover_schedulable cap) :
    ∃ f : ℕ → (i : ι) × Fin (x i), ∀ t u, t < u → f t=f u → p (f t).1 ≤ u-t := by
  apply schedule (fun u : (i : ι) × Fin (x i) => p u.1) cap _ known
  intro j; rw [team_count]; exact counts j
end TemplateMatch2742

namespace TemplateMatch2742
def sevenFits (C : ℕ → ℕ) : Prop :=
    (2 ≤ C 4 ∧ 4 ≤ C 8 ∧ 7 ≤ C 12) ∨
    (1 ≤ C 3 ∧ 2 ≤ C 4 ∧ 4 ≤ C 5 ∧ 5 ≤ C 8) ∨
    (3 ≤ C 5 ∧ 6 ≤ C 7 ∧ 7 ≤ C 15) ∨
    (1 ≤ C 4 ∧ 5 ≤ C 7 ∧ 8 ≤ C 14) ∨
    (1 ≤ C 4 ∧ 5 ≤ C 7 ∧ 7 ≤ C 9) ∨
    (1 ≤ C 4 ∧ 4 ≤ C 7 ∧ 5 ≤ C 10 ∧ 6 ≤ C 11 ∧ 9 ≤ C 16) ∨
    (1 ≤ C 4 ∧ 4 ≤ C 7 ∧ 6 ≤ C 9 ∧ 10 ≤ C 28)
theorem seven_cover {ι : Type} [Fintype ι] [DecidableEq ι] (p x : ι→ℕ)
    (h : sevenFits (fun b => ∑i,if p i ≤ b then x i else 0)) :
    ∃ f : ℕ → (i : ι) × Fin (x i), ∀ t u, t < u → f t=f u → p (f t).1 ≤ u-t := by
  classical
  let C (b : ℕ) := ∑i,if p i ≤ b then x i else 0
  change sevenFits C at h
  rcases h with h|h|h|h|h|h|h
  · rcases h with ⟨h0,h1,h2⟩
    apply team_schedule p x SevenTemplates2742.periods1 _ SevenTemplates2742.template1
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods1 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods1] <;> omega
  · rcases h with ⟨h0,h1,h2,h3⟩
    apply team_schedule p x SevenTemplates2742.periods2 _ SevenTemplates2742.template2
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods2 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods2] <;> omega
  · rcases h with ⟨h0,h1,h2⟩
    apply team_schedule p x SevenTemplates2742.periods3 _ SevenTemplates2742.template3
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods3 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods3] <;> omega
  · rcases h with ⟨h0,h1,h2⟩
    apply team_schedule p x SevenTemplates2742.periods4 _ SevenTemplates2742.template4
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods4 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods4] <;> omega
  · rcases h with ⟨h0,h1,h2⟩
    apply team_schedule p x SevenTemplates2742.periods5 _ SevenTemplates2742.template5
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods5 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods5] <;> omega
  · rcases h with ⟨h0,h1,h2,h3,h4⟩
    apply team_schedule p x SevenTemplates2742.periods6 _ SevenTemplates2742.template6
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods6 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods6] <;> omega
  · rcases h with ⟨h0,h1,h2,h3⟩
    apply team_schedule p x SevenTemplates2742.periods7 _ SevenTemplates2742.template7
    intro j
    change j.val+1 ≤ C (SevenTemplates2742.periods7 j)
    fin_cases j <;> norm_num [SevenTemplates2742.periods7] <;> omega
end TemplateMatch2742
end

section
set_option autoImplicit false
namespace SixTree2742

abbrev Pos (f : Fr) := 0 < f.d
noncomputable def val (f : Fr) : ℝ := (f.n:ℝ)/f.d
def Good (t : Team) := 0<t.2 ∧ t.2<t.1
theorem good_period {t : Team} (h : Good t) : 0<t.1 := h.1.trans h.2
theorem rate_pos {t : Team} (h : Good t) : Pos (rate t) := good_period h
theorem q_pos {a t : Team} (ha : Good a) (ht : Good t) : 0<q a t :=
  PinwheelFirstFold.qpos (good_period ha) ha.2 (good_period ht)
theorem plus_pos {a b : Fr} (ha : Pos a) (hb : Pos b) : Pos (plus a b) := Nat.mul_pos ha hb
theorem times_pos {a b : Fr} (ha : Pos a) (hb : Pos b) : Pos (times a b) := Nat.mul_pos ha hb
theorem val_nonneg (a : Fr) : 0≤val a := by unfold val; positivity
theorem plus_val {a b : Fr} (ha : Pos a) (hb : Pos b) : val (plus a b)=val a+val b := by
  have h : (a.d:ℝ)≠0 := by exact_mod_cast ha.ne'
  have k : (b.d:ℝ)≠0 := by exact_mod_cast hb.ne'
  simp only [val,plus,Nat.cast_add,Nat.cast_mul]
  field_simp <;> ring
theorem times_val (a b : Fr) : val (times a b)=val a*val b := by
  simp only [val,times,Nat.cast_mul,div_mul_div_comm]
theorem less_iff {a b : Fr} (ha : Pos a) (hb : Pos b) : less a b=true ↔ val a<val b := by
  have h : (0:ℝ)<a.d := by exact_mod_cast ha
  have k : (0:ℝ)<b.d := by exact_mod_cast hb
  rw [val,val,div_lt_div_iff₀ h k]; simp only [less,decide_eq_true_eq]; exact_mod_cast Iff.rfl
theorem lim_pos (k : ℕ) : Pos (lim k) := by
  rcases k with _|k <;> try decide
  iterate 5 (rcases k with _|k <;> try decide)
  change 0 < 24480
  decide
theorem lim_val (k : ℕ) (h : k≤6) : val (lim k)=PinwheelGap.C k := by
  interval_cases k <;> norm_num [lim,val,PinwheelGap.C,Finset.sum_range_succ]
theorem lim_mono {i j : ℕ} (h : i≤j) (hj : j≤6) : val (lim i)≤val (lim j) := by
  have hi : i≤6 := h.trans hj
  interval_cases j <;> interval_cases i <;> first | omega | norm_num [val,lim]
theorem sum_pos (f : Team→Fr) (ts : List Team) (h : ∀ t∈ts,Pos (f t)) : Pos (sum f ts) := by
  induction ts with
  | nil => exact Nat.zero_lt_one
  | cons t ts ih => exact plus_pos (h _ (.head _)) (ih (fun _ ht => h _ (.tail _ ht)))
theorem sum_val (f : Team→Fr) (ts : List Team) (h : ∀ t∈ts,Pos (f t)) :
    val (sum f ts)=(ts.map (fun t=>val (f t))).sum := by
  induction ts with
  | nil => norm_num [sum,val]
  | cons t ts ih =>
    have tail := fun u (hu : u∈ts) => h u (.tail t hu)
    simp only [sum,List.map_cons,List.sum_cons,plus_val (h _ (.head _)) (sum_pos f ts tail),ih tail]
theorem gain_pos {a : Team} {m : ℕ} (ha : Good a) (hm : 0 < m) : Pos (gain a m) :=
  Nat.mul_pos (good_period ha) hm
theorem gain_strict {a : Team} {m : ℕ} (ha : Good a) (hm : 0 < m) : 0 < val (gain a m) := by
  have nu : 0 < (gain a m).n := Nat.add_pos_left (Nat.mul_pos (Nat.sub_pos_of_lt ha.2) hm) _
  exact div_pos (by exact_mod_cast nu) (by exact_mod_cast gain_pos ha hm)
theorem weighted {a t : Team} {m : ℕ} (ha : Good a) (ht : Good t) (hm : 0 < m) (bound : m≤t.1) :
    val (rate t) ≤ val (gain a m)*val (fracAfter a t) := by
  have ap := good_period ha
  have tp := good_period ht
  have qp := q_pos ha ht
  have eq : t.1*(a.1-a.2)+a.1-1=t.1*(a.1-a.2)+(a.1-1) := by omega
  have qr : q a t*a.1 ≤ t.1*(a.1-a.2)+(a.1-1) := by
    rw [←eq]; exact Nat.div_mul_le_self _ _
  have ineq : q a t*(a.1*m) ≤ ((a.1-a.2)*m+(a.1-1))*t.1 := by
    calc
      _ = (q a t*a.1)*m := by ring
      _ ≤ (t.1*(a.1-a.2)+(a.1-1))*m := Nat.mul_le_mul_right _ qr
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (a.1-1) bound]
  have den : 0<a.1*m := Nat.mul_pos ap hm
  have ratio : (q a t:ℝ)/t.1 ≤ val (gain a m) := by
    apply (div_le_div_iff₀ (by exact_mod_cast tp) (by exact_mod_cast den)).mpr
    exact_mod_cast ineq
  have cancel : val (rate t) = ((q a t:ℝ)/t.1)*val (fracAfter a t) := by
    have : (q a t:ℝ)≠0 := by exact_mod_cast qp.ne'
    simp only [val,rate,fracAfter]; field_simp
  rw [cancel]; exact mul_le_mul_of_nonneg_right ratio (val_nonneg _)

end SixTree2742
end

section
set_option autoImplicit false
namespace SixTree2742

abbrev I := Fin 6
def ix (n : ℕ) : I := ⟨n%6,Nat.mod_lt _ (by decide)⟩
def inds : ℕ → List I
  | 0 => []
  | n+1 => ix n :: inds n
def teams (p x : I → ℕ) (i : I) : Team := (p i,x i)
def pref (p x : I → ℕ) (n : ℕ) := (inds n).map (teams p x)
theorem inds_len (n : ℕ) : (inds n).length=n := by induction n <;> simp_all [inds]
theorem inds_exact (n : ℕ) (h : n≤6) : (inds n).Nodup ∧ (∀ j : I, j∈inds n ↔ j.val<n) := by
  interval_cases n <;> decide +kernel
theorem set_exact (n : ℕ) (h : n≤6) (j : I) : j∈(inds n).toFinset ↔ j.val<n := by
  rw [List.mem_toFinset]; exact (inds_exact n h).2 j
theorem nodup_clean : (l : List ℕ) → l.eraseDups.Nodup
  | [] => by simp
  | a::l => by
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],nodup_clean _⟩
termination_by l => l.length
decreasing_by
  have h := List.length_filter_le (fun b => !b == a) l
  simp; omega
theorem distinct_card (l : List ℕ) : distinct l=l.toFinset.card := by
  have he : l.eraseDups.toFinset=l.toFinset := by ext; simp [List.mem_eraseDups]
  rw [distinct,←List.toFinset_card_of_nodup (nodup_clean l),he]

theorem sum_indices (f : Team→Fr) (T : I→Team) {l : List I} (hl : l.Nodup)
    (ok : ∀j∈l,Pos (f (T j))) :
    val (sum f (l.map T)) = ∑ j∈l.toFinset,val (f (T j)) := by
  rw [sum_val f _ (by simpa using ok),List.sum_toFinset _ hl,List.map_map]
  rfl
theorem others_eq (p x : I→ℕ) (mon : StrictMono p) (i : I) (l : List I) :
    others (teams p x i) (l.map (teams p x)) = (l.filter (fun j=> j != i)).map (teams p x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a=i
    · subst a; simpa [others,teams] using ih
    · have h' : p a≠p i := fun eq=>h (mon.injective eq)
      simpa [others,teams,h,h'] using congrArg (List.cons (teams p x a)) ih
theorem erased (i : I) (l : List I) : (l.filter (· != i)).toFinset=l.toFinset.erase i := by
  ext j; simp [and_comm]
theorem mapped_set {α β : Type} [DecidableEq α] [DecidableEq β] (l : List α) (f : α→β) :
    (l.map f).toFinset=l.toFinset.image f := by ext; simp
theorem within_eq (p x : I→ℕ) {l : List I} (hl : l.Nodup) (b : ℕ) :
    within (l.map (teams p x)) b=∑j∈l.toFinset, if p j≤b then x j else 0 := by
  rw [List.sum_toFinset _ hl]; simp [within,List.map_map,teams,Function.comp_def] <;> rfl
theorem fits_iff (ts : List Team) : fits ts=true ↔ TemplateMatch2742.sevenFits (within ts) := by
  simp only [fits,TemplateMatch2742.sevenFits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  simp only [and_assoc,or_assoc]
theorem seven_mono (C D : ℕ → ℕ) (h : ∀b,C b≤D b) (hh : TemplateMatch2742.sevenFits C) :
    TemplateMatch2742.sevenFits D := by
  rcases hh with w|w|w|w|w|w|w
  · obtain ⟨w0,w1,w2⟩ := w
    left
    exact ⟨w0.trans (h 4),w1.trans (h 8),w2.trans (h 12)⟩
  · obtain ⟨w0,w1,w2,w3⟩ := w
    right; left
    exact ⟨w0.trans (h 3),w1.trans (h 4),w2.trans (h 5),w3.trans (h 8)⟩
  · obtain ⟨w0,w1,w2⟩ := w
    right; right; left
    exact ⟨w0.trans (h 5),w1.trans (h 7),w2.trans (h 15)⟩
  · obtain ⟨w0,w1,w2⟩ := w
    right; right; right; left
    exact ⟨w0.trans (h 4),w1.trans (h 7),w2.trans (h 14)⟩
  · obtain ⟨w0,w1,w2⟩ := w
    right; right; right; right; left
    exact ⟨w0.trans (h 4),w1.trans (h 7),w2.trans (h 9)⟩
  · obtain ⟨w0,w1,w2,w3,w4⟩ := w
    right; right; right; right; right; left
    exact ⟨w0.trans (h 4),w1.trans (h 7),w2.trans (h 10),w3.trans (h 11),w4.trans (h 16)⟩
  · obtain ⟨w0,w1,w2,w3⟩ := w
    right; right; right; right; right; right; exact ⟨w0.trans (h 4),w1.trans (h 7),w2.trans (h 9),w3.trans (h 28)⟩
def CanDrop (p x : I→ℕ) := ∃ (i : I) (f : ℕ → (Σ j : {j : I // j≠i}, Fin (x j.val))),
      ∀ t u, t<u → f t=f u → p (f t).1.val ≤ u-t

theorem fits_implies_drop (p x : I→ℕ) {l : List I} (hl : l.Nodup) (proper : l.toFinset ≠ Finset.univ)
    (yes : fits (l.map (teams p x))=true) : CanDrop p x := by
  classical
  obtain ⟨i,hi⟩ : ∃i : I,i∉l.toFinset := by by_contra! hn; exact proper (Finset.eq_univ_of_forall hn)
  refine ⟨i,TemplateMatch2742.seven_cover (fun j : {j : I // j≠i}=>p j) (fun j=>x j) ?_⟩
  apply seven_mono _ _ _ ((fits_iff _).mp yes)
  intro b
  rw [within_eq p x hl]
  have sub : l.toFinset ⊆ Finset.univ.erase i := by intro j hj; exact Finset.mem_erase.mpr ⟨fun he=>hi (he ▸ hj),Finset.mem_univ _⟩
  calc
    _ ≤ ∑ j∈Finset.univ.erase i,if p j≤b then x j else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (by intros;omega)
    _ = _ := Finset.sum_subtype _ (by simp) _
end SixTree2742
end

section
set_option autoImplicit false
namespace SixTree2742

structure Hyp (p x : I→ℕ) : Prop where
  mon : StrictMono p
  two : ∀i,2≤p i
  pos : ∀i,0<x i ∧ x i<p i
  total : (30221:ℝ)/24480≤∑i,(x i:ℝ)/p i
  noncore : ¬ (p 0=3 ∧ x 0=1 ∧ p 1=5 ∧ x 1=3)
  proper : ∀s : Finset I,s.Nonempty → s≠Finset.univ →
    (∑i∈s,(x i:ℝ)/p i)<PinwheelGap.C s.card
  failed : ∀i : I, let s := Finset.univ.erase i
                     let f := fun j=>pinwheel_team_fold_period (p i) (x i) (p j)
                     (∑j∈s,(x j:ℝ)/f j)<PinwheelGap.C (s.image f).card

variable {p x : I→ℕ}
theorem good (F : Hyp p x) (i : I) : Good (teams p x i) := F.pos i
theorem raw_pos (F : Hyp p x) (l : List I) : Pos (sum rate (l.map (teams p x))) :=
  sum_pos _ _ (by simpa using (fun (i : I) (_ : i∈l) => rate_pos (good F i)))
theorem row_facts (F : Hyp p x) {l : List I} (hl : l.Nodup) (i : I) (r : ℕ) :
    let t := teams p x
    let f := fun j => q (t i) (t j)
    let s := l.toFinset.erase i
    let row := row r (t i) (l.map t)
    Pos row.fixed ∧ val row.fixed = ∑j∈s,(x j:ℝ)/f j ∧ row.cap=lim (r+(s.image f).card) := by
  dsimp only
  rw [row,others_eq _ _ F.mon]
  have hgood (j : I) (_ : j∈l.filter (· != i)) : Pos (fracAfter (teams p x i) (teams p x j)) :=
    q_pos (good F i) (good F j)
  refine ⟨sum_pos _ _ (by intro t hit; obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hit; exact hgood j hj),?_,?_⟩
  · rw [sum_indices _ _ (hl.filter _) hgood,erased]; rfl
  · rw [List.map_map,distinct_card,mapped_set,erased]; rfl

theorem prefix_pass (F : Hyp p x) {l : List I} (hl : l.Nodup) {i : I} (hi : i∈l)
    {m : ℕ} (hm : 0 < m) (lower : ∀ j : I,j∉l → m≤p j) :
    pass (sum rate (l.map (teams p x))) m (row (6-l.length) (teams p x i) (l.map (teams p x)))=true := by
  classical
  let t := teams p x
  let pivot := t i
  let S := l.toFinset
  let U := Finset.univ \ S
  let A := S.erase i
  let B := Finset.univ.erase i
  let f := fun j=>q pivot (t j)
  let raw := sum rate (l.map t)
  let r := row (6-l.length) pivot (l.map t)
  let g := gain pivot m
  let d (j : I) := (x j:ℝ)/p j
  let e (j : I) := (x j:ℝ)/f j
  have inS : i∈S := List.mem_toFinset.mpr hi
  have hcard : S.card=l.length := List.toFinset_card_of_nodup hl
  have ucard : U.card=6-l.length := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    change (Finset.univ \ S).card=6-l.length
    simp only [Finset.card_univ,Fintype.card_fin,hcard] at h; omega
  have comb : A∪U=B := by ext j; simp [A,U,B]; by_cases h : j=i <;> by_cases k : j∈S <;> aesop
  have dis : Disjoint A U := by apply Finset.disjoint_left.mpr; intro j ja ju; exact (Finset.mem_sdiff.mp ju).2 (Finset.mem_erase.mp ja).2
  have part : S∪U=Finset.univ := by ext j; simp [U]
  have dis0 : Disjoint S U := by apply Finset.disjoint_left.mpr; intro j js ju; exact (Finset.mem_sdiff.mp ju).2 js
  have hcap : (B.image f).card≤(6-l.length)+(A.image f).card := by
    rw [←comb,Finset.image_union,←ucard]
    have h := Finset.card_union_le (A.image f) (U.image f)
    have h' : (U.image f).card≤U.card := Finset.card_image_le
    omega
  obtain ⟨frpos,frval,rcap⟩ := row_facts F hl i (6-l.length)
  change Pos r.fixed at frpos
  change val r.fixed=∑j∈A,e j at frval
  change r.cap=lim (6-l.length+(A.image f).card) at rcap
  have images : (A.image f).card≤l.length := by
    calc
      _≤A.card:=Finset.card_image_le
      _≤S.card:=Finset.card_le_card (Finset.erase_subset _ _)
      _=l.length:=hcard
  have len : l.length≤6 := by rw [←hcard]; simpa using Finset.card_le_univ S
  have capped : 6-l.length+(A.image f).card≤6 := by omega
  have upper : (∑j∈B,e j)<val r.cap := by
    have ff := F.failed i
    change (∑j∈B,e j)<PinwheelGap.C (B.image f).card at ff
    rw [←lim_val _ (hcap.trans capped)] at ff
    rw [rcap]; exact ff.trans_le (lim_mono hcap capped)
  have upper' : val r.fixed+(∑j∈U,e j)<val r.cap := by
    rw [frval,←Finset.sum_union dis,comb]; exact upper
  have rv : val raw=∑j∈S,d j := sum_indices _ _ hl (fun j _=>rate_pos (good F j))
  have total : val target ≤ val raw+(∑j∈U,d j) := by
    rw [rv,←Finset.sum_union dis0,part]; exact F.total
  have ww : (∑j∈U,d j) ≤ val g*(∑j∈U,e j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact weighted (good F i) (good F j) hm (lower j fun mem=>(Finset.mem_sdiff.mp hj).2 (List.mem_toFinset.mpr mem))
  have kg : 0 < val g := gain_strict (good F i) hm
  have spare : val r.fixed<val r.cap := by
    have hz : 0≤∑j∈U,e j := Finset.sum_nonneg (fun j _=>by dsimp [e]; positivity)
    linarith only [hz,upper']
  have strict := mul_lt_mul_of_pos_left upper' kg
  change (less r.fixed r.cap && less (plus target (times g r.fixed)) (plus raw (times g r.cap))) = true
  have gp : Pos g := gain_pos (good F i) hm
  have rp : Pos r.cap := rcap ▸ lim_pos _
  have dp : Pos raw := raw_pos F l
  have tp : Pos target := lim_pos 6
  rw [Bool.and_eq_true,less_iff frpos rp,
      less_iff (plus_pos tp (times_pos gp frpos)) (plus_pos dp (times_pos gp rp)),
      plus_val tp (times_pos gp frpos),plus_val dp (times_pos gp rp),times_val,times_val]
  exact ⟨spare,by nlinarith only [strict,total,ww]⟩
end SixTree2742
end

section
set_option autoImplicit false
set_option maxRecDepth 8000
namespace SixTree2742
variable {p x : I→ℕ}
theorem first_small (F : Hyp p x) : p 0 < 45 := by
  by_contra! big
  let a := teams p x 0
  have ga := good F 0
  have h := prefix_pass F (l:=[(0:I)]) (i:=0) (by simp) (by simp) (m:=45) (by decide)
     (fun j _=>big.trans (F.mon.monotone (Fin.zero_le j)))
  change pass (plus (rate a) ⟨0,1⟩) 45 (row 5 a [a])=true at h
  have re : row 5 a [a] = ⟨a,⟨0,1⟩,lim 5⟩ := by simp [row,others,sum,distinct]
  rw [re] at h
  let g:=gain a 45
  have gp : Pos g := gain_pos ga (by decide)
  have rp : Pos (rate a) := rate_pos ga
  have zz : Pos ⟨0,1⟩ := by decide
  unfold pass at h
  have up := (Bool.and_eq_true_iff.mp h).2
  change less (plus target (times g ⟨0,1⟩)) (plus (plus (rate a) ⟨0,1⟩) (times g (lim 5)))=true at up
  have tp : Pos target := lim_pos 6
  rw [less_iff (plus_pos tp (times_pos gp zz))
    (plus_pos (plus_pos rp zz) (times_pos gp (lim_pos 5))),
    plus_val tp (times_pos gp zz),plus_val (plus_pos rp zz) (times_pos gp (lim_pos 5)),
    plus_val rp zz,times_val,times_val] at up
  have gp0 := good_period ga
  have den : (0:ℝ)<a.1 := by exact_mod_cast gp0
  have aa : 1 ≤ a.1 := good_period (t:=a) ga
  have xx : a.2≤a.1 := ga.2.le
  have le : val g≤1-val (rate a)+1/45 := by
    dsimp [g,gain,val,rate]
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub xx,Nat.cast_sub aa]
    push_cast; field_simp; linarith
  have nneg := val_nonneg (rate a)
  rw [show val target=(30221:ℝ)/24480 by norm_num [val,target,lim],
    show val (lim 5)=(869:ℝ)/720 by norm_num [val,lim],
    show val ⟨0,1⟩=0 by norm_num [val]] at up
  linarith only [up,le,nneg]

theorem not_core (F : Hyp p x) {n : ℕ} (hn : n≤6) : pref p x n ≠ core := by
  intro eq
  have len := congrArg List.length eq
  simp [pref,core,inds_len] at len
  subst n
  change [teams p x 1,teams p x 0]=[(5,3),(3,1)] at eq
  simp only [List.cons.injEq,teams,Prod.mk.injEq,and_true] at eq
  exact F.noncore ⟨eq.2.1,eq.2.2,eq.1.1,eq.1.2⟩

theorem not_terminal (F : Hyp p x) {n : ℕ} (hn : n≤6) : pref p x n ≠ terminal := by
  intro eq
  have len := congrArg List.length eq
  simp [pref,terminal,inds_len] at len
  subst n
  change [teams p x 4,teams p x 3,teams p x 2,teams p x 1,teams p x 0]=[(17,1),(9,1),(5,1),(3,1),(2,1)] at eq
  simp only [List.cons.injEq,teams,Prod.mk.injEq,and_true] at eq
  obtain ⟨⟨p4,x4⟩,⟨p3,x3⟩,⟨p2,x2⟩,⟨p1,x1⟩,p0,x0⟩ := eq
  have s6 (f : I→ℝ) : ∑i,f i=f 0+f 1+f 2+f 3+f 4+f 5 := by
    rw [show (Finset.univ : Finset I)={0,1,2,3,4,5} by decide]
    simp [Finset.sum_insert,add_assoc]
  have total := F.total
  rw [s6] at total
  norm_num [x0,p0,x1,p1,x2,p2,x3,p3,x4,p4] at total
  have dpos : 0<p 5 := (F.pos 5).1.trans (F.pos 5).2
  have z : (1:ℝ)/32≤(x 5:ℝ)/p 5 := by linarith only [total]
  have ip : p 5≤32*x 5 := by
    have k := (div_le_div_iff₀ (by norm_num : (0:ℝ)<32) (by exact_mod_cast dpos)).mp z
    exact_mod_cast (by simpa [mul_comm] using k : (p 5:ℝ)≤(32:ℝ)*x 5)
  let q5 := pinwheel_team_fold_period 2 1 (p 5)
  have qr : q5=(p 5+1)/2 := by simp [q5,pinwheel_team_fold_period]
  have qp : 0 < q5 := by rw [qr]; omega
  have qt : q5≤16*x 5 := by rw [qr]; omega
  have tail : (1:ℝ)/16≤(x 5:ℝ)/q5 := by
    apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast qp)).mpr
    simpa [mul_comm] using (show (q5:ℝ)≤16*x 5 by exact_mod_cast qt)
  let s:=Finset.univ.erase (0:I)
  let f:=fun j=>pinwheel_team_fold_period (p 0) (x 0) (p j)
  have cap : (s.image f).card≤5 :=
    (Finset.card_image_le).trans (by decide : s.card≤5)
  have miss := F.failed 0
  change (∑j∈s,(x j:ℝ)/f j)<PinwheelGap.C (s.image f).card at miss
  rw [←lim_val _ (by omega)] at miss
  have miss' := miss.trans_le (lim_mono cap (by decide))
  have es : s={1,2,3,4,5} := by decide
  rw [es] at miss'
  have e5 (z : I→ℝ) : ∑j∈({1,2,3,4,5}:Finset I),z j=z 1+z 2+z 3+z 4+z 5 := by
    simp [Finset.sum_insert,add_assoc]
  rw [e5] at miss'
  norm_num [f,p0,x0,p1,x1,p2,x2,p3,x3,p4,x4,val,lim,pinwheel_team_fold_period] at miss'
  dsimp [q5,pinwheel_team_fold_period] at tail
  norm_num at tail
  linarith only [miss',tail]
end SixTree2742
end

section
set_option autoImplicit false
namespace SixTree2742
variable {p x : I→ℕ}
theorem hint_pos (v : Fr) (r : Row) : 0 < hint v r := by
  unfold hint; split
  · decide
  · dsimp only; split <;> omega
theorem endpoint_pos (v : Fr) (rs : List Row) : 0<endpoint v rs := by
  suffices ∀(b : ℕ),0<b → 0<rs.foldl (fun m r=>min m (hint v r)) b by exact this 72 (by decide)
  induction rs with
  | nil => exact fun b hb=>hb
  | cons r rs ih => exact fun b hb=>ih _ (lt_min hb (hint_pos _ _))
theorem ix_value {n : ℕ} (h : n<6) : (ix n).val=n := Nat.mod_eq_of_lt h
theorem top_lt (p x : I→ℕ) (mon : StrictMono p) {n : ℕ} (hn : 0<n) (hn' : n<6) :
    top (pref p x n) < p (ix n) := by
  cases n with
  | zero => omega
  | succ n =>
    change p (ix n)<p (ix (n+1))
    apply mon
    change (ix n).val<(ix (n+1)).val
    rw [ix_value (by omega : n<6),ix_value hn']; omega
theorem nodrop_walk (F : Hyp p x) (bad : ¬CanDrop p x) (r n : ℕ) (size : n+r=6) (positive : 0<n) :
    walk r (pref p x n)=true → False := by
  classical
  induction r generalizing n with
  | zero =>
    have en : n=6 := by omega
    subst n
    let l:=inds 6
    let T:=teams p x
    let ts:=l.map T
    have nd : l.Nodup := (inds_exact 6 (by decide)).1
    have full : l.toFinset=Finset.univ := by decide
    have dl : less (sum rate ts) target=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have v := (less_iff (raw_pos F l) (b:=target) (lim_pos 6)).mp h
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j)),full] at v
      exact (not_lt_of_ge F.total) v
    have foldok : (ts.any (fun a=>let rr:=row 0 a ts; !less rr.fixed rr.cap))=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨a,hm,vi⟩:=List.any_eq_true.mp h
      obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hm
      have hh:=prefix_pass F nd hi (m:=1) (by decide) (fun j _ => (by have := F.two j; omega))
      change pass _ 1 (row 0 (T i) ts)=true at hh
      have ss:= (Bool.and_eq_true_iff.mp hh).1
      change (!less (row 0 (T i) ts).fixed (row 0 (T i) ts).cap)=true at vi
      simp [ss] at vi
    have noCalendar : ts.any (fun a=>fits (others a ts))=false := by
      apply Bool.eq_false_iff.mpr
      intro h
      obtain ⟨a,hm,fit⟩:=List.any_eq_true.mp h
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hm
      change fits (others (teams p x i) (l.map (teams p x)))=true at fit
      rw [others_eq _ _ F.mon] at fit
      apply bad (fits_implies_drop _ _ (nd.filter _) _ fit)
      rw [erased,full]; intro eq
      have hi : i∈(Finset.univ : Finset I).erase i := by rw [eq]; exact Finset.mem_univ i
      simpa using hi
    intro yes
    change ((less (sum rate ts) target || ts.any (fun a => let rr:=row 0 a ts; !less rr.fixed rr.cap)) || ts.any (fun a=>fits (others a ts)))=true at yes
    simp only [dl,foldok,noCalendar,Bool.false_or,Bool.false_eq_true] at yes
  | succ r ih =>
    have nn : n<6 := by omega
    let l:=inds n
    let T:=teams p x
    let ts:=l.map T
    let v:=sum rate ts
    let rows:=ts.map (fun z=>row (r+1) z ts)
    let b:=endpoint v rows
    let low:=top ts+1
    let i:=ix n
    have nd : l.Nodup := (inds_exact n nn.le).1
    have llen : l.length=n := inds_len n
    have card : l.toFinset.card=n := (List.toFinset_card_of_nodup nd).trans llen
    have ne : l.toFinset≠Finset.univ := by intro eq; rw [eq] at card; simp at card; omega
    have rawlt : less v (lim ts.length)=true := by
      apply (less_iff (raw_pos F l) (lim_pos _)).mpr
      have nh : l.toFinset.Nonempty := Finset.card_pos.mp (card ▸ positive)
      have h:=F.proper l.toFinset nh ne
      rw [sum_indices _ _ nd (fun j _=>rate_pos (good F j))]
      have tl : ts.length=n := by simp [ts,llen]
      rw [tl,lim_val _ nn.le,←card]; exact h
    have ncore : (ts==core)=false := by change (pref p x n == core)=false; simpa using not_core F nn.le
    have nterm : (ts==terminal)=false := by change (pref p x n == terminal)=false; simpa using not_terminal F nn.le
    have nfit : fits ts=false := Bool.eq_false_iff.mpr (fun fit=>bad (fits_implies_drop _ _ nd ne fit))
    have ll : low≤p i := top_lt p x F.mon positive nn
    have allAt (m : ℕ) (hm : 0 < m) (sm : m≤p i) : rows.all (pass v m)=true := by
      apply List.all_eq_true.mpr
      intro rr hit
      obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hit
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp ht
      have eq : 6-l.length=r+1 := by omega
      rw [←eq]
      apply prefix_pass F nd hj hm
      intro k hk
      have kk := (inds_exact n nn.le).2 k
      have le : i≤k := by change (ix n).val≤k.val; rw [ix_value nn]; by_contra! h; exact hk (kk.mpr h)
      exact sm.trans (F.mon.monotone le)
    intro yes
    rw [walk] at yes
    change ((!less v (lim ts.length) || ts==core || ts==terminal) ||
      ((!rows.all (pass v low) || fits ts) ||
      (!(rows.all (pass v b)) && (List.range (b-low)).all fun k =>
        (List.range (low+k-1)).all fun j=>walk r ((low+k,j+1)::ts))))=true at yes
    have lowOk:=allAt low (Nat.zero_lt_succ _) ll
    simp only [rawlt,ncore,nterm,nfit,lowOk,Bool.not_true,Bool.false_or,Bool.and_eq_true] at yes
    have pb : p i<b := by
      by_contra! large
      have each:=allAt b (endpoint_pos _ _) large
      simp [each] at yes
    have klt : p i-low<b-low := by omega
    have yy:=List.all_eq_true.mp yes.2 _ (List.mem_range.mpr klt)
    have plus : low+(p i-low)=p i := by omega
    rw [plus] at yy
    have bounds:=F.pos i
    have jlt : x i-1<p i-1 := by omega
    have child:=List.all_eq_true.mp yy _ (List.mem_range.mpr jlt)
    rw [show x i-1+1=x i by omega] at child
    exact ih (n+1) (by omega) (by omega) child

theorem conclusion (F : Hyp p x) (cert : ∀z,2≤z → z<45 → root z=true) : CanDrop p x := by
  by_contra bad
  have no:=nodrop_walk F bad 5 1 (by decide) (by decide)
  have rr:=cert _ (F.two 0) (first_small F)
  have hx:=F.pos 0
  have jlt : x 0-1<p 0-1 := by omega
  have check:=List.all_eq_true.mp rr _ (List.mem_range.mpr jlt)
  rw [show x 0-1+1=x 0 by omega] at check
  exact no check
end SixTree2742
end

theorem pinwheel_six_team_prefix_verification_suffices (cert : ∀ z : ℕ, 2 ≤ z → z < 45 → pinwheel_six_team_prefix_check z = true) (a x : Fin 6 → ℕ) (ha : StrictMono a)
    (hp : ∀ i, 2 ≤ a i) (hx : ∀ i, 0 < x i ∧ x i < a i)
    (target : (30221 : ℝ)/24480 ≤ ∑ i, (x i : ℝ)/a i)
    (noncore : ¬ (a 0=3 ∧ x 0=1 ∧ a 1=5 ∧ x 1=3))
    (proper : ∀ s : Finset (Fin 6), s.Nonempty → s≠Finset.univ →
      (∑ j∈s, (x j : ℝ)/a j) < PinwheelGap.C s.card)
    (failed : ∀ i : Fin 6,
      let s := Finset.univ.erase i
      let q := fun j => pinwheel_team_fold_period (a i) (x i) (a j)
      (∑ j∈s, (x j : ℝ)/q j) < PinwheelGap.C (s.image q).card) :
    ∃ (i : Fin 6) (f : ℕ → (Σ j : {j : Fin 6 // j≠i}, Fin (x j.val))),
      ∀ t u, t<u → f t=f u → a (f t).1.val ≤ u-t := by
  exact SixTree2742.conclusion ⟨ha,hp,hx,target,noncore,proper,failed⟩ cert
