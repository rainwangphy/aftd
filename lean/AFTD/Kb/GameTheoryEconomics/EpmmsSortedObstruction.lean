import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsOkOfValue
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeWithSpare
import AFTD.Kb.GameTheoryEconomics.EpmmsSortPair
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitUnanimousPrices
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeTwoTraps
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeDichotomy
import AFTD.Kb.GameTheoryEconomics.EpmmsSplitThreeCrossing
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# epmms_sorted_obstruction

Topic: fair_division   Node: 03bb8e57c360

Provenance: helper lemma. Helper for OP-3130. Compare arXiv:2612.06515 Section 6 and arXiv:2612.28336 Section 3. Insertion by two alternative deletions.

Let four distinct voters a,b,c,i and four bundles A,B,X,Y be given, with the bundles partitioning all goods and A and B acceptable to a and b respectively. If neither split piece can be left out while giving each of a,b,c an acceptable bundle, there is a nonnegative instance of the same size with a pair of trapped voters and reciprocal prices, where every voter has the same weak order within each of the two split pieces and within the union of the other two bundles.
-/

set_option maxHeartbeats 3500000
open E3130 Finset E3130.Spare E3130.Obstacle
namespace E3130.Ordering
variable {m n : ℕ} {u v : Fin n → Fin m → ℝ} {a b c i : Fin n} {A B C X Y : Goods m}
  {g h : Fin m}

def grouped (X Y : Goods m) (g h : Fin m) := (g ∈ X ↔ h ∈ X) ∧ (g ∈ Y ↔ h ∈ Y)

def sortedIn (u : Fin n → Fin m → ℝ) (X Y : Goods m) :=
  ∀ g h, g < h → grouped X Y g h → ∀ j, u j g ≤ u j h

noncomputable def score (v : Fin m → ℝ) : ℝ := ∑ j, (j.val : ℝ) * v j

lemma gain (gh : g < h) (rev : u a h < u a g) :
    score (u a) < score (comparePair u g h a) := by
  have m1 := mem_univ g
  have m2 := mem_erase.mpr ⟨gh.ne',mem_univ h⟩
  have id (j) (hj : j ∈ (univ.erase g).erase h) :
      (j.val : ℝ) * u a j = (j.val : ℝ) * comparePair u g h a j := by
    simp only [mem_erase] at hj
    simp [comparePair,rev.not_ge,Equiv.swap_apply_of_ne_of_ne hj.2.1 hj.1]
  unfold score
  rw [← add_sum_erase _ _ m1,← add_sum_erase _ _ m1,← add_sum_erase _ _ m2,
    ← add_sum_erase _ _ m2,sum_congr rfl id]
  have lt : (g.val : ℝ) < h.val := by exact_mod_cast (show g.val < h.val from gh)
  have := mul_pos (sub_pos.mpr lt) (sub_pos.mpr rev)
  simp only [comparePair,if_neg rev.not_ge,Equiv.swap_apply_left,Equiv.swap_apply_right]
  linarith

lemma gainAll (gh : g < h) (rev : u a h < u a g) :
    (∑ j, score (u j)) < ∑ j, score (comparePair u g h j) := by
  apply sum_lt_sum
  · intro j _
    rcases le_or_gt (u j g) (u j h) with e|e
    · simp [score,comparePair,e]
    exact (gain gh e).le
  exact ⟨a,mem_univ _,gain gh rev⟩

lemma pivot (hu : ∀ k j, 0 ≤ u k j) (t : grouped X Y g h)
    (r : drawn u a X Y A B) : ∃ P Q, drawn (comparePair u g h) a X Y P Q := by
  have nn (k j) : 0 ≤ comparePair u g h k j := by unfold comparePair; split <;> apply hu
  by_cases low : u a g ≤ u a h
  · have eq : comparePair u g h a = u a := by funext j; simp [comparePair,low]
    refine ⟨A,B,r.1,?_,?_⟩
    · simpa [takes,eq] using r.2.1
    simpa [takes,eq] using r.2.2
  let e := Equiv.swap g h
  have tr (D) (w : takes u a D) : takes (comparePair u g h) a (Relabel e D) :=
    move _ nn w (by simp [comparePair,low,e]) (by simp [comparePair,low,e])
  refine ⟨_,_,?_,tr A r.2.1,tr B r.2.2⟩
  have mem (z : Fin m) (D : Goods m) : z ∈ Relabel e D ↔ e z ∈ D := by
    simp only [Relabel,mem_map,Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨k,w,rfl⟩
      simpa [e] using w
    intro w
    exact ⟨_,w,Equiv.swap_apply_self _ _ _⟩
  intro z
  have tx := mem z X
  have ty := mem z Y
  change z ∈ Relabel (Equiv.swap g h) X ↔ _ at tx
  change z ∈ Relabel (Equiv.swap g h) Y ↔ _ at ty
  rw [sameSet t.1] at tx
  rw [sameSet t.2] at ty
  simp only [mem,tx,ty]
  exact r.1 _

def survives (u : Fin n → Fin m → ℝ) (a b c : Fin n) (X Y : Goods m) :=
  (∃ A B, drawn u a X Y A B) ∧
  ¬win u a b c X ∧ ¬win u a b c Y ∧
  ¬takes u a X ∧ ¬takes u a Y ∧ ¬takes u b X ∧ ¬takes u b Y ∧ ¬takes u c X ∧ ¬takes u c Y

lemma step (hu : ∀ k j, 0 ≤ u k j) (t : grouped X Y g h)
    (r : survives u a b c X Y) : survives (comparePair u g h) a b c X Y := by
  obtain ⟨⟨A,B,d⟩,nx,ny,ax,ay,bx,byy,cx,cy⟩ := r
  exact ⟨pivot hu t d,fun w => nx (pullWin hu t.1 w),fun w => ny (pullWin hu t.2 w),
    fun w => ax (restore hu w fun k => .inl (t.1.mpr k)),
    fun w => ay (restore hu w fun k => .inl (t.2.mpr k)),
    fun w => bx (restore hu w fun k => .inl (t.1.mpr k)),
    fun w => byy (restore hu w fun k => .inl (t.2.mpr k)),
    fun w => cx (restore hu w fun k => .inl (t.1.mpr k)),
    fun w => cy (restore hu w fun k => .inl (t.2.mpr k))⟩

lemma arrange (hu : ∀ k j, 0 ≤ u k j) (r : survives u a b c X Y) :
    ∃ v : Fin n → Fin m → ℝ, (∀ k j, 0 ≤ v k j) ∧ survives v a b c X Y ∧ sortedIn v X Y := by
  classical
  let alphabet := fun k => (univ : Goods m).image (u k)
  let candidates := (Fintype.piFinset fun k => Fintype.piFinset fun _ : Fin m => alphabet k)
  let plays := candidates.filter (fun v => survives v a b c X Y)
  have bel (w : Fin n → Fin m → ℝ) :
      w ∈ plays ↔ (∀ k l, w k l ∈ alphabet k) ∧ survives w a b c X Y := by
    simp only [plays,candidates,mem_filter,Fintype.mem_piFinset]
  have orig : u ∈ plays := (bel u).mpr ⟨fun _ l => mem_image_of_mem _ (mem_univ l),r⟩
  obtain ⟨v,vp,mx⟩ := exists_max_image plays (fun v => ∑ k, score (v k)) ⟨u,orig⟩
  obtain ⟨inV,live⟩ := (bel v).mp vp
  have good : ∀ k j, 0 ≤ v k j := by
    intro k j
    obtain ⟨l,_,eq⟩ := mem_image.mp (inV k j)
    rw [← eq]
    exact hu _ _
  refine ⟨v,good,live,?_⟩
  intro g h gh t j
  by_contra! rev
  have better : comparePair v g h ∈ plays := by
    apply (bel _).mpr
    refine ⟨?_,step good t live⟩
    intro k l
    unfold comparePair
    split <;> exact inV _ _
  exact (gainAll gh rev).not_ge (mx _ better)

def orderedTwins (n m : ℕ) :=
  ∃ (u : Fin n → Fin m → ℝ), (∀ k j, 0 ≤ u k j) ∧
    ∃ a b X Y, sortedIn u X Y ∧ a ≠ b ∧ trapped u a X Y ∧ trapped u b X Y ∧
      prices u a b X Y ∧ prices u b a X Y

lemma alignedTwins (hu : ∀ k j, 0 ≤ u k j) (e : indexed a b c i)
    (d : survives u a b c X Y) : orderedTwins n m := by
  obtain ⟨v,hv,⟨⟨A,B,w,aa,ab⟩,nx,ny,ax,ay,bx,byy,cx,cy⟩,s⟩ := arrange hu d
  have f : blocked v a b c i A B X Y :=
    ⟨e,w,.inl aa,.inl ab,nx,ny,ax,ay,bx,byy,cx,cy⟩
  have aux {j k l : Fin n} {D E : Goods m} (z : blocked v j k l i A B D E)
      (st : sortedIn v D E) (h1 : worth (v j) E ≤ worth (v j) D)
      (h2 : worth (v k) E ≤ worth (v k) D) : orderedTwins n m :=
    ⟨v,hv,j,k,D,E,st,z.idx.1,z.trap hv h1 h2,z.swap.trap hv h2 h1,
      z.prices hv h1 h2,z.swap.prices hv h2 h1⟩
  have st : sortedIn v Y X := fun g h gh t => s g h gh ⟨t.2,t.1⟩
  rcases le_total (worth (v a) Y) (worth (v a) X) with p|p <;>
    rcases le_total (worth (v b) Y) (worth (v b) X) with q|q
  · exact aux f s p q
  · rcases le_total (worth (v c) Y) (worth (v c) X) with r|r
    · exact aux f.last s p r
    exact aux f.turn.swap.last st q r
  · rcases le_total (worth (v c) Y) (worth (v c) X) with r|r
    · exact aux f.swap.last s q r
    exact aux f.turn.last st p r
  exact aux f.turn st p q

end E3130.Ordering
open E3130.Ordering

theorem epmms_sorted_obstruction {n m : ℕ} (u : Fin n → Fin m → ℝ)
    (hu : ∀ k j, 0 ≤ u k j) (a b c i : Fin n) (e : indexed a b c i)
    (A B X Y : Goods m) (p : four A B X Y) (aa : takes u a A) (bb : takes u b B)
    (nx : ¬win u a b c X) (ny : ¬win u a b c Y) : orderedTwins n m := by
  have f : blocked u a b c i A B X Y :=
    ⟨e,p,.inl aa,.inr (.inl bb),nx,ny,firstOnly hu e nx ny p aa bb,
      firstOnly hu e ny nx p.cd aa bb,
      firstOnly hu (swapIndex e) (Spare.flip nx) (Spare.flip ny) p.ab bb aa,
      firstOnly hu (swapIndex e) (Spare.flip ny) (Spare.flip nx) p.cd.ab bb aa,
      fun cx => ny ⟨A,B,X,p,aa,bb,cx⟩,fun cy => nx ⟨A,B,Y,p.cd,aa,bb,cy⟩⟩
  have init {D E} (d : blocked u a b c i A B D E)
      (de : worth (u a) E ≤ worth (u a) D) : orderedTwins n m := by
    have l := (d.aboveX hu de).le
    have r := (d.exchange.aboveX hu de).le
    obtain ⟨P,Q,dj,eq,ap,aq⟩ := upperPair hu e a d.part l r (de.trans l) (de.trans r)
    exact alignedTwins hu e (X:=D) (Y:=E)
      ⟨⟨P,Q,d.part.replace dj eq,ap,aq⟩,d.nx,d.ny,d.ax,d.ay,d.bx,d.byy,d.cx,d.cy⟩
  exact (le_total (worth (u a) Y) (worth (u a) X)).elim (init f) (init f.turn)
