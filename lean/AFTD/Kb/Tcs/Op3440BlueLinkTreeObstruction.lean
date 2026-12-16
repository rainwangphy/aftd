import AFTD.Prelude

/-!
# op3440_blue_link_tree_obstruction

Topic: graphs   Node: af683c539352

Provenance: helper lemma. OP-3440 campaign, arXiv:2612.14683, Section 2. Obstruction in the abstract two-order model from experiments 63440 and 63443. This tree of links need not be realizable in the graph of the conjecture.

Consider orders 01234567 and 01237654 on eight sites with the steps of each numbered from zero. Use the tree of links on second-order steps with edges 1 to 4,5,6 and 5 to 0,2,3,7. For none of the fifteen nonempty matchings of this tree can the following conditions be satisfied. Color the first-order steps and the starting halves of the second-order steps by bits, reversing the bit at the far end exactly on the selected second-order steps. Require two incidences of each bit at every site, and opposite bits on intact parallel steps. For each bit join the matching half-ends of that bit across each selected link. Require that every vertex labeling constant along these joins and along all intact steps of that bit agree at sites 0 and 3. These conditions are necessary for a complementary pair turning at every selected link.
-/

set_option maxHeartbeats 3000000
namespace OP3440.Eight
abbrev Bits := Fin 8 → Bool
abbrev Links := List (Fin 8 × Fin 8)

def allowed : List Links :=
  [[(5,0)],
   [(5,2)],
   [(5,3)],
   [(5,7)],
   [(1,4)],
   [(1,4),(5,0)],
   [(1,4),(5,2)],
   [(1,4),(5,3)],
   [(1,4),(5,7)],
   [(1,6)],
   [(1,6),(5,0)],
   [(1,6),(5,2)],
   [(1,6),(5,3)],
   [(1,6),(5,7)],
   [(1,5)]]

def on (m : Links) (i : Fin 8) : Bool := m.any fun p => p.1 == i || p.2 == i

def tailBit (m : Links) (b : Bits) (i : Fin 8) : Bool :=
  if on m i then !(b i) else b i

def two (a b c d : Bool) : Prop :=
  (a = c ↔ b = d) ∧ (a = c → a ≠ b)

def localRule (m : Links) (r b : Bits) : Prop :=
  two (r 7) (r 0) (tailBit m b 7) (b 0) ∧
  two (r 0) (r 1) (tailBit m b 0) (b 1) ∧
  two (r 1) (r 2) (tailBit m b 1) (b 2) ∧
  two (r 2) (r 3) (tailBit m b 2) (b 3) ∧
  two (r 7) (r 6) (tailBit m b 3) (b 4) ∧
  two (r 6) (r 5) (tailBit m b 4) (b 5) ∧
  two (r 5) (r 4) (tailBit m b 5) (b 6) ∧
  two (r 4) (r 3) (tailBit m b 6) (b 7) ∧
  (on m 0 = false → r 0 ≠ b 0) ∧
  (on m 1 = false → r 1 ≠ b 1) ∧
  (on m 2 = false → r 2 ≠ b 2) ∧
  (on m 4 = false → r 6 ≠ b 4) ∧
  (on m 5 = false → r 5 ≠ b 5) ∧
  (on m 6 = false → r 4 ≠ b 6)

def colorSide (b : Bits) (d : Bool) (Z : Bits) (i : Fin 8) : Bool :=
  if b i = d then ![Z 0,Z 1,Z 2,Z 3,Z 7,Z 6,Z 5,Z 4] i
  else ![Z 1,Z 2,Z 3,Z 7,Z 6,Z 5,Z 4,Z 0] i

def constantOn (m : Links) (r b : Bits) (d : Bool) (Z : Bits) : Prop :=
  (r 0 = d → Z 0 = Z 1) ∧
  (r 1 = d → Z 1 = Z 2) ∧
  (r 2 = d → Z 2 = Z 3) ∧
  (r 3 = d → Z 3 = Z 4) ∧
  (r 4 = d → Z 4 = Z 5) ∧
  (r 5 = d → Z 5 = Z 6) ∧
  (r 6 = d → Z 6 = Z 7) ∧
  (r 7 = d → Z 7 = Z 0) ∧
  (on m 0 = false → b 0 = d → Z 0 = Z 1) ∧
  (on m 1 = false → b 1 = d → Z 1 = Z 2) ∧
  (on m 2 = false → b 2 = d → Z 2 = Z 3) ∧
  (on m 3 = false → b 3 = d → Z 3 = Z 7) ∧
  (on m 4 = false → b 4 = d → Z 7 = Z 6) ∧
  (on m 5 = false → b 5 = d → Z 6 = Z 5) ∧
  (on m 6 = false → b 6 = d → Z 5 = Z 4) ∧
  (on m 7 = false → b 7 = d → Z 4 = Z 0) ∧
  (∀ p ∈ m, colorSide b d Z p.1 = colorSide b d Z p.2)

def success (m : Links) (r b : Bits) : Prop :=
  localRule m r b ∧ (∀ d Z, constantOn m r b d Z → Z 0 = Z 3)

lemma flip (a b : Bool) : (a = !b) ↔ ¬a = b := by cases a <;> cases b <;> decide

lemma choice (a : Bool) : a = false ∨ a = true := by cases a <;> simp

lemma fail0 (r b : Bits) (h : success [(5,0)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail1 (r b : Bits) (h : success [(5,2)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail2 (r b : Bits) (h : success [(5,3)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail3 (r b : Bits) (h : success [(5,7)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail4 (r b : Bits) (h : success [(1,4)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail5 (r b : Bits) (h : success [(1,4),(5,0)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  have hn := hc (b 3) ![true,decide (r 0 = (b 3)),false,false,true,true,decide (r 5 = (b 3)),false]
  simp [constantOn,colorSide,on] at hn
  have hr0 := choice (r 0)
  have hb0 := choice (b 0)
  have hr1 := choice (r 1)
  have hb1 := choice (b 1)
  have hr2 := choice (r 2)
  have hb2 := choice (b 2)
  have hr3 := choice (r 3)
  have hb3 := choice (b 3)
  have hr4 := choice (r 4)
  have hb4 := choice (b 4)
  have hr5 := choice (r 5)
  have hb5 := choice (b 5)
  have hr6 := choice (r 6)
  have hb6 := choice (b 6)
  have hr7 := choice (r 7)
  have hb7 := choice (b 7)
  grind (splits := 32)

lemma fail6 (r b : Bits) (h : success [(1,4),(5,2)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  have hn := hc (r 3) ![true,true,decide (r 1 = (r 3)),false,false,false,decide (r 5 ≠ (r 3)),true]
  simp [constantOn,colorSide,on] at hn
  have hr0 := choice (r 0)
  have hb0 := choice (b 0)
  have hr1 := choice (r 1)
  have hb1 := choice (b 1)
  have hr2 := choice (r 2)
  have hb2 := choice (b 2)
  have hr3 := choice (r 3)
  have hb3 := choice (b 3)
  have hr4 := choice (r 4)
  have hb4 := choice (b 4)
  have hr5 := choice (r 5)
  have hb5 := choice (b 5)
  have hr6 := choice (r 6)
  have hb6 := choice (b 6)
  have hr7 := choice (r 7)
  have hb7 := choice (b 7)
  grind (splits := 32)

lemma fail7 (r b : Bits) (h : success [(1,4),(5,3)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail8 (r b : Bits) (h : success [(1,4),(5,7)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail9 (r b : Bits) (h : success [(1,6)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail10 (r b : Bits) (h : success [(1,6),(5,0)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  have hn := hc (r 3) ![true,decide (r 0 = (r 3)),false,false,false,decide (r 4 ≠ (r 3)),true,true]
  simp [constantOn,colorSide,on] at hn
  have hr0 := choice (r 0)
  have hb0 := choice (b 0)
  have hr1 := choice (r 1)
  have hb1 := choice (b 1)
  have hr2 := choice (r 2)
  have hb2 := choice (b 2)
  have hr3 := choice (r 3)
  have hb3 := choice (b 3)
  have hr4 := choice (r 4)
  have hb4 := choice (b 4)
  have hr5 := choice (r 5)
  have hb5 := choice (b 5)
  have hr6 := choice (r 6)
  have hb6 := choice (b 6)
  have hr7 := choice (r 7)
  have hb7 := choice (b 7)
  grind (splits := 32)

lemma fail11 (r b : Bits) (h : success [(1,6),(5,2)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  have hn := hc (b 3) ![true,true,decide (r 1 = (b 3)),false,true,decide (r 4 = (b 3)),false,false]
  simp [constantOn,colorSide,on] at hn
  have hr0 := choice (r 0)
  have hb0 := choice (b 0)
  have hr1 := choice (r 1)
  have hb1 := choice (b 1)
  have hr2 := choice (r 2)
  have hb2 := choice (b 2)
  have hr3 := choice (r 3)
  have hb3 := choice (b 3)
  have hr4 := choice (r 4)
  have hb4 := choice (b 4)
  have hr5 := choice (r 5)
  have hb5 := choice (b 5)
  have hr6 := choice (r 6)
  have hb6 := choice (b 6)
  have hr7 := choice (r 7)
  have hb7 := choice (b 7)
  grind (splits := 32)

lemma fail12 (r b : Bits) (h : success [(1,6),(5,3)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail13 (r b : Bits) (h : success [(1,6),(5,7)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

lemma fail14 (r b : Bits) (h : success [(1,5)] r b) : False := by
  obtain ⟨hl,hc⟩ := h
  simp [localRule,tailBit,on,two,flip] at hl
  grind

end OP3440.Eight

open OP3440.Eight in
theorem op3440_blue_link_tree_obstruction :
    ∀ m ∈ allowed, ∀ r b, ¬ success m r b := by
  intro m hm r b h
  simp only [allowed,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact fail0 r b h
  · exact fail1 r b h
  · exact fail2 r b h
  · exact fail3 r b h
  · exact fail4 r b h
  · exact fail5 r b h
  · exact fail6 r b h
  · exact fail7 r b h
  · exact fail8 r b h
  · exact fail9 r b h
  · exact fail10 r b h
  · exact fail11 r b h
  · exact fail12 r b h
  · exact fail13 r b h
  · exact fail14 r b h
