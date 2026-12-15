import AFTD.Prelude

/-!
# multislope_menu

Topic: online_algorithms   Node: 2bd80532600b

Provenance: formalization of a published result. Source: Tylor Meng, arXiv:2612.13287, Definition 2.1, Remark 2.2 and §7, Randomized algorithms. https://arxiv.org/pdf/2612.13287#page=5

For n a natural number and b,l real sequences indexed by naturals, require b(0)=0, l(0)=1, l(n)≥0, and b(i)<b(j) and l(j)<l(i) for all 0≤i<j≤n. No conditions outside 0 through n.
-/

def multislope_menu (n : ℕ) (b l : ℕ → ℝ) : Prop := b 0 = 0 ∧ l 0 = 1 ∧ 0 ≤ l n ∧
    (∀ i j, i < j → j ≤ n → b i < b j ∧ l j < l i)
