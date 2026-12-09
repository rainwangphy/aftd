import AFTD.Prelude

/-!
# planar_necklace_radial_witness

Topic: fair_division   Node: 43839a8b209f

Provenance: helper lemma. AFTD experiments 56956–56958, testing arXiv:2610.27956, §4 Conjecture 2 and §5.3 Conjecture 3. The input and the four-point exclusion certificate were constructed here.

The ordered integral coordinates of the 21-point three-agent necklace. Entries 0 to 2 are red and entries 3 to 20 are blue.
-/

def planar_necklace_radial_witness : List (ℤ × ℤ) := [(0,-12),(1,0),(0,12),(-58,464),(-79,553),(71,-426),(-71,355),(45,-180),(-84,252),
   (67,-134),(-52,52),(43,0),(-81,-81),(58,116),(-68,-204),(84,336),(-96,-480),
   (57,342),(-75,-525),(52,416),(82,738)]
