import AFTD.Prelude

/-!
# recaman_peeling_templates

Topic: combinatorics   Node: ef9fc24d9b6e

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1, §§5 and 7. The tagged interval and finite peeling dictionary are internal reductions.

The thirteen proposed complete interval words for assigning the least surviving descent in a window with exactly two. Plus marks a rise, P a shallow payer, A an earlier deep payer, and U an available descent.
-/

def recaman_peeling_templates : List (List Char) := ["+AUPP++++U++A+A+".toList, "+U+A+UPP++++".toList, "AAUP++++++PP+++PP+U+".toList, "AAUP++++++PP+++PU+P+".toList, "AUPP++++P++++PU++PP+".toList, "AUPP++++P+++PU++PP+++PP+".toList, "P+++UAUP++++".toList, "P+++UUPP++++".toList, "U+UPP++++P+++AP+".toList, "U+UPP++++P+++PP+".toList, "UP+++UPP++++A+A+".toList, "UUP++++++AP+".toList, "UUP++++++PP+".toList]
