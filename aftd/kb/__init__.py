"""The knowledge base: what has been stated and proved, and what should be.

  store.py           SQLite: nodes, edges, domains/topics, events, token usage
  knowledge_base.py  the single write path, which keeps every invariant
  curriculum.py      domain -> topic syllabus, coverage targets, references
  open_problems.py   the open-problem list the scout fills and the Proposer draws on
  memory.py          long-term memory: every attempt, every verdict, every experiment
  paper_results.py   results the papers prove, which the scout records for formalizing
  research.py        which proved theorems are research-level results, and why
"""

from .knowledge_base import AddResult, KnowledgeBase
from .open_problems import OpenProblem, OpenProblems
from .paper_results import PaperResult, PaperResults
from .store import Node, Store

__all__ = ["AddResult", "KnowledgeBase", "Node", "OpenProblem", "OpenProblems", "PaperResult",
           "PaperResults", "Store"]
