"""The knowledge base: what has been stated and proved, and what should be.

  store.py           SQLite: nodes, edges, domains/topics, events, token usage
  knowledge_base.py  the single write path, which keeps every invariant
  curriculum.py      domain -> topic syllabus, coverage targets, references
"""

from .knowledge_base import AddResult, KnowledgeBase
from .store import Node, Store

__all__ = ["AddResult", "KnowledgeBase", "Node", "Store"]
