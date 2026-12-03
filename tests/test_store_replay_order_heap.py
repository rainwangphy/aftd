"""Replay order stays stable when its ready set is processed efficiently."""

import random
from types import SimpleNamespace

from aftd.kb.store import Store


class _Connection:
    def __init__(self, edges):
        self.edges = edges

    def execute(self, sql):
        assert sql == 'SELECT src, dst FROM edges'
        return ({'src': src, 'dst': dst} for src, dst in self.edges)


def _order(nodes, edges):
    store = SimpleNamespace(nodes=lambda status: nodes, conn=_Connection(edges))
    return [n.id for n in Store.proved_in_order(store)]


def _reference(nodes, edges):
    nodes = {n.id: n for n in nodes}
    preds = {i: set() for i in nodes}
    succs = {i: set() for i in nodes}
    for src, dst in edges:
        if src in nodes and dst in nodes:
            preds[dst].add(src)
            succs[src].add(dst)
    key = lambda i: (nodes[i].proved_seq, nodes[i].created_at, i)
    ready = sorted([i for i, p in preds.items() if not p], key=key)
    out = []
    while ready:
        cur = ready.pop(0)
        out.append(cur)
        for dst in sorted(succs[cur], key=key):
            preds[dst].discard(cur)
            if not preds[dst] and dst not in out:
                ready.append(dst)
        ready = sorted(set(ready), key=key)
    missing = sorted((i for i in nodes if i not in out), key=key)
    return out + missing


def test_replay_order_matches_previous_algorithm_with_cycles_and_ties():
    rng = random.Random(901)
    for _ in range(100):
        nodes = [SimpleNamespace(id=f'n{i:02}', proved_seq=rng.randrange(7),
                                 created_at=rng.randrange(3)) for i in range(25)]
        edges = [(f'n{rng.randrange(27):02}', f'n{rng.randrange(27):02}')
                 for _ in range(rng.randrange(90))]
        assert _order(nodes, edges) == _reference(nodes, edges)


def test_replay_order_handles_many_independent_nodes_and_dependencies():
    nodes = [SimpleNamespace(id=f'n{i:05}', proved_seq=i, created_at=0)
             for i in range(5000)]
    edges = [('n04999', 'n00000'), ('n00000', 'n00001')]
    order = _order(nodes, edges)
    assert len(order) == len(nodes)
    assert order.index('n04999') < order.index('n00000') < order.index('n00001')
    assert order[:3] == ['n00002', 'n00003', 'n00004']
