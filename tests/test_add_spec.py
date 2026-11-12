"""Reject malformed add specs before opening stores or running Lean."""

import json
import sqlite3
from types import SimpleNamespace

import pytest

from aftd import cli
from aftd.config import Config
from aftd.kb import KnowledgeBase, Store


@pytest.mark.parametrize("prefix", ["", "@"])
def test_missing_add_spec_is_reported(tmp_path, monkeypatch, capsys, prefix):
    path = tmp_path / "missing.json"
    monkeypatch.setattr(cli, "_add_items", lambda *args: pytest.fail("missing spec reached add"))

    assert cli.cmd_add(SimpleNamespace(spec=prefix + str(path)), None) == 1
    output = capsys.readouterr().out
    assert "cannot read add spec" in output
    assert str(path) in output
    assert "Traceback" not in output


@pytest.mark.parametrize("contents", ["{", "{}", "null", '[{"name": "x"}, "x"]'])
def test_invalid_add_spec(contents, tmp_path, monkeypatch, capsys):
    path = tmp_path / "spec.json"
    path.write_text(contents)

    def unexpected_add(*args):
        pytest.fail("invalid spec reached the Lean/store workflow")

    monkeypatch.setattr(cli, "_add_items", unexpected_add)
    assert cli.cmd_add(SimpleNamespace(spec=str(path)), None) == 1
    output = capsys.readouterr().out
    assert "spec" in output
    assert "Traceback" not in output


@pytest.mark.parametrize("prefix", ["", "@"])
def test_valid_add_spec_is_forwarded(tmp_path, monkeypatch, prefix):
    path = tmp_path / "spec.json"
    items = [{"name": "x", "proof": ":= rfl"}]
    path.write_text(json.dumps(items))
    args = SimpleNamespace(spec=prefix + str(path))
    cfg = object()
    seen = []
    monkeypatch.setattr(cli, "_add_items", lambda *values: seen.append(values) or 7)

    assert cli.cmd_add(args, cfg) == 7
    assert seen == [(items, args, cfg)]


@pytest.mark.parametrize(
    ("kind", "statement", "body", "reason"),
    [
        ("definition", "def x : Nat", ":= 1", "unsupported declaration kind"),
        ("unknown", "theorem x : True", "", "unsupported declaration kind"),
        ("theorem", "theorem x : True", ":= by trivial", "body is only for definitions"),
    ],
)
def test_add_declaration_rejects_bad_kind_or_discarded_body(
    tmp_path, kind, statement, body, reason
):
    store = Store(tmp_path / "kb.sqlite3")
    kb = KnowledgeBase(Config(), store, SimpleNamespace())

    result = kb.add_declaration(
        name="x", kind=kind, topic="t", statement=statement, body=body, verify=False
    )

    assert not result.ok
    assert reason in result.reason
    assert store.by_name("x") is None


@pytest.mark.parametrize("constraint", ["nodes.name", "nodes.id", "reported"])
def test_concurrent_add_reuses_only_name_collision(tmp_path, monkeypatch, capsys, constraint):
    store = Store(tmp_path / "kb.sqlite3")
    accepted = []

    class FakeKB:
        n_queued = 0
        last_proof_retained = False
        env = SimpleNamespace(ensure_ready=lambda: None, shutdown=lambda: None)
        memory = SimpleNamespace(record_attempt=lambda **kw: None)

        def add_declaration(self, **kw):
            # Simulate another session inserting after the first lookup.
            store.add_node(name=kw["name"], kind="theorem", topic="graphs",
                           statement=kw["statement"], status="stated")
            if constraint == "reported":
                return SimpleNamespace(ok=False, node=None,
                                       reason=f"'{kw['name']}' is already a knowledge-base node")
            raise sqlite3.IntegrityError(f"UNIQUE constraint failed: {constraint}")

        def accept_proof(self, node, proof, helpers, check=None):
            accepted.append((node.name, proof))
            return True

        def queued(self, node_id):
            return False

    monkeypatch.setattr(cli, "Store", lambda path: store)
    monkeypatch.setattr(cli.KnowledgeBase, "open", lambda *a, **kw: FakeKB())
    args = SimpleNamespace(batch=1, roundtrip=False, daily=False,
                           origin="operator:codex", override_memory="")
    item = {"name": "raced", "kind": "theorem", "topic": "graphs",
            "statement": "theorem raced : True", "informal": "True holds.",
            "provenance": "lemma", "source": "test", "proof": "by trivial"}
    cfg = SimpleNamespace(db_path=tmp_path / "kb.sqlite3")

    if constraint in ("nodes.name", "reported"):
        assert cli._add_items([item], args, cfg) == 0
        assert accepted == [("raced", "by trivial")]
        assert "added meanwhile" in capsys.readouterr().out
    else:
        with pytest.raises(sqlite3.IntegrityError):
            cli._add_items([item], args, cfg)
        assert not accepted
