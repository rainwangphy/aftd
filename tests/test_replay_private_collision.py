"""Private helpers in separately built modules must coexist during replay."""

from pathlib import Path
from types import SimpleNamespace

import pytest

from aftd.kb.knowledge_base import KnowledgeBase
from aftd.lean.env import CheckResult, Diagnostic, LeanEnv
from aftd.lean.repl import ReplResponse, ReplSession
from aftd.lean.source import declared_names, rename_replay_private_names


def test_rename_preserves_comments_literals_and_other_qualified_names():
    source = '''-- helper is a comment
private def helper : Nat := 1
def public_value : Nat := helper + Other.helper
def quoted : String := "helper"
'''
    renamed = rename_replay_private_names(source, {"helper"}, "node1")
    assert "-- helper is a comment" in renamed
    assert '"helper"' in renamed
    assert "Other.helper" in renamed
    assert "private def helper :" not in renamed
    assert "def public_value : Nat := helper +" not in renamed
    assert "aftdReplay_" in renamed


def test_ambiguous_or_nonprivate_names_are_not_rewritten():
    source = "private def h : Nat := 0\nnamespace N\ndef h : Nat := 1\nend N\n"
    assert rename_replay_private_names(source, {"h"}, "node1") == source
    assert rename_replay_private_names("def h : Nat := 0", {"h"}, "node1") == "def h : Nat := 0"
    twice = "private def h : Nat := 0\nprivate def h : Nat := 1"
    assert rename_replay_private_names(twice, {"h"}, "node1") == twice


@pytest.mark.parametrize("axiom", ["propext", "sorryAx"])
def test_candidate_rechecks_every_axiom_after_private_collision(axiom):
    calls = []

    def run(source, **_kwargs):
        calls.append(source)
        helper, result = declared_names(source)
        if helper == "helper":
            return ReplResponse(messages=[{"severity": "error", "data":
                "private declaration `helper` has already been declared"}])
        assert result == "result"
        assert f"#print axioms {helper}\n" in source and "#print axioms result" in source
        return ReplResponse(messages=[
            {"severity": "info", "data": f"'_private.test.0.{helper}' depends on axioms: [{axiom}]"},
            {"severity": "info", "data": "'result' does not depend on any axioms"},
        ])

    session = SimpleNamespace(sync=lambda *args, **kw: None, run=run)
    env = LeanEnv.__new__(LeanEnv)
    env.ensure_ready = lambda: None
    env._committed_log = lambda: []
    env.cfg = SimpleNamespace(check_timeout=10, commit_timeout=10)
    env.pool = SimpleNamespace(acquire=lambda: session, release=lambda _: None)
    kb = KnowledgeBase.__new__(KnowledgeBase)
    kb.env = env
    result = kb.check_source("theorem result : True", ":= True.intro",
                             "private theorem helper : True := True.intro")
    assert len(calls) == 2
    assert result.axioms["helper"] == [axiom]
    assert result.verified == (axiom == "propext")
    if not result.verified:
        assert result.untrusted["helper"] == [axiom]


def test_candidate_does_not_retry_a_duplicate_in_its_own_source():
    calls = []

    def elaborate(source, **_kwargs):
        calls.append(source)
        return CheckResult(False, diagnostics=[Diagnostic(
            "error", 2, 0, "private declaration `helper` has already been declared")])

    kb = KnowledgeBase.__new__(KnowledgeBase)
    kb.env = SimpleNamespace(elaborate=elaborate)
    result = kb.check_source("theorem result : True", ":= True.intro",
                             "private def helper := 0\nprivate def helper := 1")
    assert not result.ok and len(calls) == 1


def test_commit_retries_only_the_private_collision_and_keeps_original_log():
    session = ReplSession(Path("/tmp"))
    source = "private def helper : Nat := 1\ntheorem result : helper = 1 := rfl"
    calls = []

    def run(text, **_kwargs):
        calls.append(text)
        if len(calls) == 1:
            return ReplResponse(messages=[{"severity": "error", "data":
                "private declaration `helper` has already been declared"}])
        return ReplResponse(env=42)

    session.run = run
    result = session.commit("node1", source)
    assert result.env == 42
    assert len(calls) == 2 and "aftdReplay_" in calls[1]
    assert session.kb_env == 42
    assert session.applied == [("node1", source)]


def test_other_replay_errors_are_not_retried():
    session = ReplSession(Path("/tmp"))
    calls = []

    def run(text, **_kwargs):
        calls.append(text)
        return ReplResponse(messages=[{"severity": "error", "data": "type mismatch"}])

    session.run = run
    assert session.commit("node1", "private def helper : Nat := 1").has_error
    assert len(calls) == 1 and not session.applied


def test_multiple_collision_reports_can_be_fixed_in_separate_retries():
    session = ReplSession(Path("/tmp"))
    source = "private def first : Nat := 1\nprivate def second : Nat := first\n"
    calls = []

    def run(text, **_kwargs):
        calls.append(text)
        if len(calls) <= 2:
            name = ("first", "second")[len(calls) - 1]
            return ReplResponse(messages=[{"severity": "error", "data":
                f"private declaration `{name}` has already been declared"}])
        return ReplResponse(env=17)

    session.run = run
    assert session.commit("node1", source).env == 17
    assert len(calls) == 3
    assert "private def first" not in calls[-1] and "private def second" not in calls[-1]
    assert session.applied == [("node1", source)]
