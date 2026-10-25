"""Axiom checks for private helpers use the names Lean actually prints."""

from types import SimpleNamespace

import pytest

from aftd.lean.env import LeanEnv
from aftd.lean.repl import ReplResponse
from aftd.lean.source import declared_names, private_declared_names


SOURCE = """private theorem helper : True := True.intro
theorem result : True := helper
"""


def check_source(source, reports):
    response = ReplResponse(messages=[{"severity": "info", "data": report}
                                      for report in reports])
    session = SimpleNamespace(sync=lambda *a, **kw: None,
                              run=lambda *a, **kw: response)
    env = LeanEnv.__new__(LeanEnv)
    env.ensure_ready = lambda: None
    env._committed_log = lambda: []
    env.cfg = SimpleNamespace(commit_timeout=600, check_timeout=180)
    env.pool = SimpleNamespace(acquire=lambda: session, release=lambda s: None)
    return env.elaborate(source, check_axioms=declared_names(source))


@pytest.mark.parametrize("internal_name", ["_private.AFTD.Scratch.Check.0.helper",
                                           "_private.0.helper"])
def test_private_helper_printed_with_internal_name(internal_name):
    result = check_source(SOURCE, [
        f"'{internal_name}' depends on axioms: [propext]",
        "'result' depends on axioms: [propext]",
    ])
    assert result.verified
    assert result.axioms["helper"] == ["propext"]
    assert result.axioms[internal_name] == ["propext"]


@pytest.mark.parametrize("axiom", ["sorryAx", "Lean.ofReduceBool", "custom_assumption"])
@pytest.mark.parametrize("prefix", ["_private._stdin.12", "_private.12"])
def test_unused_private_helper_with_untrusted_axioms_is_rejected(axiom, prefix):
    result = check_source(SOURCE, [
        f"'{prefix}.helper' depends on axioms: [{axiom}]",
        "'result' does not depend on any axioms",
    ])
    assert not result.verified
    assert result.untrusted["helper"] == [axiom]


@pytest.mark.parametrize("prefix", ["_private._stdin.0", "_private.0"])
def test_private_report_does_not_replace_public_declaration(prefix):
    result = check_source(SOURCE.replace("private ", ""), [
        f"'{prefix}.helper' does not depend on any axioms",
        "'result' does not depend on any axioms",
    ])
    assert not result.verified
    assert any("['helper']" in d.text for d in result.errors)


@pytest.mark.parametrize("name", ["Other.helper", "_private.Module.helper",
                                  "_private.Module.counter.helper",
                                  "_private.Module.0.Other.helper"])
def test_other_names_do_not_replace_private_declaration(name):
    result = check_source(SOURCE, [
        f"'{name}' does not depend on any axioms",
        "'result' does not depend on any axioms",
    ])
    assert not result.verified
    assert any("['helper']" in d.text for d in result.errors)


def test_ambiguous_private_reports_are_rejected():
    result = check_source(SOURCE, [
        "'_private._stdin.0.helper' does not depend on any axioms",
        "'_private.1.helper' does not depend on any axioms",
        "'result' does not depend on any axioms",
    ])
    assert not result.verified
    assert any("['helper']" in d.text for d in result.errors)


@pytest.mark.parametrize("report, missing", [
    ("'result' does not depend on any axioms", "helper"),
    ("'_private._stdin.0.helper' does not depend on any axioms", "result"),
])
def test_missing_declarations_remain_rejected(report, missing):
    result = check_source(SOURCE, [report])
    assert not result.verified
    assert any(f"['{missing}']" in d.text for d in result.errors)


@pytest.mark.parametrize("prefix", ["_private._stdin.7", "_private.7"])
def test_qualified_private_name_with_prime(prefix):
    source = "private theorem Check.helper' : True := True.intro"
    result = check_source(source, [
        f"'{prefix}.Check.helper'' does not depend on any axioms",
    ])
    assert result.verified


def test_only_private_modifiers_in_code_are_recognized():
    source = """-- private theorem commented : True := True.intro
/- private theorem hidden : True := True.intro -/
@[private] theorem public_name : True := True.intro
@[simp] private theorem helper' : True := True.intro
private noncomputable def number : Nat := 0
"""
    assert private_declared_names(source) == {"helper'", "number"}


def test_declaration_names_follow_namespace_and_section_scopes():
    source = """namespace Outer
section variables
private theorem helper : True := True.intro
namespace Inner
def value : Nat := 0
end Inner
end variables
theorem Nested.result : True := True.intro
theorem _root_.root_result : True := True.intro
end Outer
theorem result : True := True.intro
"""
    assert declared_names(source) == ["Outer.helper", "Outer.Inner.value",
                                      "Outer.Nested.result", "root_result", "result"]
    assert private_declared_names(source) == {"Outer.helper"}


def test_comments_and_strings_cannot_change_declaration_scopes():
    source = '''/- namespace Hidden
/- nested -/
theorem fake : True := True.intro
-/
namespace Real
-- end Real
def text : String := "\nend Real\nnamespace Fake\ntheorem fake : True := True.intro"
theorem helper : True := True.intro
end Real
theorem result : True := True.intro
'''
    assert declared_names(source) == ["Real.text", "Real.helper", "result"]


def test_literals_and_mutual_blocks_do_not_close_namespaces():
    source = '''namespace Real
def quote : Char := '"'
def raw : String := r#"\n"\nend Real\nnamespace Fake\n"#
mutual
def first : Nat := 0
def second : Nat := 1
end
theorem helper' : True := True.intro
end Real
theorem result : True := True.intro
'''
    assert declared_names(source) == ["Real.quote", "Real.raw", "Real.first",
                                      "Real.second", "Real.helper'", "result"]


@pytest.mark.parametrize("private", [False, True])
@pytest.mark.parametrize("axiom", [None, "sorryAx", "Lean.ofReduceBool"])
def test_namespaced_helpers_are_checked_even_when_unused(private, axiom):
    source = ("namespace Helpers\n" + ("private " if private else "")
              + "theorem unused : True := True.intro\nend Helpers\n"
              + "theorem result : True := True.intro")
    name = "_private._stdin.0.Helpers.unused" if private else "Helpers.unused"
    result = check_source(source, [
        (f"'{name}' depends on axioms: [{axiom}]" if axiom else
         f"'{name}' does not depend on any axioms"),
        "'result' does not depend on any axioms",
    ])
    assert result.verified == (axiom is None)
    if axiom:
        assert result.untrusted["Helpers.unused"] == [axiom]
