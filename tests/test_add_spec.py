"""Reject malformed add specs before opening stores or running Lean."""

import json
from types import SimpleNamespace

import pytest

from aftd import cli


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
