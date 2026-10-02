"""The DeepSeek adapter must answer every tool call, in order.

DeepSeek rejects (400) an assistant turn whose `tool_calls` are not each followed
by a tool message, and the agent loop hands the adapter something shaped quite
differently: one user turn carrying N `tool_result` blocks plus, near the end of
the turn budget, a trailing text note. Flattening that wrong is not a subtle
degradation -- it is a hard 400 partway into a proof attempt, which is exactly
when the run has the most state to lose. Run with
`python3 tests/test_deepseek_messages.py`; needs no API key and no network.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))

from aftd.config import ModelSpec
from aftd.llm.deepseek import (
    THINKING_FLOOR,
    Block,
    DeepSeekLLM,
    _blocks_of,
    _to_messages,
    _usage,
)

FAILED: list[str] = []


def check(cond: bool, label: str) -> None:
    print(f"  {'ok  ' if cond else 'FAIL'} {label}")
    if not cond:
        FAILED.append(label)


def test_tool_results_each_get_a_message() -> None:
    """Two parallel calls + a budget note -> 2 tool messages, then the note."""
    print("parallel tool results")
    assistant = [
        Block("thinking", {}, text="let me check both"),
        Block("text", {}, text="Checking."),
        Block("tool_use", {}, id="call_a", name="lean_check", input={"code": "x"}),
        Block("tool_use", {}, id="call_b", name="lean_check", input={"code": "y"}),
    ]
    history = [
        {"role": "user", "content": "prove it"},
        {"role": "assistant", "content": assistant},
        {
            "role": "user",
            "content": [
                {"type": "tool_result", "tool_use_id": "call_a", "content": "ok"},
                {
                    "type": "tool_result",
                    "tool_use_id": "call_b",
                    "content": "boom",
                    "is_error": True,
                },
                {"type": "text", "text": "[budget] LAST TURN."},
            ],
        },
    ]
    out = _to_messages("be terse", history)
    roles = [m["role"] for m in out]
    check(
        roles == ["system", "user", "assistant", "tool", "tool", "user"],
        f"role order is system/user/assistant/tool/tool/user (got {roles})",
    )

    a = out[2]
    ids_called = [c["id"] for c in a.get("tool_calls", [])]
    ids_answered = [m["tool_call_id"] for m in out if m["role"] == "tool"]
    check(
        ids_called == ids_answered == ["call_a", "call_b"],
        "every tool_call_id is answered exactly once, in call order",
    )
    check(
        all(out[i]["role"] == "tool" for i in (3, 4)) and out[5]["role"] == "user",
        "the budget note lands after both tool messages, not between them",
    )
    check(
        "Error:" in out[4]["content"],
        "is_error is carried in-band (DeepSeek has no error flag)",
    )
    check(
        "reasoning_content" not in a and a["content"] == "Checking.",
        "thinking is dropped from the replayed assistant turn",
    )
    check(
        json.loads(a["tool_calls"][0]["function"]["arguments"]) == {"code": "x"},
        "tool input is re-encoded as a JSON string",
    )


def test_empty_and_string_turns() -> None:
    print("degenerate turns")
    out = _to_messages("", [{"role": "user", "content": "hi"}])
    check(
        out == [{"role": "user", "content": "hi"}],
        "an empty system prompt produces no system message",
    )
    out = _to_messages("s", [{"role": "user", "content": "   "}])
    check(
        [m["role"] for m in out] == ["system"],
        "a whitespace-only user turn is dropped, not sent empty",
    )
    # A turn of pure tool results must not grow a trailing empty user message:
    # DeepSeek 400s on empty content.
    out = _to_messages(
        "",
        [
            {
                "role": "user",
                "content": [
                    {"type": "tool_result", "tool_use_id": "c1", "content": ""}
                ],
            }
        ],
    )
    check(
        len(out) == 1 and out[0]["content"] == "(no output)",
        "an empty tool result becomes a placeholder, and adds no user message",
    )


def test_blocks_and_usage() -> None:
    print("response decoding")
    blocks, malformed = _blocks_of(
        {
            "content": "",
            "reasoning_content": "thinking hard",
            "tool_calls": [
                {
                    "id": "c9",
                    "type": "function",
                    "function": {
                        "name": "submit",
                        "arguments": '{"proof": "by norm_num"}',
                    },
                }
            ],
        }
    )
    kinds = [b.type for b in blocks]
    check(
        kinds == ["thinking", "tool_use"],
        f"empty content yields no text block (got {kinds})",
    )
    check(blocks[1].input == {"proof": "by norm_num"}, "arguments are parsed")

    check(malformed == [], "a well-formed call reports nothing malformed")

    # A truncated call must NOT arrive looking like a successful one: the
    # round-trip judge reads the arguments as its verdict, so an empty dict
    # there is a confident wrong answer instead of a retryable failure.
    bad, bad_names = _blocks_of(
        {
            "content": "",
            "tool_calls": [
                {
                    "id": "c1",
                    "function": {"name": "submit", "arguments": '{"proof": "by no'},
                }
            ],
        }
    )
    check(
        [b.type for b in bad] == [],
        "a call with truncated arguments is dropped, not passed off as empty input",
    )
    check(bad_names == ["submit"], "the dropped call is reported by name")

    u = _usage(
        {
            "prompt_tokens": 336,
            "completion_tokens": 82,
            "prompt_cache_hit_tokens": 256,
            "prompt_cache_miss_tokens": 80,
            "completion_tokens_details": {"reasoning_tokens": 29},
        }
    )
    check(
        u.input_tokens == 80 and u.cache_read_input_tokens == 256,
        "cache hit/miss split comes straight from DeepSeek's own counters",
    )
    check(
        u.output_tokens == 82,
        "reasoning tokens are not added twice (completion_tokens includes them)",
    )


def _sent_body(**spec_kw) -> dict:
    """The request body `call` would post, captured without a network round trip."""
    llm = DeepSeekLLM(api_key="x")
    captured: dict = {}

    def fake_post(body: dict) -> dict:
        captured.update(body)
        return {
            "choices": [{"finish_reason": "stop", "message": {"content": "hi"}}],
            "usage": {},
        }

    llm._post = fake_post  # type: ignore[method-assign]
    llm.call(
        spec=ModelSpec(model="deepseek-flash", **spec_kw),
        system="s",
        messages=[{"role": "user", "content": "q"}],
        tools=[
            {
                "name": "t",
                "description": "d",
                "input_schema": {"type": "object", "properties": {}},
            }
        ],
    )
    return captured


def test_thinking_switch_is_explicit() -> None:
    """`thinking=False` must actually switch reasoning off, and may then force the tool.

    Omitting `reasoning_effort` leaves reasoning ON, so the flag has to say
    "none" out loud or it is a promise the request never keeps. Forcing the tool
    is only legal once reasoning is off -- thinking mode 400s on a forced choice.
    """
    print("thinking switch")
    off = _sent_body(thinking=False, effort="high", max_tokens=8000)
    check(
        off.get("reasoning_effort") == "none",
        f"thinking=False says reasoning_effort=none (sent {off.get('reasoning_effort')!r})",
    )
    check(
        off.get("tool_choice") == "required",
        "with reasoning off the tool call is forced, not merely offered",
    )
    check(
        off.get("max_tokens") == 8000,
        "no reasoning means no need for the floor, so the budget is left alone",
    )

    on = _sent_body(thinking=True, effort="xhigh", max_tokens=8000)
    check(
        on.get("reasoning_effort") == "high",
        f"xhigh saturates at high (sent {on.get('reasoning_effort')!r})",
    )
    check(
        on.get("tool_choice") == "auto",
        "thinking mode keeps tool_choice auto, which is all it accepts",
    )
    check(
        on.get("max_tokens") == THINKING_FLOOR,
        f"an 8k budget is raised to the floor when reasoning is on "
        f"(sent {on.get('max_tokens')})",
    )


def test_reasoning_gets_headroom() -> None:
    """Reasoning shares max_tokens, so the floor has to clear a real judge call."""
    print("reasoning headroom")
    # Measured on this workload: a judge call at the curriculum's 8k verifier
    # budget spent ~3.9k on reasoning and was truncated before its arguments
    # closed; a `formalize` call spent 9.9k on reasoning alone; and a 16k floor
    # still truncated a `report_lean_verdict` mid-arguments during a live run.
    check(
        THINKING_FLOOR > 16384,
        f"the floor clears the 16k that was still observed truncating "
        f"(is {THINKING_FLOOR})",
    )
    check(
        max(48000, THINKING_FLOOR) == 48000,
        "the floor never lowers a budget the config set higher",
    )


if __name__ == "__main__":
    test_thinking_switch_is_explicit()
    test_reasoning_gets_headroom()
    test_tool_results_each_get_a_message()
    test_empty_and_string_turns()
    test_blocks_and_usage()
    print("\nFAILED:" if FAILED else "\nall checks passed")
    for f in FAILED:
        print("  -", f)
    sys.exit(1 if FAILED else 0)
