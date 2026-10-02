"""Everything that talks to Lean, or reads Lean source.

  source.py  Lean source as text: declaration names, module paths, banned constructs
  repl.py    the persistent `leanprover-community/repl` processes
  env.py     the verifier: elaborate, check axioms, write the on-disk modules
"""

from .env import CheckResult, Diagnostic, LeanEnv, LeanError
from .repl import ReplError, ReplPool, ReplResponse, ReplSession, ReplTimeout
from .source import (
    DEFINITION_KINDS,
    banned_constructs,
    binder_names,
    declared_names,
    module_of,
    module_suffix,
    name_overreach,
    rename_declaration,
)

__all__ = [
    "CheckResult",
    "DEFINITION_KINDS",
    "Diagnostic",
    "LeanEnv",
    "LeanError",
    "ReplError",
    "ReplPool",
    "ReplResponse",
    "ReplSession",
    "ReplTimeout",
    "banned_constructs",
    "binder_names",
    "declared_names",
    "module_of",
    "module_suffix",
    "name_overreach",
    "rename_declaration",
]
