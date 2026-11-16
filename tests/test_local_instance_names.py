from aftd.kb.store import Node
from aftd.lean.source import name_anonymous_local_instances


def test_anonymous_local_instances_are_stable_and_unique_per_node():
    helpers = "local instance : Decidable True := isTrue trivial\nlocal instance : Inhabited Nat := ⟨0⟩"
    first = name_anonymous_local_instances(helpers, "first_node")
    assert first == name_anonymous_local_instances(helpers, "first_node")
    assert first == name_anonymous_local_instances(first, "first_node")
    assert first != name_anonymous_local_instances(helpers, "second_node")
    assert first.count("local instance  aftdLocal_") == 2
    assert "_0 :" in first and "_1 :" in first


def test_comments_literals_and_explicit_names_are_unchanged():
    source = '''/-
local instance : Commented := x
-/
def text := r#"local instance : String"#
local instance explicitName : Inhabited Nat := ⟨0⟩
noncomputable local instance (priority := 10) : Inhabited Bool := ⟨true⟩
'''
    result = name_anonymous_local_instances(source, "owner")
    assert "local instance : Commented := x" in result
    assert 'r#"local instance : String"#' in result
    assert "local instance explicitName :" in result
    assert result.count("aftdLocal_") == 1


def test_node_source_materialises_named_local_instance():
    node = Node(id="id", name="sample_node", kind="theorem", topic="t",
                statement="theorem sample_node : True", proof=":= by trivial",
                meta={"helpers": "local instance : Inhabited Nat := ⟨0⟩"})
    assert "local instance  aftdLocal_" in node.source()
    assert node.meta["helpers"] == "local instance : Inhabited Nat := ⟨0⟩"
