"""Everything the validator checks beyond the schema (SPEC §3.1 and §13). Each check yields its findings in the order of
the data; `checks_names`, `checks_items`, `checks_cells` and `checks_maps` hold them by subject."""

from __future__ import annotations

from typing import Any

from . import domain
from .checks_cells import check_cells, check_exponents
from .checks_elements import check_elements
from .checks_ext import check_ext_bound
from .checks_forms import check_forms
from .checks_items import (
    check_expressions,
    check_items,
    check_lean,
    check_lean_statements,
    check_localization,
    check_terms,
)
from .checks_maps import (
    check_base_rules,
    check_direct_sums,
    check_implications,
    check_map_constraints,
    check_maps_agree,
    check_sequences,
)
from .checks_names import (
    check_citation_roles,
    check_graph,
    check_ids,
    check_refs,
    check_titles,
    check_vocab,
)
from .findings import Finding
from .model import Atlas

# With one of these the model cannot expand the rules and families: the checks after them would raise.
NOT_EXPANDABLE = {
    "E010",
    "E015",
    "E016",
    "E023",
    "E025",
    "E026",
    "E050",
    "E053",
    "E095",
    "E097",
}


def check_all(plain: dict[str, Any]) -> list[Finding]:
    A = Atlas(plain)
    found = [
        *check_ids(plain),
        *check_titles(plain),
        *check_vocab(A, plain),
        *check_refs(A, plain),
        *check_expressions(A, plain),
        *check_terms(A, plain),
    ]
    if any(f.code in NOT_EXPANDABLE for f in found):
        return found
    found += [
        *check_items(A, plain),
        *check_localization(A, plain),
        *check_graph(A, plain),
        *check_cells(A, plain),
        *check_exponents(A, plain),
        *check_lean(A, plain),
        *check_implications(A, plain),
        *check_maps_agree(A),
        *check_direct_sums(A),
        *check_base_rules(A),
        *check_sequences(A, plain),
        *check_map_constraints(A, plain),
        *check_citation_roles(plain),
        *check_elements(A, plain),
        *check_forms(A, plain),
        *check_ext_bound(A, plain),
    ]
    if not any(f.severity == "error" for f in found):
        # SPEC §15.3: building raises if the validator missed something
        found += check_lean_statements(domain.build(plain), plain)
    return found
