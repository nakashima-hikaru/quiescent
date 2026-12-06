# Developer and CI command surface. Keep the CI workflow aligned with these recipes.

miri-toolchain := "nightly-2026-09-28"
# Nightly used for rustdoc JSON by cargo-public-api.
public-api-toolchain := "nightly-2026-09-28"

default:
    @just --list

# Managed Python tooling, shared by local development and CI.
python-setup:
    uv sync --project tools --locked

python-check:
    uv run --project tools --locked ruff check tools
    uv run --project tools --locked ruff format --check tools
    uv run --project tools --locked ty check --project tools --error-on-warning
    uv run --project tools --locked python -B -m unittest discover -s tools/tests -p 'test_*.py'

python-format:
    uv run --project tools --locked ruff check --fix tools
    uv run --project tools --locked ruff format tools

fmt:
    cargo fmt --all -- --check

# Build the API reference; missing or ambiguous links block release.
doc:
    RUSTDOCFLAGS="-D warnings" cargo doc --all-features --no-deps --locked

# Audit every direct catch reference, including test and macro token streams.
panic-boundaries:
    uv run --project tools --locked python -B -m quiescent_tools.check_panic_boundaries

# Compile valid and invalid callers against private capability typestates.
typestate:
    uv run --project tools --locked python -B -m quiescent_tools.check_typestate

# Fail when the public API differs from the reviewed snapshot in public-api.txt.
public-api:
    cargo +{{public-api-toolchain}} public-api --all-features -sss --color never | diff -u public-api.txt -

# Regenerate the public API snapshot after an intended API change.
public-api-update:
    cargo +{{public-api-toolchain}} public-api --all-features -sss --color never > public-api.txt

clippy:
    cargo clippy --all-targets --all-features --locked

test:
    cargo test --all-features --locked

miri-setup:
    rustup toolchain install {{miri-toolchain}} --profile minimal --component miri,rust-src

# Pointer, aliasing and ownership regression tests under both borrow models.
miri:
    CARGO_BUILD_WARNINGS=allow cargo +{{miri-toolchain}} miri test --lib --locked -- miri_
    CARGO_BUILD_WARNINGS=allow MIRIFLAGS="-Zmiri-tree-borrows" cargo +{{miri-toolchain}} miri test --lib --locked -- miri_

# Audit the Verus trusted boundary (no assumes, only approved external bodies).
verus-audit:
    uv run --project tools --locked python -B -m quiescent_tools.check_verus_tcb

# Verify all Verus proof targets.
verus-refinement:
    uv run --project tools --locked python -B -m quiescent_tools.check_verus_refinement

verus: verus-audit verus-refinement

deny:
    cargo deny --locked check

# Assemble and build the registry archive without publishing.
package-check:
    cargo package --locked

quick: fmt python-check panic-boundaries typestate clippy test

check: quick doc public-api deny package-check
