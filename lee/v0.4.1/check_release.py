"""Run the formal model's correspondence cases on the tagged Rust core, in a temporary workspace."""
import argparse
import os
import re
import subprocess
import tempfile
import tomllib
from pathlib import Path

RELEASE = "347821138182b9daf09b5a8472ef003d959f51b2"
CORE = "lee/state_machine/core"
HERE = Path(__file__).resolve().parent
TAGGED_STACK_CASES = (
    "a_private_sibling_call_sees_the_state_its_earlier_siblings_subtree_left",
    "a_public_sibling_called_from_a_private_transition_sees_the_state_its_earlier_siblings_subtree_left",
    "a_private_sibling_called_from_a_public_transition_sees_the_state_its_earlier_siblings_subtree_left",
    "a_public_call_without_callbacks_keeps_an_empty_group_before_one_with_callbacks",
    "every_part_numbers_the_candidates_of_a_private_callbacks_public_subtree_alike",
    "a_generated_call_graph_runs_the_same_whole_and_split",
)


SOURCE = HERE


def git(*args):
    return subprocess.check_output(["git", *args], cwd=SOURCE)


def packages(lockfile):
    return {
        (p["name"], p["version"], p.get("source"), p.get("checksum"))
        for p in tomllib.loads(lockfile.decode())["package"]
    }


def check_case(workspace, args, case, env):
    result = subprocess.run([*args, "--", "--exact", case], cwd=workspace, env=env,
                            stdout=subprocess.PIPE, text=True)
    print(result.stdout, end="")
    result.check_returncode()
    if f"test {case} ... ok" not in result.stdout:
        raise ValueError(f"Tagged case did not run: {case}")


def check(workspace, offline, settlement=False):
    state_machine = "lee/state_machine"
    circuit = "lee/privacy_preserving_circuit"
    members = [CORE]
    sources = [CORE]
    if settlement:
        members += [state_machine, circuit, f"{state_machine}/test_methods", f"{state_machine}/test_methods/guest",
                    "lee/program_loader", "build_utils", "test_guest_core"]
        sources = [state_machine, circuit, "lee/program_loader", "build_utils", "test_guest_core",
                   "artifacts/lee/privacy_preserving_circuit"]
    paths = git("ls-tree", "--full-tree", "-r", "--name-only", RELEASE, *sources).decode().splitlines()
    for name in paths + ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"]:
        data = git("show", f"{RELEASE}:{name}")
        if name == "Cargo.toml":
            data, changed = re.subn(
                rb"(?ms)^members = \[.*?^\]",
                ("members = [" + ", ".join(f'"{m}"' for m in members) + "]").encode(), data, count=1
            )
            if changed != 1:
                raise ValueError("Could not select the tagged core workspace member")
        target = workspace / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)

    cases = (HERE / "release_cases.rs").read_text()
    with (workspace / CORE / "src/execution_state/tests.rs").open("a") as tests:
        tests.write("\n" + cases)
    lock = workspace / "Cargo.lock"
    pinned = packages(lock.read_bytes())
    args = ["cargo", "test", "-p", "lee_core", "--features", "host", "--lib"]
    if offline:
        args.append("--offline")
    run = subprocess.run(
        [*args, "--", "formal_release_", *TAGGED_STACK_CASES],
        cwd=workspace, stdout=subprocess.PIPE, text=True,
    )
    print(run.stdout, end="")
    run.check_returncode()
    added = set(re.findall(r"^fn (formal_release_\w+)\(\)", cases, re.MULTILINE))
    expected = added.union(TAGGED_STACK_CASES)
    passed = set(re.findall(r"^test \S+::(\w+) \.\.\. ok$", run.stdout, re.MULTILINE))
    if not added or passed != expected:
        raise ValueError(f"Expected release cases {expected}, passed {passed}")
    if settlement:
        fixture = (HERE / "release_settlement_case.rs").read_text()
        with (workspace / state_machine / "src/state/tests/privacy_preserving.rs").open("a") as tests:
            tests.write("\n" + fixture)
        command = ["cargo", "test", *(["--offline"] if offline else [])]
        # Development receipts run the tagged guest and validator without generating a succinct proof.
        env = dict(os.environ, RISC0_DEV_MODE="1")
        if offline:
            env["CARGO_NET_OFFLINE"] = "true"
        for case in ("formal_release_applied_projection", "formal_release_funded_history",
                     "formal_release_boundary_fee_table", "formal_release_private_updates_change_admission"):
            check_case(workspace, [*command, "-p", "lee", "--lib"],
                       f"state::tests::privacy_preserving::{case}", env)
        check_case(workspace, [*command, "-p", "privacy_preserving_circuit_program",
                               "--bin", "privacy_preserving_circuit"],
                   "output::tests::one_note_per_private_account_carries_its_touched_actor_states", env)
    drift = packages(lock.read_bytes()) - pinned
    if drift:
        raise ValueError(f"Isolated dependency resolution differs from the release lock: {drift}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--offline", action="store_true", help="use cached Cargo dependencies")
    parser.add_argument("--settlement", action="store_true",
                        help="also check applied receipts, funded payments, replay charges and private note output")
    parser.add_argument("--source", type=Path, default=HERE,
                        help="logos-execution-zone checkout containing the release commit")
    options = parser.parse_args()
    SOURCE = options.source
    with tempfile.TemporaryDirectory(prefix="lee-v041-check-") as directory:
        check(Path(directory), options.offline, options.settlement)
