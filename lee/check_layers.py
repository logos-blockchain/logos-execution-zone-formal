"""Check the Lean imports of the LEE libraries. Run with lake env python3 check_layers.py."""
import subprocess
import tomllib
from pathlib import Path


PROJECT = Path(__file__).resolve().parent
BUILD = (PROJECT / ".lake/build/lib/lean").resolve()
ALLOWED = {
    "ActorCoalgebra": {"ActorCoalgebra"},
    "Idealization": {"ActorCoalgebra", "Idealization"},
    "ReleaseModel": {"ActorCoalgebra", "ReleaseModel"},
    "Refinement": {"ActorCoalgebra", "Idealization", "ReleaseModel", "Refinement"},
}


def main():
    libraries = tomllib.loads((PROJECT / "lakefile.toml").read_text())["lean_lib"]
    owners = {}
    sources = {}
    for library in libraries:
        base = PROJECT / library.get("srcDir", ".")
        for module in library["roots"]:
            if module in owners:
                raise SystemExit(f"{module} belongs to two libraries")
            owners[module] = library["name"]
            sources[module] = base.joinpath(*module.split(".")).with_suffix(".lean")

    # The optional VCVio subpackage has its own Lake configuration.
    files = {p for base in {p.parent for p in sources.values()} for p in base.glob("*.lean")}
    if missing := files - set(sources.values()):
        raise SystemExit(f"Declare a library for {', '.join(sorted(p.name for p in missing))}")

    for module, source in sources.items():
        deps = subprocess.check_output(["lean", "--deps", str(source)], cwd=PROJECT, text=True)
        for dep in deps.splitlines():
            path = (PROJECT / dep).resolve()
            if path.is_relative_to(BUILD):
                imported = ".".join(path.relative_to(BUILD).with_suffix("").parts)
                if owners.get(imported) not in ALLOWED[owners[module]]:
                    raise SystemExit(f"{owners[module]} module {module} imports {imported} "
                                     f"from {owners.get(imported, 'an undeclared library')}")
    print(f"Verified import boundaries for {len(sources)} LEE modules.")


if __name__ == "__main__":
    main()
