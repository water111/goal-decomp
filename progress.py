#!/usr/bin/env python3
"""Build all 2001 GOAL versions and report progress against their reference objects."""

from collections import Counter
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / "goal_src/2001"
REFERENCE = ROOT / "goal-reference/jak1"
TARGET = ROOT / os.environ.get("CARGO_TARGET_DIR", "target")
GOALC = TARGET / "release" / ("goalc.exe" if os.name == "nt" else "goalc")

# Reference ID, display name, project relative to SOURCE.
VERSIONS = [
    ("20010901", "September Preview", "0901/project.gp"),
    ("20010918a", "JP Demo", "0918/project.gp"),
    ("20010918b", "US Cingular Demo", "0918/project.gp"),
    ("20011019", "October Prototype", "1019/project.gp"),
    ("20011030a", "US Retail", "1030/project-retail.gp"),
    ("20011030b", "EU OPS2M Demo", "1030/project-ops2m-demo.gp"),
    ("20011030c", "EU Demo", "1030/project-eu-demo.gp"),
    ("20011030d", "KR Retail", "1030/project-retail.gp"),
    ("20011103a", "EU Retail", "1103/project-eu-retail.gp"),
    ("20011103b", "JP Retail", "1103/project-jp-us-gh.gp"),
    ("20011103c", "US Greatest Hits", "1103/project-jp-us-gh.gp"),
]


def build(project):
    output = project.parent / "obj"
    for obj in output.glob("*.o"):
        obj.unlink()

    result = subprocess.run(
        [GOALC, project], cwd=ROOT, input="(m kernel engine)\n",
        text=True, capture_output=True,
    )
    # The REPL prints errors to stdout and can still exit successfully on EOF.
    if result.returncode or "ok" not in result.stdout.splitlines():
        details = "\n".join(filter(None, (result.stdout.strip(), result.stderr.strip())))
        raise RuntimeError(f"goalc failed\n{details}")
    return output


def fraction(count, total):
    return f"{count:,}/{total:,} ({count / total:.2%})"


def print_stats(stats):
    for label in ("Built", "Matching"):
        objects = fraction(stats[label], stats["objects"])
        size = fraction(stats[label + "_bytes"], stats["bytes"])
        print(f"  {label:<10}{objects} objects, {size} bytes")


def report(output, reference):
    sizes = {p.name: p.stat().st_size for p in reference.glob("*.o")}
    total = sum(sizes.values())
    if not total:
        raise RuntimeError(f"No reference object data in {reference}")

    built = matched = built_bytes = matched_bytes = 0
    differences = []
    for obj in sorted(output.glob("*.o")):
        if obj.name not in sizes:
            differences.append(f"{obj.name} has no reference (excluded)")
            continue

        expected = (reference / obj.name).read_bytes()
        actual = obj.read_bytes()
        built += 1
        built_bytes += len(expected)
        if actual == expected:
            matched += 1
            matched_bytes += len(expected)
            continue

        delta = abs(len(actual) - len(expected))
        # Count missing or extra trailing bytes as differences too.
        different = delta + sum(a != b for a, b in zip(actual, expected))
        size = f"built {len(actual):,} vs reference {len(expected):,}" if delta else "same size"
        differences.append(f"{obj.name} ({size}) — differing bytes: {different:,}")

    stats = Counter(objects=len(sizes), bytes=total, Built=built, Built_bytes=built_bytes,
                    Matching=matched, Matching_bytes=matched_bytes)
    print_stats(stats)
    for detail in differences:
        print(f"    {detail}")
    return stats


def main():
    try:
        subprocess.run(["cargo", "build", "--release", "--bin", "goalc"], cwd=ROOT, check=True)
    except (OSError, subprocess.CalledProcessError) as error:
        print(f"Compiler build failed — {error}", file=sys.stderr)
        return 1

    print("Byte totals use reference sizes. Only identical objects count as matching.")
    totals = Counter()
    successful = 0
    for version, name, project in VERSIONS:
        print(f"\n{version}  {name}", flush=True)
        try:
            output = build(SOURCE / project)
            totals.update(report(output, REFERENCE / version / "obj"))
            successful += 1
        except (OSError, RuntimeError) as error:
            print(f"  ERROR — {error}", file=sys.stderr)

    print(f"\nTotal ({successful}/{len(VERSIONS)} versions included)")
    if successful:
        print_stats(totals)
    else:
        print("  No successful builds")
    return int(successful != len(VERSIONS))


if __name__ == "__main__":
    sys.exit(main())
