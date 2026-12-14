#!/usr/bin/env python3

# Derives the per-module `build/module/*` measurements and the summed `build/profile/*` and
# `build/stat/*` measurements from the raw outputs that the wrappers in `fake_root/bin` leave in a
# directory. The results are appended onto the measurements file.

import argparse
import json
import re
from collections import Counter
from pathlib import Path

BENCHMARK = "build"


class Measurements:
    def __init__(self, output: Path) -> None:
        self.output = output
        self.lines: list[str] = []

    def save(self, metric: str, value: float, unit: str | None = None) -> None:
        data = {"metric": metric, "value": value}
        if unit is not None:
            data["unit"] = unit
        self.lines.append(json.dumps(data))

    def flush(self) -> None:
        with open(self.output, "a") as f:
            f.writelines(f"{line}\n" for line in self.lines)


def get_module(setup: Path) -> str:
    with open(setup) as f:
        return json.load(f)["name"]


def save_bytes(out: Measurements, topic: str, path: Path, suffix: str) -> None:
    try:
        size = path.with_suffix(suffix).stat().st_size
    except FileNotFoundError:
        return
    out.save(f"{topic}//bytes {suffix}", size, "B")


def sibling(raw: Path, ext: str) -> Path:
    return raw.parent / (raw.name + ext)


def save_perf(out: Measurements, topic: str, raw: Path) -> None:
    perf: dict[str, float] = {}
    with open(sibling(raw, ".perf")) as f:
        for line in f:
            data = json.loads(line)
            if "event" in data and "counter-value" in data:
                perf[data["event"]] = float(data["counter-value"])
    for metric in ["cycles", "instructions"]:
        # Without the corresponding permissions, we only get the userspace versions of the counters
        value = perf.get(f"{metric}:u", perf.get(f"{metric}:u:u"))
        if value is not None:
            out.save(f"{topic}//{metric}", value)


def save_profile(out: Measurements, prefix: str, stderr: str) -> None:
    # Output of `--profile`/`-Dprofiler=true`; see timeit.cpp for the time format
    for line in stderr.splitlines():
        if match := re.fullmatch(r"\t(.*) ([\d.]+)(m?s)", line):
            seconds = float(match.group(2))
            if match.group(3) == "ms":
                seconds = seconds / 1000
            out.save(f"{BENCHMARK}/profile/{prefix}{match.group(1)}//wall-clock", seconds, "s")


def save_stat(out: Measurements, prefix: str, stdout: str) -> None:
    # Output of `--stat`
    stat = Counter[str]()
    for line in stdout.splitlines():
        if match := re.fullmatch(r"number of (imported .*):\s+(\d+)$", line):
            stat[match.group(1)] += int(match.group(2))
    for name, count in stat.items():
        if count > 0:
            if name.endswith("bytes"):
                out.save(f"{BENCHMARK}/stat/{prefix}{name}//bytes", count, "B")
            else:
                out.save(f"{BENCHMARK}/stat/{prefix}{name}//amount", count)


def parse_lean_args(args: list[str]) -> dict[str, str]:
    # The source file is the first positional argument; the other ones we need take a value
    options = {
        "--setup": "setup",
        "-i": "ilean",
        "--i": "ilean",
        "-o": "olean",
        "--o": "olean",
        "-c": "c",
        "--plugin": "plugin",
    }
    parsed: dict[str, str] = {}
    i = 0
    while i < len(args):
        arg = args[i]
        if arg in options and i + 1 < len(args):
            parsed.setdefault(options[arg], args[i + 1])
            i += 2
            continue
        if not arg.startswith("-"):
            parsed.setdefault("lean", arg)
        i += 1
    return parsed


def process(out: Measurements, raw: Path) -> None:
    cwd, *args = sibling(raw, ".args").read_text().split("\0")[:-1]
    path = lambda p: Path(cwd) / p
    stdout = sibling(raw, ".out").read_text(errors="replace")
    stderr = sibling(raw, ".err").read_text(errors="replace")

    if raw.name.startswith("leanir."):
        setup, ir, c = (path(p) for p in args[:3])
        module = get_module(setup)
        topic = f"{BENCHMARK}/module/ir/{module}"
        save_perf(out, topic, raw)
        save_profile(out, "ir/", stderr)
        save_stat(out, "ir/", stdout)
        save_bytes(out, topic, ir, ".ir")
        save_bytes(out, topic, c, ".c")
    else:
        parsed = parse_lean_args(args)
        module = get_module(path(parsed["setup"]))
        topic = f"{BENCHMARK}/module/{module}"
        with open(path(parsed["lean"])) as f:
            out.save(f"{topic}//lines", sum(1 for _ in f))
        save_perf(out, topic, raw)
        save_profile(out, "", stderr)
        save_stat(out, "", stdout)
        if "ilean" in parsed:
            save_bytes(out, topic, path(parsed["ilean"]), ".ilean")
        if "olean" in parsed:
            olean = path(parsed["olean"])
            for suffix in [".olean", ".olean.server", ".olean.private"]:
                save_bytes(out, topic, olean, suffix)


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("raw", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()

    out = Measurements(args.out)
    for raw in sorted(args.raw.glob("*.args")):
        process(out, raw.parent / raw.stem)
    out.flush()


if __name__ == "__main__":
    main()
