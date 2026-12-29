"""Combinatorial verification of the rank count in Theorem B.

For each N and weight n it enumerates all primitive Dirichlet characters chi
with conductor dividing N and chi(-1) = (-1)^(n-1), and reports their number.

This checks only the character-theoretic count, not transcendence.
"""
from __future__ import annotations

import cmath
import itertools
import json
import math
from functools import lru_cache
from pathlib import Path

import sys

OUT = Path(__file__).resolve().parent.parent / "results"
OUT.mkdir(exist_ok=True)


def units(d: int) -> list[int]:
    if d == 1:
        return []
    return [a for a in range(1, d) if math.gcd(a, d) == 1]


def order_mod(a: int, d: int) -> int:
    if d == 1:
        return 1
    x, k = a % d, 1
    while x != 1 % d:
        x = (x * a) % d
        k += 1
    return k


def generated_subgroup(gens: list[int], d: int) -> set[int]:
    if d == 1:
        return {0}
    sub = {1 % d}
    changed = True
    while changed:
        changed = False
        for a in list(sub):
            for g in gens:
                b = (a * g) % d
                if b not in sub:
                    sub.add(b)
                    changed = True
    return sub


def canonical(values: dict[int, complex]) -> tuple:
    return tuple(
        (a, round(v.real, 7), round(v.imag, 7)) for a, v in sorted(values.items())
    )


def _nth_roots_of(value: complex, r: int) -> list[complex]:
    """All z with z**r == value (r small)."""
    rho = abs(value) ** (1.0 / r)
    theta = cmath.phase(value)
    return [
        rho * cmath.exp(1j * (theta + 2 * math.pi * k) / r) for k in range(r)
    ]


@lru_cache(maxsize=None)
def characters(d: int) -> tuple[dict[int, complex], ...]:
    """All Dirichlet characters modulo d (values on units; zero elsewhere)."""
    if d == 1:
        return ({1: 1.0 + 0.0j},)
    U = units(d)

    def rec(H: set[int], vals: dict[int, complex]) -> list[dict[int, complex]]:
        if H == set(U):
            return [dict(vals)]
        g = next(u for u in U if u not in H)
        # order of g modulo H: smallest r>0 with g^r in H
        r, p = 1, g % d
        while p not in H:
            p = (p * g) % d
            r += 1
        base = vals[p]  # chi(g^r) is already determined on H
        out: list[dict[int, complex]] = []
        for z in _nth_roots_of(base, r):
            newvals = dict(vals)
            for h, vh in vals.items():
                hh = h
                zz = 1.0 + 0.0j
                for _ in range(r):
                    newvals[hh] = vh * zz
                    hh = (hh * g) % d
                    zz *= z
            # recompute values robustly: every element of H' uniquely h*g^j
            merged: dict[int, complex] = {}
            for h, vh in vals.items():
                hh, zz = h, 1.0 + 0.0j
                for _ in range(r):
                    merged[hh] = vh * zz
                    hh = (hh * g) % d
                    zz *= z
            out.extend(rec(generated_subgroup(list(H) + [g], d), merged))
        return out

    raw = rec({1 % d}, {1 % d: 1.0 + 0.0j})
    seen: dict[tuple, dict[int, complex]] = {}
    for table in raw:
        seen[canonical(table)] = table
    return tuple(seen.values())


def conductor(d: int, table: dict[int, complex]) -> int:
    """Conductor of a character modulo d, given its values on units."""
    if d == 1:
        return 1
    U = units(d)
    for d2 in range(1, d):
        if d % d2 != 0:
            continue
        factor = {}
        ok = True
        for u in U:
            key = u % d2
            if key in factor:
                if abs(factor[key] - table[u]) > 1e-6:
                    ok = False
                    break
            else:
                factor[key] = table[u]
        if ok:
            return d2
    return d


def primitive_characters(d: int) -> list[tuple[dict[int, complex], complex]]:
    out = []
    for table in characters(d):
        if conductor(d, table) == d:
            parity = 1.0 if d == 1 else table.get(d - 1, 0.0)
            out.append((table, parity))
    return out


def count_for(n: int, N: int) -> int:
    want = 1.0 if (n - 1) % 2 == 0 else -1.0
    cnt = 0
    for d in range(1, N + 1):
        if N % d:
            continue
        for table, parity in primitive_characters(d):
            if abs(parity - want) < 1e-6:
                cnt += 1
    return cnt


def total_primitive_divisors(N: int) -> int:
    """Sanity check: should equal phi(N)."""
    cnt = 0
    for d in range(1, N + 1):
        if N % d == 0:
            cnt += len(primitive_characters(d))
    return cnt


def phi(n: int) -> int:
    r = n
    n = n if n > 1 else 1
    p = 2
    x = n
    while p * p <= x:
        if x % p == 0:
            while x % p == 0:
                x //= p
            r -= r // p
        p += 1
    if x > 1:
        r -= r // x
    return max(r, 0) if n > 0 else 0


def main() -> None:
    Ns = list(range(1, 21))
    weights = [2, 3, 4, 5, 6]
    table: dict[str, dict[str, int]] = {}
    for n in weights:
        row = {}
        for N in Ns:
            c = count_for(n, N)
            row[str(N)] = c
            assert total_primitive_divisors(N) == phi(N), (N, total_primitive_divisors(N), phi(N))
            # closed form (1bis) in the paper
            if N >= 3:
                assert c == phi(N) // 2, (n, N, c, phi(N) // 2)
            else:
                assert c == (1 if n % 2 == 1 else 0), (n, N, c)
        table[str(n)] = row
    (OUT / "root_rank_table.json").write_text(
        json.dumps(table, indent=2), encoding="utf-8"
    )
    lines = ["| N | " + " | ".join(f"n={n}" for n in weights) + " |"]
    lines.append("|---|" + "|".join(["---"] * len(weights)) + "|")
    for N in Ns:
        lines.append("| " + str(N) + " | " + " | ".join(str(table[str(n)][str(N)]) for n in weights) + " |")
    md = "\n".join(lines) + "\n"
    (OUT / "root_rank_table.md").write_text(md, encoding="utf-8")
    print(md)


if __name__ == "__main__":
    sys.exit(main())
