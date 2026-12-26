#!/usr/bin/env python3
"""Hermetic integer-only verification and number generation for the necklace swap graph paper.

Computes:
  1. Exhaustive bitmask all-pairs BFS across all 153 ordered contents (s, t) with s + t <= 18
     (31,201 vertices, 39,552,015 ordered pairs), checking connectivity, diam == D(s,t),
     ecc(R(s,t)) == D(s,t), the even-content diametral pair characterization, odd-content
     Conjecture 9 through 18 beads, and radius == ceil(D/2) through 18 beads.
  2. Explicit partner pile-cost checks across all 4,560 ordered contents with s + t <= 96.
  3. Exact G(5,6) Concept-in-Action BFS check (42 vertices, eccentricity 7 = D(5,6)).
  4. The 8 x 8 diameter table for Table 1.
  5. Burnside content/vertex counts matching the archived 28-bead, 400-bead, and (11,15)
     falsification logs.
"""

from __future__ import annotations

from collections import deque
from itertools import combinations
from math import comb, gcd
from pathlib import Path

from ouropen_emit import Emitter

BFS_MAX_BEADS = 18
PARTNER_MAX_BEADS = 96
TABLE_MAX_ST = 8
BOX_S = 5
BOX_T = 6
REC28_MAX_BEADS = 28
REC400_MAX_BEADS = 400
EX_RAD_S = 11
EX_RAD_T = 15


def lam(q: int) -> int:
    """M(q) = floor(q^2 / 4): total cyclic distance from one site of C_q."""
    assert isinstance(q, int) and q >= 1
    return (q * q) // 4


def diameter_formula(s: int, t: int) -> int:
    """D(s,t) = min(floor(t M(s)/s), floor(s M(t)/t)) for positive s, t."""
    assert isinstance(s, int) and isinstance(t, int) and s >= 1 and t >= 1
    return min((t * lam(s)) // s, (s * lam(t)) // t)


def phi(n: int) -> int:
    """Euler totient via exact gcd counts."""
    return sum(1 for k in range(1, n + 1) if gcd(k, n) == 1)


def necklace_count(s: int, t: int) -> int:
    """Necklaces with s black and t white beads up to rotation via Burnside's lemma."""
    assert isinstance(s, int) and isinstance(t, int) and s >= 1 and t >= 1
    n = s + t
    g = gcd(s, t)
    total = sum(phi(e) * comb(n // e, s // e) for e in range(1, g + 1) if g % e == 0)
    assert total % n == 0
    return total // n


def ordered_contents(max_beads: int) -> list[tuple[int, int]]:
    """All ordered pairs (s, t) with s, t >= 1 and s + t <= max_beads."""
    assert max_beads >= 2
    return [(s, n - s) for n in range(2, max_beads + 1) for s in range(1, n)]


def burnside_totals(max_beads: int) -> tuple[int, int, int, int, int]:
    """Return (contents, vertices, ordered_pairs, even_ordered_pairs, even_contents)."""
    cs = ordered_contents(max_beads)
    counts = {c: necklace_count(*c) for c in cs}
    even_cs = [c for c in cs if c[0] % 2 == 0 and c[1] % 2 == 0]
    return (
        len(cs),
        sum(counts.values()),
        sum(v * v for v in counts.values()),
        sum(counts[c] ** 2 for c in even_cs),
        len(even_cs),
    )


def cyc(q: int, x: int, y: int) -> int:
    """Shortest cyclic step distance on C_q."""
    d = (x - y) % q
    return min(d, q - d)


def pile_costs(g: list[int]) -> list[int]:
    """Pile potential P_g(x) across all sites x in C_s."""
    q = len(g)
    return [sum(g[j] * cyc(q, x, j) for j in range(q)) for x in range(q)]


def even_partner(s: int, t: int) -> list[int]:
    """Lemma 7(1): t/2 units placed at antipodal sites 0 and s/2."""
    g = [0] * s
    g[0] += t // 2
    g[s // 2] += t // 2
    return g


def odd_partner(s: int, t: int) -> list[int]:
    """Lemma 7(2): stride-a pairs (with uniform layer when t is odd, t >= s)."""
    a = (s - 1) // 2
    c = t % 2
    g = [c] * s
    h2 = t - c * s
    assert h2 >= 0 and h2 % 2 == 0
    for k in range(h2 // 2):
        g[(k * a) % s] += 1
        g[((k + 1) * a) % s] += 1
    assert sum(g) == t
    return g


def verify_partner(s: int, t: int) -> bool:
    """Verify min_x P_g(x) == D(s, t) for the proof partner (or singleton base case)."""
    d = diameter_formula(s, t)
    if s % 2 == 0 and t % 2 == 0:
        g = even_partner(s, t)
    else:
        p, q = s, t
        if p % 2 == 0 or (q % 2 == 1 and q < p):
            p, q = q, p
        if p == 1:
            return d == 0
        g = odd_partner(p, q)
    costs = pile_costs(g)
    return min(costs) == d


def has_repeated_half_int(x: int, n: int) -> bool:
    """Return True iff the n-bit necklace x has a cyclic rotation w ++ w."""
    if n % 2 != 0:
        return False
    half = n // 2
    low_mask = (1 << half) - 1
    full_mask = (1 << n) - 1
    cur = x
    for _ in range(n):
        if (cur & low_mask) == (cur >> half):
            return True
        cur = ((cur >> 1) | ((cur & 1) << (n - 1))) & full_mask
    return False


def verify_exhaustive_bfs(max_beads: int) -> dict[str, int]:
    """Run bitmask all-pairs BFS across all G(s,t) with s + t <= max_beads."""
    total_contents = 0
    total_verts = 0
    total_pairs = 0
    total_even_contents = 0
    total_even_pairs = 0
    total_odd_contents = 0

    for n in range(2, max_beads + 1):
        full_mask = (1 << n) - 1
        for s in range(1, n):
            t = n - s
            total_contents += 1
            verts: list[int] = []
            canon_map: dict[int, int] = {}
            for comb in combinations(range(n), s):
                x = 0
                for bit in comb:
                    x |= 1 << bit
                if x in canon_map:
                    continue
                rots = []
                cur = x
                best = x
                for _ in range(n):
                    rots.append(cur)
                    if cur < best:
                        best = cur
                    cur = ((cur >> 1) | ((cur & 1) << (n - 1))) & full_mask
                idx = len(verts)
                verts.append(best)
                for rot in rots:
                    canon_map[rot] = idx

            v_count = len(verts)
            assert v_count == necklace_count(s, t), (s, t)
            total_verts += v_count
            total_pairs += v_count * v_count

            adj: list[list[int]] = []
            for v in verts:
                nbrs: set[int] = set()
                for i in range(n):
                    j = (i + 1) % n
                    if ((v >> i) & 1) != ((v >> j) & 1):
                        u = v ^ (1 << i) ^ (1 << j)
                        nbrs.add(canon_map[u])
                nbrs.discard(canon_map[v])
                adj.append(sorted(nbrs))

            two_run_word = (1 << s) - 1
            r_idx = canon_map[two_run_word]
            ecc: list[int] = []
            diam_pairs_list: list[tuple[int, int]] = []
            expected_d = diameter_formula(s, t)

            for src in range(v_count):
                dist = [-1] * v_count
                dist[src] = 0
                q = deque([src])
                max_d = 0
                while q:
                    u = q.popleft()
                    du = dist[u] + 1
                    for w in adj[u]:
                        if dist[w] < 0:
                            dist[w] = du
                            if du > max_d:
                                max_d = du
                            q.append(w)
                assert min(dist) >= 0, ("disconnected", s, t)
                ecc.append(max_d)
                if max_d == expected_d:
                    for dst, dval in enumerate(dist):
                        if dval == expected_d:
                            diam_pairs_list.append((src, dst))

            actual_diam = max(ecc)
            actual_rad = min(ecc)
            assert actual_diam == expected_d, (s, t, actual_diam, expected_d)
            assert ecc[r_idx] == expected_d, (s, t, ecc[r_idx], expected_d)
            assert actual_rad == (expected_d + 1) // 2, (s, t, actual_rad, expected_d)

            if s % 2 == 0 and t % 2 == 0:
                total_even_contents += 1
                total_even_pairs += v_count * v_count
                half_flags = [has_repeated_half_int(v, n) for v in verts]
                expected_set = {
                    (a, b)
                    for a in range(v_count)
                    for b in range(v_count)
                    if (a == r_idx and half_flags[b]) or (b == r_idx and half_flags[a])
                }
                assert set(diam_pairs_list) == expected_set, (s, t)
                assert len(expected_set) == 2 * necklace_count(s // 2, t // 2), (s, t)
            else:
                total_odd_contents += 1
                if expected_d > 0:
                    assert all(a == r_idx or b == r_idx for a, b in diam_pairs_list), (s, t)

    return {
        "contents": total_contents,
        "vertices": total_verts,
        "ordered_pairs": total_pairs,
        "even_contents": total_even_contents,
        "even_pairs": total_even_pairs,
        "odd_contents": total_odd_contents,
    }


def verify_concept_box() -> tuple[int, int]:
    """Verbatim replay of Box 1 (Concept in Action) for G(5, 6)."""
    c = lambda w: min(w[i:] + w[:i] for i in range(len(w)))
    D = lambda s, t: min(t * (s * s // 4) // s, s * (t * t // 4) // t)
    R = c((1,) * 5 + (0,) * 6)
    d, todo = {R: 0}, [R]
    for u in todo:
        for i in range(len(u)):
            v = list(u); j = (i + 1) % len(u)
            v[i], v[j] = v[j], v[i]; v = c(tuple(v))
            if v not in d: d[v] = d[u] + 1; todo.append(v)
    assert max(d.values()) == D(5, 6) == 7
    return len(d), max(d.values())


def main() -> None:
    em = Emitter(Path(__file__).resolve().parent / "numbers.json")

    bfs_max = em.emit("bfs18_max_beads", BFS_MAX_BEADS, note="input_param: exhaustive BFS bead limit")
    bfs_stats = verify_exhaustive_bfs(bfs_max)
    b_contents, b_verts, b_pairs, b_even_pairs, b_even_cs = burnside_totals(bfs_max)

    em.check("bfs_matches_burnside_contents", bfs_stats["contents"] == b_contents)
    em.check("bfs_matches_burnside_vertices", bfs_stats["vertices"] == b_verts)
    em.check("bfs_matches_burnside_pairs", bfs_stats["ordered_pairs"] == b_pairs)
    em.check("bfs_matches_burnside_even_contents", bfs_stats["even_contents"] == b_even_cs)
    em.check("bfs_matches_burnside_even_pairs", bfs_stats["even_pairs"] == b_even_pairs)

    em.emit("bfs18_contents", bfs_stats["contents"])
    em.emit("bfs18_vertices", bfs_stats["vertices"])
    em.emit("bfs18_ordered_pairs", bfs_stats["ordered_pairs"])
    em.emit("bfs18_even_contents", bfs_stats["even_contents"])
    em.emit("bfs18_even_pairs", bfs_stats["even_pairs"])
    em.emit("bfs18_odd_contents", bfs_stats["odd_contents"])

    # Partner construction check up to 96 beads
    partner_max = em.emit("partner96_max_beads", PARTNER_MAX_BEADS, note="input_param: partner check bead limit")
    partner_cs = ordered_contents(partner_max)
    partner_ok = all(verify_partner(s, t) for s, t in partner_cs)
    em.check("partner_holds_all_96", partner_ok)
    em.emit("partner96_contents", len(partner_cs))

    # G(5,6) Concept-in-Action replay matching the Section 1 printed box
    box_s = em.emit("box_s", BOX_S, note="input_param: box black bead count")
    box_t = em.emit("box_t", BOX_T, note="input_param: box white bead count")
    box_verts, box_ecc = verify_concept_box()
    em.check("box_g56_vertices_burnside", box_verts == necklace_count(box_s, box_t))
    em.check("box_g56_ecc_equals_formula", box_ecc == diameter_formula(box_s, box_t))
    em.emit("box_vertices", box_verts)
    em.emit("box_diameter", box_ecc)

    # 8 x 8 diameter table for Table 1
    table_max = em.emit("table_max_st", TABLE_MAX_ST, note="input_param: table row and column size")
    rows: list[str] = []
    for s in range(1, table_max + 1):
        vals_str = " & ".join(str(diameter_formula(s, t)) for t in range(1, table_max + 1))
        rows.append(f"$s={s}$ & {vals_str} \\\\")
    em.emit_table("diameter_table", "\n".join(rows))

    # Burnside counts for archived discovery/falsification records
    rec28_max = em.emit("rec28_max_beads", REC28_MAX_BEADS, note="input_param: archived root-BFS bead limit")
    contents28, vertices28, _, _, _ = burnside_totals(rec28_max)
    em.emit("rec28_contents", contents28)
    em.emit("rec28_vertices", vertices28)

    rec400_max = em.emit("rec400_max_beads", REC400_MAX_BEADS, note="input_param: archived partner-cost bead limit")
    contents400 = len(ordered_contents(rec400_max))
    em.emit("rec400_contents", contents400)

    ex_s = em.emit("ex_rad_s", EX_RAD_S, note="input_param: radius counterexample black beads")
    ex_t = em.emit("ex_rad_t", EX_RAD_T, note="input_param: radius counterexample white beads")
    ex_d = diameter_formula(ex_s, ex_t)
    ex_v = necklace_count(ex_s, ex_t)
    em.emit("ex_rad_diam", ex_d)
    em.emit("ex_rad_half_ceil", (ex_d + 1) // 2)
    em.emit("ex_rad_vertices", ex_v)
    em.emit("ex_rad_total_beads", ex_s + ex_t)

    em.save()
    print(f"compute.py: {bfs_stats['contents']} BFS graphs ({bfs_stats['vertices']} verts, {bfs_stats['ordered_pairs']} pairs) + {len(partner_cs)} partner checks OK")


if __name__ == "__main__":
    main()
