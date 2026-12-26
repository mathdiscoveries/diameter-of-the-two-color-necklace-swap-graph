"""Exact helpers shared by the figure scripts (integers only)."""


def lam(q):
    """M(q) = floor(q^2 / 4), the total distance from one site of C_q."""
    assert q >= 1
    return q * q // 4


def diameter(s, t):
    """D(s, t) = min(floor(t M(s) / s), floor(s M(t) / t))."""
    assert s >= 1 and t >= 1
    return min(t * lam(s) // s, s * lam(t) // t)


def cyc(q, x, y):
    """Fewest unit steps between sites x and y of the cycle C_q."""
    d = (x - y) % q
    return min(d, q - d)


def potential(g):
    """P_g(x) for every site x: the cost of moving the pile to g."""
    q = len(g)
    return [sum(g[j] * cyc(q, x, j) for j in range(q)) for x in range(q)]


def odd_partner(s, t):
    """Gap vector of the Lemma 3 partner for odd s >= 3 (t >= s if t odd)."""
    assert s % 2 == 1 and s >= 3
    a = (s - 1) // 2
    g = [0] * s
    rest = t
    if t % 2 == 1:
        assert t >= s
        g = [1] * s
        rest = t - s
    for k in range(rest // 2):
        g[(k * a) % s] += 1
        g[((k + 1) * a) % s] += 1
    return g


def word(g):
    """The binary word B W^{g_0} B W^{g_1} ... as a string."""
    return ''.join('B' + 'W' * x for x in g)
