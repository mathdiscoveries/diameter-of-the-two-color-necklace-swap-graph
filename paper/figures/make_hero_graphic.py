#!/usr/bin/env python3
"""Page-1 hero banner: the necklace graph, a farthest pair, its potential,
the diameter formula and the even-content diametral pairs.

Drawn at print size (6.60 in x 1.65 in, 300 DPI) so every label stays at
8 pt or more when placed at 0.96 of the line width.
Run: python3 figures/make_hero_graphic.py
"""

# Standard Library
import math
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

# First Party
from necklace_common import diameter, odd_partner, potential, word  # noqa

HERE = Path(__file__).resolve().parent
NAVY = '#1B4F72'
GOLD = '#D49B1A'
INK = '#1A1A1A'
TINT = '#EDF3F7'
FS = 8.5


def beads(ax, cx, cy, r, w, size=34):
    """Draw the cyclic word w clockwise from the top."""
    n = len(w)
    pts = []
    for i, c in enumerate(w):
        ang = math.pi / 2 - 2 * math.pi * i / n
        pts.append((cx + r * math.cos(ang), cy + r * math.sin(ang)))
    xs = [p[0] for p in pts] + [pts[0][0]]
    ys = [p[1] for p in pts] + [pts[0][1]]
    ax.plot(xs, ys, color='#A6BCCB', lw=0.8, zorder=1)
    for (x, y), c in zip(pts, w):
        ax.scatter([x], [y], s=size, zorder=2, edgecolors=INK,
                   linewidths=0.7, c=INK if c == 'B' else 'white')


def title(fig, x, text):
    fig.text(x, 0.955, text, fontsize=FS + 0.5, color=NAVY,
             fontweight='bold', ha='left', va='top')


def panel_pair(ax):
    s, t = 5, 6
    y = word(odd_partner(s, t))
    d = diameter(s, t)
    ax.set_xlim(0, 3.2)
    ax.set_ylim(0, 1.45)
    beads(ax, 0.55, 0.85, 0.40, 'B' * s + 'W' * t)
    beads(ax, 2.65, 0.85, 0.40, y)
    ax.annotate('', xy=(2.15, 0.85), xytext=(1.05, 0.85),
                arrowprops=dict(arrowstyle='<->', color=NAVY, lw=1.1))
    ax.text(1.60, 0.97, f'{d} swaps', ha='center', va='bottom',
            fontsize=FS, color=NAVY, fontweight='bold')
    ax.text(1.60, 0.62, f'in G({s},{t})', ha='center', va='top',
            fontsize=FS, color=INK)
    ax.text(0.55, 0.18, 'two-run R', ha='center', fontsize=FS, color=INK)
    ax.text(2.65, 0.18, 'farthest y', ha='center', fontsize=FS, color=INK)


def panel_potential(ax):
    s, t = 5, 6
    g = odd_partner(s, t)
    p = potential(g)
    d = diameter(s, t)
    ax.bar(range(s), p, color=TINT, edgecolor=NAVY, lw=0.8, width=0.7)
    ax.axhline(d, color=GOLD, lw=1.3)
    ax.text((s - 1) / 2, max(p) + 0.6, f'min = D = {d}', ha='center',
            va='bottom', fontsize=FS, color='#8a6110', fontweight='bold')
    ax.set_ylim(0, max(p) + 2.6)
    ax.set_xticks(range(s))
    ax.tick_params(labelsize=FS, length=2, pad=1)
    ax.set_xlabel('pile site x', fontsize=FS, labelpad=1)
    ax.set_yticks([0, d])
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)


def panel_formula(ax):
    k = 6
    ax.set_xlim(0, k)
    ax.set_ylim(k, 0)
    for s in range(1, k + 1):
        for t in range(1, k + 1):
            d = diameter(s, t)
            ax.add_patch(plt.Rectangle((t - 1, s - 1), 1, 1,
                                       facecolor=TINT if s == t else 'white',
                                       edgecolor='#A6BCCB', lw=0.5))
            ax.text(t - 0.5, s - 0.5, str(d), ha='center', va='center',
                    fontsize=FS, color=INK)
    ticks = [i - 0.5 for i in range(1, k + 1)]
    labels = [str(i) for i in range(1, k + 1)]
    ax.set_xticks(ticks, labels)
    ax.set_yticks(ticks, labels)
    ax.tick_params(labelsize=FS, length=0, pad=1)
    ax.xaxis.tick_top()
    ax.set_xlabel('t', fontsize=FS, labelpad=1)
    ax.xaxis.set_label_position('top')
    ax.set_ylabel('s', fontsize=FS, labelpad=7, rotation=0, va='center')
    for sp in ax.spines.values():
        sp.set_visible(False)


def panel_even(ax):
    s = t = 4
    d = diameter(s, t)
    ax.set_xlim(0, 2.75)
    ax.set_ylim(0, 1.45)
    beads(ax, 0.40, 0.68, 0.30, 'B' * s + 'W' * t, size=24)
    beads(ax, 1.30, 1.10, 0.20, 'BBWW' * 2, size=15)
    beads(ax, 1.30, 0.30, 0.20, 'BWBW' * 2, size=15)
    ax.text(1.60, 1.10, 'w = BBWW', va='center', fontsize=FS, color=INK)
    ax.text(1.60, 0.30, 'w = BWBW', va='center', fontsize=FS, color=INK)
    for yy in (1.10, 0.30):
        ax.annotate('', xy=(1.06, yy), xytext=(0.74, 0.68),
                    arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.9))
    ax.text(0.40, 0.18, 'R', ha='center', va='center', fontsize=FS,
            color=INK)
    ax.text(0.45, 1.24, f'd = {d}', ha='center', va='center',
            fontsize=FS, color=NAVY, fontweight='bold')


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    fig = plt.figure(figsize=(6.60, 1.65), dpi=300)
    title(fig, 0.005, '(a) A farthest pair')
    title(fig, 0.272, '(b) Pile cost P(x)')
    title(fig, 0.515, '(c) Diameter D(s,t)')
    title(fig, 0.745, '(d) Even s and t')
    a = fig.add_axes((0.005, 0.02, 0.255, 0.80))
    b = fig.add_axes((0.315, 0.20, 0.17, 0.56))
    c = fig.add_axes((0.575, 0.03, 0.15, 0.64))
    d = fig.add_axes((0.738, 0.02, 0.25, 0.80))
    for ax in (a, d):
        ax.set_aspect('equal')
        ax.axis('off')
    panel_pair(a)
    panel_potential(b)
    panel_formula(c)
    panel_even(d)
    out = HERE / 'hero_graphic.png'
    fig.savefig(out, dpi=300, facecolor='white')
    print(f'wrote {out.name}')


if __name__ == '__main__':
    main()
