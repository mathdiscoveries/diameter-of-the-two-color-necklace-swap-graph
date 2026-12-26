#!/usr/bin/env python3
"""Section 1 Discovery & Proof Architecture: (i) what was found, (ii) how
it was found, (iii) how each part was proved, with the unsettled
odd-content question in its own row and a flat 'Unsettled' tag.

Run: python3 figures/make_discovery_architecture.py
"""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = Path(__file__).resolve().parent
NAVY = '#1B4F72'
DARK = '#163A54'
GOLD = '#D49B1A'
INK = '#1A1A1A'
MUTED = '#4A5568'
TINT = '#EDF3F7'
PANEL = '#F2F4F6'
RULE = '#A6BCCB'
FS = 8.0

ROWS = [
    ('Theorem 1. Diameter',
     'G(s,t) is connected, and for all\n'
     'positive s, t its diameter is\n'
     r'$D(s,t)=\min(\lfloor tM(s)/s\rfloor,\lfloor sM(t)/t\rfloor)$'
     '\n' r'with $M(q)=\lfloor q^2/4\rfloor$.',
     'Breadth-first search on small\n'
     'contents suggested the formula.\n'
     'Gap vectors turn swap distance into\n'
     'a cyclic transport cost; averaging\n'
     'over rotations gives the upper bound.',
     'lean', 'exact statement\nnecklace_swap_diameter'),
    ('Theorem 2. Two-run endpoint',
     r'The two-run necklace $R=B^sW^t$' '\n'
     'is an endpoint of a pair at\n'
     'distance D(s,t).',
     'Explicit partners: two antipodal\n'
     'piles when s and t are even;\n'
     'stride-a pairs on an odd cycle of\n'
     'length 2a+1, plus a uniform layer.',
     'lean', 'exact statement\ntwo_run_attains_diameter'),
    ('Theorem 3. Even contents',
     'For even s and t, d(x,y) = D(s,t)\n'
     'exactly when one endpoint is R and\n'
     'the other has a representative ww.',
     'Equality forces equal cost at every\n'
     'rotation; an exchange argument makes\n'
     'one endpoint a pile; the cyclic second\n'
     'difference of the pile cost.',
     'lean', 'exact statement\neven_diametral_pairs'),
    ('Conjecture 9. Odd contents',
     'If s or t is odd, every pair at\n'
     'distance D(s,t) has R as an endpoint.',
     'All-pairs breadth-first search\n'
     'through 18 beads found no exception.',
     'open', 'not proved; not counted\nin the Lean claim totals'),
]


def box(ax, x, y, w, h, face, edge, lw=0.8):
    ax.add_patch(FancyBboxPatch((x, y), w, h,
                                boxstyle='round,pad=0,rounding_size=0.012',
                                facecolor=face, edgecolor=edge, lw=lw))


def tag(ax, x, y, kind):
    if kind == 'lean':
        ax.text(x, y, ' Lean Kernel ', fontsize=FS, color='white',
                fontweight='bold', va='center', ha='left',
                bbox=dict(boxstyle='round,pad=0.25', facecolor=NAVY,
                          edgecolor=NAVY))
    else:
        ax.text(x, y, 'Unsettled', fontsize=FS, color=MUTED,
                fontweight='bold', va='center', ha='left',
                bbox=dict(boxstyle='square,pad=0.25', facecolor=PANEL,
                          edgecolor='none'))


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    fig = plt.figure(figsize=(7.0, 3.95), dpi=300)
    ax = fig.add_axes((0, 0, 1, 1))
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.axis('off')
    cols = [(0.008, 0.36), (0.378, 0.35), (0.738, 0.254)]
    heads = ['(i) What was found', '(ii) How it was found',
             '(iii) How it was proved']
    top = 0.985
    for (x, w), head in zip(cols, heads):
        box(ax, x, top - 0.062, w, 0.062, NAVY, NAVY)
        ax.text(x + 0.01, top - 0.031, head, color='white', fontsize=FS + 1,
                fontweight='bold', va='center')
    heights = [0.205, 0.165, 0.165, 0.15]
    gap = 0.012
    y = top - 0.062 - gap
    for (title, found, how, kind, proof), row_h in zip(ROWS, heights):
        y0 = y - row_h
        lean = kind == 'lean'
        for i, (x, w) in enumerate(cols):
            face = TINT if lean or i < 2 else PANEL
            box(ax, x, y0, w, row_h, face, RULE if lean else '#C7CED6')
        x, w = cols[0]
        ax.text(x + 0.01, y - 0.022, title, fontsize=FS, color=DARK,
                fontweight='bold', va='top')
        ax.text(x + 0.01, y - 0.052, found, fontsize=FS, color=INK,
                va='top', linespacing=1.25)
        x, w = cols[1]
        ax.text(x + 0.01, y - 0.022, how, fontsize=FS, color=INK, va='top',
                linespacing=1.25)
        x, w = cols[2]
        tag(ax, x + 0.014, y - 0.036, kind)
        ax.text(x + 0.012, y - 0.080, proof, fontsize=FS,
                color=INK if lean else MUTED, va='top', linespacing=1.25,
                family='DejaVu Sans Mono' if lean and False else None)
        y = y0 - gap
    ax.text(0.008, 0.012,
            'Pipeline: exhaustive small-case search; two independent '
            'falsification passes with separate code;\nLean 4 and Mathlib '
            'formalization with a cross-family statement audit; deterministic '
            'replay via compute.py.',
            fontsize=FS, color=MUTED, va='bottom', linespacing=1.25)
    out = HERE / 'discovery_architecture.png'
    fig.savefig(out, dpi=300, facecolor='white')
    print(f'wrote {out.name}')


if __name__ == '__main__':
    main()
