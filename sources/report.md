# Diameter of the two-color necklace swap graph

Generated and checked by AI systems.

## Statements

Let $s,t$ be positive integers. A vertex of $G(s,t)$ is a clockwise binary word with $s$ black and $t$ white beads, up to cyclic rotation. Two distinct vertices are adjacent if exchanging neighboring unlike beads, including across the cut of a representative, takes one vertex to the other. This is the frozen `necklaceSwapGraph`. Indeed, one may cut just before the exchanged pair to place it first, and the undirected relation allows either orientation. Reflections enter the equivalence only when they agree with a rotation.

Write $R(s,t)$ for the class of $B^sW^t$, and $M(q)=\lfloor q^2/4\rfloor$. The following three statements have unconditional written proofs below. All four divisions in the diameter formula involve floors as displayed.

1. **Diameter** (`necklace_swap_diameter`). For every $s,t>0$, the extended diameter of $G(s,t)$ is the finite natural number
   $$
   D(s,t)=\min\left\{\left\lfloor\tfrac{tM(s)}s\right\rfloor,
                         \left\lfloor\tfrac{sM(t)}t\right\rfloor\right\}.
   $$
2. **Two-run endpoint** (`two_run_attains_diameter`). For every $s,t>0$ there are vertices $x,y$ with $x=R(s,t)$ and distance $D(s,t)$.
3. **All even-content diametral pairs** (`even_diametral_pairs`). For every positive even $s,t$ and every ordered pair of vertices $x,y$, their distance is the diameter if and only if one of the following holds. Either $x=R(s,t)$ and $y$ is represented by $ww$ for some binary word $w$, or $y=R(s,t)$ and $x$ is represented by such a word.

## Cyclic gaps and the distance formula

If $s=1$, cutting before the unique black bead gives the same word for every necklace. The graph has one vertex, its diameter is zero, and this vertex realizes the diameter against itself. The same argument holds for $t=1$. In either case $M(1)=0$, proving the first two statements for these parameters. Henceforth $s,t\ge2$.

Number the black beads in their clockwise order after choosing one of them as bead $0$. Let $g_i$ count the white beads between black bead $i$ and its successor, with subscripts in $C_s=\mathbb Z/s\mathbb Z$. Conversely a vector of nonnegative integers summing to $t$ reconstructs the indexed word by concatenating the blocks $BW^{g_i}$. Changing the first black bead cyclically shifts the vector. The two constructions therefore give mutually inverse maps between necklaces and orbits of such vectors under shifts. In particular $R(s,t)$ corresponds to a single pile of $t$ units.

An indexed transfer moves one unit from a nonempty gap to a neighboring gap. Swapping a white bead across a black bead makes just such a transfer, and the adjacent white bead on the donor side realizes each transfer. This includes $s=2$, where the two neighboring indices coincide. An indexed transfer path projects to a necklace walk of at most its length by suppressing repetitions. Conversely, to lift a necklace edge from any fixed indexing of its source, take representatives exhibiting the swap and choose their initial black bead so that the source has that indexing. The swap preserves the cyclic order of the black beads, so their labels give an indexing of the target. Repeating this for all edges lifts any necklace walk to a sequence of indexed transfers of the same length.

For sites $i,j$, let $d_s(i,j)$ be the fewest unit steps on $C_s$ from $i$ to $j$. Give the $t$ units of the source and the $t$ target slots distinct auxiliary labels. In an indexed transfer path, following each unit to its final slot gives a bijection of cost at most the path length, where cost is the sum of the $t$ site distances. Conversely any bijection can be realized by routing its units one at a time along shortest site paths. Each step is legal because the routed unit is present and there is no limit on the size of a gap. Thus for representatives $g,h$,
$$
 d_G([g],[h])=\min_{r\in C_s,\,\pi}\;\sum_{k=1}^t d_s(u_k,v_{\pi(k)}+r),
 \tag{1}
$$
where $u_k,v_k$ list occupied sites with multiplicity and $\pi$ runs over permutations. This proves connectedness. There are only finitely many words of length $s+t$, so the extended graph diameter is the finite maximum of the distances in (1). For the single pile, (1) specializes to
$$
 d_G(R,[g])=\min_{x\in C_s}P_g(x),\qquad
 P_g(x)=\sum_{j\in C_s}g_j d_s(x,j).
 \tag{2}
$$

## Rotation average and upper bound

On a cycle of length $2a$ the sum of distances from one site is $2(1+\cdots+(a-1))+a=a^2$. On a cycle of length $2a+1$ it is $2(1+\cdots+a)=a(a+1)$. Both values are $M(s)$. Fix a bijection in (1) and sum its cost over the $s$ rotations. Every target unit visits each site once, so the sum is $tM(s)$. The minimum of the integer costs is at most $\lfloor tM(s)/s\rfloor$. Complementing every bead color is a graph isomorphism $G(s,t)\to G(t,s)$ and sends the two-run class to the two-run class, since $W^sB^t$ rotates to $B^tW^s$. Applying the same bound after complementation gives the other floor and hence the stated upper bound.

## A partner for the two-run necklace

For even $s=2m$ and even $t$, put $t/2$ units at each of the sites $0,m$. Their distances from any site sum to $m$, as follows by measuring along either semicircle from $0$ to $m$. Thus $P_g(x)=tm/2=st/4$ for all $x$, which equals both upper bounds. Equation (2) proves attainment.

If at least one count is odd, use the color isomorphism to make $s$ odd, choosing $s\le t$ if both are odd. This puts the smaller unrounded bound on the $s$ side. In fact a cycle with $q$ sites and $r$ units gives the bound $st/4$ when $q$ is even and $st/4-r/(4q)$ when $q$ is odd. When both counts are odd and $s\le t$, we have $t/s\ge s/t$. Taking floors preserves the ordering. Write $s=2a+1$, with $a\ge1$.

For any even number $2h$ of units, use the pair of sites $ka,(k+1)a$ for each integer $0\le k<h$, counting multiplicities modulo $s$. Consider one pair with initial site $j=ka$. On the short arc $x=j+r$, $0\le r\le a$, the distances to its endpoints sum to $r+(a-r)=a$. At $x=j+a+u$, $1\le u\le a$, the distances are $a+1-u$ and $u$, with sum $a+1$. The sites giving the extra unit of cost therefore form the residues of the integer interval
$$
 [(k+1)a+1,(k+2)a].
$$
As $k$ runs from $0$ to $h-1$, these intervals concatenate and contain exactly $ha$ consecutive integers, or none when $h=0$. Each residue occurs at least $\lfloor ha/s\rfloor$ times, since each full block of $s$ consecutive integers contains all residues. Consequently every site $x$ has potential at least
$$
 ha+\lfloor ha/s\rfloor
 =\left\lfloor\frac{2ha(a+1)}{2a+1}\right\rfloor
 =\left\lfloor\frac{2hM(s)}s\right\rfloor .
$$
For even $t$ take $2h=t$. For odd $t$ the chosen orientation gives $t\ge s$. Put one unit at each site and use the construction for the remaining $2h=t-s$ units. This uniform layer contributes exactly $M(s)$ at every site, including when $t=s$ and $h=0$. The lower bound becomes $M(s)+\lfloor(t-s)M(s)/s\rfloor=\lfloor tM(s)/s\rfloor$. In each case (2) and the universal upper bound give equality. Undoing any color exchange brings the first endpoint back to $R(s,t)$. This proves statements 1 and 2.

## Characterization when both counts are even

Let $s=2m$, with $m\ge1$, and let $t>0$ be even. Write $f(z)=d_s(0,z)$. By statement 1 the diameter is $D=st/4$. If a pair is diametral, every rotation of every matching in (1) costs at least $D$. For each fixed matching its mean over rotations is exactly $D$, so it costs $D$ at every rotation.

Suppose each vector has two distinct occupied sites. Select source units at $u,u+a$ and target units at $v,v+b$, where $a,b\ne0$ in $C_s$. Compare the matching taking the two selected units in order with the matching interchanging the two target slots, keeping all other assignments fixed. Rotate $v$ to $u$. Equality of the costs, after cancelling the common assignments, gives $f(a-b)=f(a)+f(b)$. Rotate $v$ instead to $u+a$. The same comparison gives $f(a+b)=f(a)+f(b)$. Choose integer representatives $A,B$ of $a,b$ of least absolute value, so $f(a)=|A|>0$ and $f(b)=|B|>0$. One of $A+B,A-B$ has absolute value $||A|-|B||<|A|+|B|$. Its residue has cycle distance at most that absolute value. This contradicts the two equalities, including when either site difference is antipodal. Thus one vector has a single occupied site and its necklace is $R(s,t)$.

For a pile paired with $g$, the mean of $P_g$ is $D$. Its minimum is $D$ exactly when $P_g$ is constant. Define the cyclic second difference by
$$
 Lf(z)=f(z+1)-2f(z)+f(z-1).
$$
The values of $f$ increase by one from $0$ to $m$ and decrease by one back to $0$. Hence $Lf=2\mathbf 1_{\{0\}}-2\mathbf 1_{\{m\}}$, also for $m=1$, when both neighbors of a site coincide. By (2) and $d_s(x,j)=f(x-j)$ we obtain $LP_g(x)=2(g_x-g_{x-m})$. Constancy therefore forces $g_x=g_{x-m}$ for every $x$. Conversely, this periodicity gives $LP_g=0$. Then all first differences $P_g(x+1)-P_g(x)$ are equal and sum to zero around the cycle, so they vanish. Thus the pile and $g$ are diametral precisely when $g$ repeats after $m$ sites.

If the gaps repeat, the reconstructed word is $ww$ with $w$ the first $m$ blocks $BW^{g_i}$. Conversely, suppose the cycle has a representative $ww$. Each copy contains $m$ black beads and $t/2$ whites, by the prescribed total content. Cut the representative at one of the black beads in the first copy. Writing $w=pq$ with $q$ starting at that bead, we see that the word $pqpq$ rotates to $qpqp$. The indexed gaps read from this first black bead repeat after $m$ black beads, whether or not a smaller period also occurs. This is exactly the frozen predicate `hasRepeatedHalf`. Applying the argument in both endpoint orders proves statement 3.

## Lean verification

Lean 4.35.0 proves all three frozen statements unconditionally. The solution builds the graph from the same four definitions in a separate module environment. The first reduction checked how the upper bound, block witness, and equality cases imply the three statements. Its four auxiliary proof obligations are now discharged. The final proofs use no placeholders, additional axioms, or native evaluation. Each theorem's printed axiom set is exactly `propext`, `Classical.choice`, and `Quot.sound`. [Main proofs](../lean/DiameterOfTheTwoColorNecklaceSwapGraph/Basic.lean) · [Concrete matching-distance formula](../lean/DiameterOfTheTwoColorNecklaceSwapGraph/ConcreteTransport.lean) · [Verification entry point](../lean/DiameterOfTheTwoColorNecklaceSwapGraph/Verify.lean) · [Axiom output](../.runs/theoretician/axioms.log)

The S1 pod gate and the full kernel build both passed. The kernel comparator matched all three theorem types and their four defining constants against the frozen specification. The reflection sanity check uses actual `FixedContentNecklace 3 3` vertices. [S1 receipt](../.runs/theoretician/pod-gate.json) · [Lean receipt](../.runs/theoretician/lean-gate.json)

## Search clearance and computational evidence

The promoted search log records a passing `litsearch.py check`. Its search channels include OEIS, arXiv, zbMATH, Google Scholar, CORE, and GitHub. The log records rate limits for OpenAlex and Semantic Scholar. Full-text coverage of the nearest sources is incomplete, including Toussaint [to check], Pinzón Ardila et al. [to check], and Bremner et al. [to check]. The discovery proof supplies the gap and matching constructions. The arguments above give their full derivation. [Prior-work log](../prior-work/searchlog.md) · [Discovery proof](../../../discover/round-20261126-1709/build-ZT/necklace_diameter_proof.md)

The discovery run records zero failures for the diameter, the two-run endpoint, and the even-content classification over 81 unordered positive contents with $s+t\le18$, comprising 17,542 vertices and 11,888,090 tested pairs. Its separate witness check records 10,000 unordered positive contents with $s+t\le200$ and zero failures. These are finite computations from the discovery run. The universal results follow from (1), (2), and the arguments above. [Pair-check receipt](../../../discover/round-20261126-1709/falsify-ZT/indep_zt01_zt03.log) · [Witness receipt](../../../discover/round-20261126-1709/falsify-ZT/verify_zt03_cex_and_hunt.log)

The pod builder exhaustively tested all 120 ordered positive contents through 16 beads, covering 8,891 vertices and 3,354,697 ordered vertex pairs including diagonals. The even-content equivalence accounted for 1,307,448 of those pairs. It checked both ways of choosing the block partner: the arithmetic progression used in this proof, and the floor-difference construction from discovery. For each construction it tested the actual block-to-partner distance in all 120 graphs, then evaluated every center for all 4,560 ordered positive contents through 96 beads (127,312 center costs per construction). Each constructed partner attained the formula throughout that range. All ten planted variants produced a counterexample with exit code 1. For example, replacing stride $a$ by stride one in the progression gives distance six instead of seven at $(s,t)=(5,6)$. [Finite check specifications](../builder/handoff.md) · [Builder receipt](../builder/receipt.json)
