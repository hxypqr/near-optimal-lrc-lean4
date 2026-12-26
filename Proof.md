# Proof guide

The [paper](https://arxiv.org/abs/2610.23790v1) separates the problem into sets with many and few pairs of bounded reduced height. The formal proof keeps that split. For a set $W$ of $n$ speeds it counts **increasing pairs** $u<v$, with height $v/\gcd(u,v)$. The split occurs at $n^2/32$ pairs of height at most $64n$. Changing the density threshold slightly is harmless because the arithmetic estimate is uniform for any fixed positive density.

## Why the geometry works

Let $B_v(\delta)$ be the event that $vt$ is within $\delta$ of an integer. Charge a hit to $v$ if a smaller speed is already active. At multiplicity $N$ the total charge is exactly $(N-1)_+$. Write $L(\delta)$ for the integral of this charge divided by $\delta$. Thus

$$
\delta L(\delta)=2n\delta-\left|\bigcup_v B_v(\delta)\right|.
$$

[`fiber`](LRC/Fiber.lean) expresses integration on $B_v$ as a sum over $a=0,\ldots,v-1$, with $t=(a+\delta x)/v$ and $|x|\le 1$. The factor $\delta$ in the Jacobian cancels in $L$. When the radius increases to $\varepsilon$, the displacement of $ut$ for $u<v$ is at most $(u/v)(\varepsilon-\delta)$. Every earlier hit survives. The increase of the indicator of their union is bounded by the sum of the individual increases. Summing and integrating gives [`spill`](LRC/Spill.lean). [`spillover`](LRC/TypeII.lean) gives the same result in the notation of Proposition 4.4.

The argument also works for arbitrary finite families of intervals. Order them by decreasing radius. The interval of rank $i$ contributes to the excess above layer $k$ precisely where at least $k$ earlier intervals are active. Moving a point at fixed relative position in interval $i$ preserves all those earlier hits. [The general proof](LRC/Dilation.lean) treats both the line and the circle. [The coloring lemma](LRC/Coloring.lean) is checked separately.

## Few moderate ratios

For $u<v$, let $P_{u,v}(\delta)=|B_u(\delta)\cap B_v(\delta)|/\delta$ and $G=2\gcd(u,v)/v$. Counting residues at fixed $x$ gives

$$
\max(G,4\delta-G)\le P_{u,v}(\delta)\le 4\delta+G.
$$

The exact finite count is in [Pair.lean](LRC/Pair.lean). The passage to the integral is [`pair_mass`](LRC/Measure.lean).

Take $1/(2n)\le\delta\le\varepsilon=3/(4n)$. Every pair increases $P$ by at most $3/n$. If its height exceeds $64n$, the increase is at most $17/(16n)$. When fewer than $n^2/32$ pairs are exceptional, [`sparse_loss`](LRC/Sparse.lean) uses

$$
L(\varepsilon)-L(\delta)
\le \frac{n^2}{2}\frac{17}{16n}+\frac{n^2}{32}\frac3n
=\frac{5n}{8}.
$$

Since the union has measure at most one, $L(\varepsilon)\ge 2n/3$ and $L(\delta)\ge n/24$.

## Many moderate ratios

The key arithmetic assertion [`dense_real`](LRC/Dense.lean) is that a positive proportion of the speeds have a smaller partner of **constant** reduced height. This is stronger than just having many incident edges of height $O(n)$. Its proof proceeds as follows.

1. **Descend in prime coordinates.** Keep the original vertex labels. A restriction to fixed valuations at a prime removes that prime from the active set. Keep separate bounds $U,V$ on the two oriented factors in the reduced ratios. With $e$ edges and $s=|X||Y|$, the quantity preserved up to the finite exceptional-prime factor is $e^{50}/(s^{29}(UV)^{20})$. Its twentieth root is $\rho^{5/2}s^{21/20}/(UV)$, where $\rho=e/s$. [Graph.lean](LRC/Graph.lean) uses induction on the remaining primes.
2. **Control the terminal graph.** The lack of an improving cell bounds every valuation slice. [ConcentrationBounds.lean](LRC/ConcentrationBounds.lean) proves the finite concentration estimate around the most heavily weighted level. [Concentration.lean](LRC/Concentration.lean) takes $t=p^{-2/5}$, giving $t^{58/21}=p^{-116/105}$. Summability lets [GraphConcentrate.lean](LRC/GraphConcentrate.lean) retain at least half the edges simultaneously. Each vertex now has a pair of positive coordinates relative to a fixed multiplier, and every retained edge satisfies $ad\le U$ and $bc\le V$.
3. **Count the surviving edges.** For fixed $(a,b)$ the sum of $1/\sqrt{cd}$ over neighbors is at most $4\sqrt{UV}/\sqrt{ab}$. The symmetric estimate holds on the other side. [Schur.lean](LRC/Schur.lean) combines them by Cauchy–Schwarz to obtain $e^2\le 16sUV$. Together with the preserved quantity this gives $e\gg n^2$ and $UV\ll n^2$. This is the step that avoids the general large-GCD estimate and dyadic convolution in the main proof.
4. **Extract a box.** [Extract.lean](LRC/Extract.lean) applies the same edge bound to the two subgraphs with $ad\le U/H$ or $bc\le V/H$ for a large fixed $H$. Many edges remain. One endpoint on each such edge has coordinate product at least $\sqrt{UV}/H$. A large family of neighbors of a single such endpoint fits in a rational box of area $O(n)$. For the separate one-sided statement, [Proposition.lean](LRC/Proposition.lean) uses the dyadic hypothesis and retains the specified side of the graph.
5. **Find close partners.** [BoxSieve.lean](LRC/BoxSieve.lean) chooses a fixed modulus with small totient ratio by a harmonic-sum argument. Dividing both coordinates by bounded factors compresses the possible representations. Two speeds with the same compressed pair have bounded reduced height. By [Box.lean](LRC/Box.lean), at most half the extracted box can lack a smaller partner, unless the box is a singleton. In that case $n$ is bounded and a single edge suffices.

A speed with a smaller partner of height at most $S$ contributes at least $2/S$ to the normalized loss. Charging the larger speed once prevents overcounting. This gives [`many_loss`](LRC/Many.lean) for every admissible radius. [TypeI.lean](LRC/TypeI.lean) counts discarded common centers explicitly, and [Transfer.lean](LRC/Transfer.lean) gives the corresponding lower bound in Theorem 7.2.

## The final radius

[Main.lean](LRC/Main.lean) takes a common lower bound $L(\delta)\ge bn$ with $0<b\le1/24$. Put $c=b/4$ and $\delta=(1+c)/(2n)$. This lies in the comparison window, and the good times have measure at least

$$
1-2n\delta+\delta bn=-c+2c(1+c)\ge c.
$$

The forbidden sets are closed. A good time therefore satisfies the strict inequality simultaneously for every speed. [Circle.lean](LRC/Circle.lean) takes the maximum on the compact unit circle.
