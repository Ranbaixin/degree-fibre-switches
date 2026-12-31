# Switch distances and the first disconnected layer in integer boxes

## Abstract

Consider loopless multigraphs with labelled degrees and an integer interval of allowed multiplicities on each pair of vertices. A move adds and removes alternating units around a simple four-cycle. We characterize the boxes in which every pair of equal-degree states can be joined as quickly as in the unrestricted complete graph. Two obstructions suffice, an even cycle without an odd-distance chord and a separated pair of odd closed trails. The criterion uses widths only up to two, even when some upper bounds are infinite. If all upper bounds are finite, connectivity of every degree fibre already implies preservation of all distances. Moreover, over all fibres the least full discrepancy of a disconnected pair equals the shortest obstruction length. The proof counts cancellations in arbitrary switch sequences and constructs short legal paths directly. We also exhibit three legal moves between the binary states printed in Figure 1 of Ogawa, Hara and Takemura and give a disconnected replacement on the same support.

## 1. Statements

### Boxes and switches

Let $V$ be a finite labelled set and $P=\binom V2$. A state is a vector of nonnegative integer multiplicities on $P$. A box $B$ prescribes $L_e\le x_e\le U_e$ for each $e\in P$, with $L_e$ a nonnegative integer and $U_e$ an integer at least $L_e$ or $+\infty$. A finite box has all its upper bounds finite. Put $c_e=U_e-L_e$. The support graph $G$ on $V$ consists of the pairs with $c_e>0$. In particular, a fixed positive entry supplies no support edge.

The degree of $i$ is $\sum_{e\ni i}x_e$. A **fibre** consists of all states in the box with a prescribed vector of labelled degrees. A **switch** on four distinct labels $a,b,d,e$ removes one copy each of $ab,de$ and adds one each of $bd,ea$. The resulting state must be in the box. The four-cycle may have chords. We impose no connectivity condition on the graph represented by a state.

Write $d_B(x,y)$ for the fewest switches joining two states, with distance $+\infty$ if they are disconnected. Write $d_*(x,y)$ for the distance in the complete box with all lower bounds zero and all upper bounds infinite. A path in either space has only finitely many switches. Subtracting $L$ translates the constrained problem to the residual box $0\le x_e\le c_e$ without changing legal switches or differences.

### The two tests

Give each edge of $G$ a set of $c_e$ available copies, allowing arbitrarily many at an infinite width. A trail has finite length and uses each copy at most once. Vertices may be revisited. Positions of a closed walk are counted cyclically, omitting the repeated final position.

* **(E)** Every simple even cycle of length at least six has a chord in $G$ joining positions of opposite parity. A chord joins nonconsecutive vertices.
* **(O)** For any two odd closed trails whose vertex sets meet only at a common root, some edge of $G$ joins their nonroot vertex sets. This test includes edges used by neither trail.

A cycle violating (E) or a pair violating (O) is an obstruction. We call a pair of the latter kind *separated*. Put $\widehat c_e=\min(c_e,2)$. Let $h$ be the minimum length of an obstructing cycle, and $o$ the minimum total length of a separated pair with the widths **truncated** to $\widehat c$. Empty minima are infinite.

### Distances and discrepancies

For equal-degree states $x,y$, cancel all common copies. Colour each remaining copy from $x$ red and each from $y$ blue. No unordered pair then occurs in both colours. The two colours have the same degrees and the same number of copies,
$$
 r(x,y)=\tfrac12\|x-y\|_1,\qquad
 \|x-y\|_1=\sum_{e\in P}|x_e-y_e|.
$$
Let $p(x,y)$ be the largest number of nonempty cyclically alternating closed trails in a partition of these copies. The empty partition gives $p(x,x)=0$. Existence is proved in Section 2.

**Theorem 1 (Universal isometry).** The following properties are equivalent, including for mixtures of finite and infinite upper bounds.

1. For every degree vector and every pair $x,y$ in its fibre, $d_B(x,y)=d_*(x,y)=r(x,y)-p(x,y)$.
2. Both (E) and (O) hold at the original widths.
3. Both tests hold after truncation at two.

In a finite box these are also equivalent to connectivity of every nonempty fibre. For general upper bounds this last implication from connectivity is not asserted.

**Theorem 2 (First disconnection).** In a finite box write $\delta(B)$ for the minimum of $\|x-y\|_1$ over all pairs in different components of a common fibre, ranging over all degree vectors. Set $\delta(B)=+\infty$ if there is no such pair. Then
$$
 \boxed{\delta(B)=\min\{h,o\}.} \tag{1}
$$
A finite first discrepancy is even and at least six. Truncating the widths at two preserves $\delta$. At fixed support, increasing finite widths can only decrease $\delta$ or leave it unchanged.

The layer indexed by $k$ consists of equal-degree pairs with $r=k$. Its index counts copies of either colour after cancellation. Thus the first disconnected layer has index $\delta/2$ when it exists. A single switch changes four entries and gives layer index two. The index does not measure path length.

## 2. A lower bound that allows cancellation

A group of red and blue copies is **balanced** if the two colours have equal incident counts at each label. Pair red incidences with blue incidences at each label. In the auxiliary multigraph on edge copies these pairings give degree two at every copy, one pairing at each end. Traversing a component therefore gives a cyclically alternating closed trail. This constructs the required partition of any balanced group. In particular $p$ is attained, since there are finitely many copies. For a fully cancelled difference, every nonempty trail has length at least four. Two copies forming a closed trail of length two would have opposite colours at one pair.

**Lemma 3.** Any path of $m$ switches from $x$ to $y$, even with unrestricted intermediate states, satisfies $r(x,y)\le m+p(x,y)$.

**Proof.** For each switch form a group with its two deleted copies red and its two inserted copies blue. Each of the $m$ groups is balanced. Let $R$ be the current total number of red copies and $b$ the number of nonempty groups. Initially $R-b=m$.

Cancel one red and one blue copy of the same pair whenever possible. If they belong to the same group, erase them and discard the group if it becomes empty. If they belong to different groups, merge the two groups and erase the copies. The merged group still has at least one copy of each colour. Every group remains balanced. Each cancellation reduces $R$ by one and reduces $b$ by at most one. Thus $R-b\le m$ throughout.

On termination only the net discrepancy remains at each coordinate, since the switch changes telescope. Hence $R=r(x,y)$. Decomposing the surviving groups separately gives at least $b$ alternating trails. Therefore $b\le p(x,y)$, proving the claim. $\square$

## 3. Resolving a single alternating trail

Work in residual coordinates. In this section a red or blue multiset is also its vector of copy counts. We can add a common background $u$ to the two colour classes $R,B'$ of a nonempty cyclically alternating closed trail, provided both resulting states remain feasible. We require that no pair carry both colours on the trail. The background may contain further copies at any of its pairs.

**Lemma 4.** Suppose that for a nonempty cyclically alternating closed trail of length $2s$ some such endpoints $u+R,u+B'$ cannot be joined within $s-1$ switches. There is then an obstruction of length at most $2s$ in the widths truncated to two.

**Proof.** Among the failures of this bound choose a shortest nonempty trail $W$ in the fixed box, allowing every feasible background. Write $2s$ for this minimum failing length. Length two is excluded because it would use the same pair in both colours. A trail of length four is a simple cycle, since a repetition two steps apart would place opposite colours at the same pair. Its endpoints differ by one legal switch. Thus $2s\ge6$.

### 3.1. Two possible splittings

If a vertex occurs twice at positions of the same parity, split $W$ between these positions. Each piece alternates cyclically and both are shorter. Replacing the red copies of the first piece by its blue copies gives a state between the original two endpoints coordinate by coordinate. It has the right degrees. This is true even for a pair used in both pieces, because its copies all have the same colour. If the half-lengths are $a,b$, minimality supplies paths to and from this state of total length at most $(a-1)+(b-1)=s-2$, a contradiction.

Consequently each vertex occurs at most twice. Each visit contributes one incidence of each colour. Since all copies of a given pair on $W$ have the same colour, each pair occurs at most twice. Feasibility of the two states also bounds its occurrences by its width. Thus $W$ uses only the copies available after truncation.

Now suppose that two nonconsecutive positions of opposite parity are joined by a support edge $e$ unused throughout $W$. The two arcs have odd lengths at least three. Close each with $e$ so that its colours alternate cyclically. The two new copies of $e$ have opposite colours, and there is no other copy of this pair on either arc.

One closed arc would increase $e$ by one and the other would decrease it by one. Make the increase first if $u_e<c_e$. Otherwise $u_e=c_e>0$ and the decrease can be made first. Here making a change means specifying the intermediate target. The path to that target will come from minimality. The other change restores $e$. Every old coordinate moves monotonically between the two endpoints at these targets. Both shorter problems are feasible, each with a common background obtained by cancelling its two endpoints against one another. Their half-lengths satisfy $a+b=s+1$, so the two paths cost at most $s-1$ in total, again a contradiction.

### 3.2. The two obstruction types

If $W$ has no repeated vertex, an odd-distance chord would be unused. Its absence gives the first obstruction.

Otherwise split at a repeated vertex $v$. Both pieces are odd closed trails. Reversing one piece, with colours attached to its copies, preserves alternation since the first and last colours of the piece agree. Each interior position $j$ of the reversed piece moves to $a-j$ for an odd length $a$, and hence changes parity. The other piece retains its positions. The reordered trail is still a failure with the same endpoints and length, so both conclusions of Section 3.1 apply to it as well.

A second common vertex would have one occurrence in each interior. In one of the two orderings they would have equal parity. Hence the interiors are disjoint. If a support edge joined them it would be unused, since every traversed edge lies on one side. Choose occurrences of its endpoints and reverse the first piece if necessary to make them opposite in parity. Both routes between them pass through $v$, so the positions are nonconsecutive. This contradicts the second splitting argument. The pieces thus give a separated pair in the truncated widths. $\square$

### 3.3. Consequences for equal-degree endpoints

Choose an optimal partition into $p=p(x,y)$ trails. Change the colour classes of these trails in succession. At the joins every coordinate is between its two endpoint values, because every residual copy of a pair has the same colour. Each partial change has a feasible common background. If neither obstruction exists in the truncated widths, Lemma 4 gives a legal path for every trail. The total cost is at most
$$
 \sum_{i=1}^p(s_i-1)=r(x,y)-p(x,y),
$$
where $2s_i$ are the trail lengths. The empty partition requires no move. Lemma 3 shows that this length is optimal even without bounds. This proves the sufficiency of the truncated tests. On the unrestricted complete graph the tests hold since every long even cycle has an odd-distance chord and every pair of disjoint nonempty interiors has a crossing edge. This also recovers the unrestricted formula directly.

If two endpoints in a finite box are disconnected, some trail in the same construction must fail the indicated cost bound. Its length is at most $\|x-y\|_1$. Lemma 4 yields $\min\{h,o\}\le\|x-y\|_1$.

## 4. Necessity and sharpness

We work with zero lower bounds. Restoring $L$ preserves all feasible switches. It also preserves the two colour classes after cancellation, so Lemma 3 and the unrestricted formula apply to the translated endpoints. All constructions below use residual degrees zero outside their displayed vertices. Such vertices cannot participate in a legal switch, since every switching vertex is incident with a deleted copy.

### 4.1. Separated odd trails

Let the two trails violate (O) at the **original** widths. Colour their concatenation alternately red and blue, starting with red at the common root $v$. The two resulting states $x,y$ are feasible and have the same degrees. Let $S,T$ be their two nonroot vertex sets. Define
$$
 I(z)=\sum_{s\in S}z_{vs}.
$$
At the first and last steps of the first trail the edges are red. Every internal visit to $v$ on that trail contributes one incident edge of each colour. No edge of the other trail contributes. Hence $I(x)-I(y)=2$ even with repeated visits.

A switch avoiding $v$ preserves $I$. Removing $v$ from the switching cycle of a switch through it leaves a connected three-vertex path. All three vertices lie on the same side, so the two changes at $v$ cancel in $I$ or both lie outside the sum. Thus $x,y$ are disconnected even when some widths are infinite. The full discrepancy is bounded by the total length of the trails, since opposite colours may cancel at a pair. Applied in a finite box to a shortest separated pair from the truncated graph, this gives $\delta(B)\le o$ whenever $o$ is finite.

### 4.2. A long even cycle in a finite box

Let $C$ be a cycle counted by $h$ and let $S,T$ be its two parity classes. Set a common vector equal to $c_e$ for every available pair inside $S$ and zero elsewhere. Add one of the two alternating perfect matchings of $C$ to obtain $x$, and add the other to the same vector to obtain $y$. These are feasible and have the same residual degree vector $b'$.

Every realization $z$ of this vector in the residual box satisfies
$$
 \sum_{i\in S}b'_i-\sum_{i\in T}b'_i
 =2\sum_{e\in E(G[S])}z_e-2\sum_{e\in E(G[T])}z_e
 =2\sum_{e\in E(G[S])}c_e.
$$
The last expression is the largest possible value of the middle expression. Therefore all entries internal to $S$ are full and all entries internal to $T$ are zero. Every vertex of $C$ has remaining degree one. The only available pairs across $S,T$ are the cycle edges, since any other such edge would be an odd-distance chord. Exactly two perfect matchings remain. Their full discrepancy is $|C|\ge6$, so one switch cannot connect them. These are the only two states in the fibre. Thus $\delta(B)\le h$ when $h$ is finite.

This construction fills entries to their **actual** residual upper bounds. After truncation one may obtain a different common background and a different degree vector.

### 4.3. Failure of isometry when arbitrary widths are allowed

For a cycle violating (E), retain only the two alternating perfect matchings $x,y$ on the cycle. All other multiplicities are zero. Write $S,T$ for its two shores as above. If no first switch is possible, the distance formula already fails. Otherwise consider any first switch $x\to z$. Its two removed edges cross the shores. If one new pair crosses, both cross. They would then both be cycle edges, as all other cross pairs are missing. This would give a four-cycle contained in the edges of a simple cycle of length at least six, which is impossible.

Thus one new edge lies in $S$ and one in $T$. The new matching $z$ is still edge-disjoint from $y$, giving $r(z,y)=r(x,y)$. In any partition for $z,y$ the two new red edges must belong to the same trail. Indeed, a closed walk crosses the cut of $S$ evenly many times. Each trail has even length, so it also has evenly many noncrossing edges, and these two are the only ones.

Take a maximum partition for $z,y$. Replace these two red edges in their part by the two deleted red edges of $x$. That part is still nonempty and balanced, because the four endpoints occur once each in both red pairs of edges. Partition it again if necessary. All other parts are unchanged. This gives $p(x,y)\ge p(z,y)$. By Lemma 3 the remaining path from $z$ to $y$ already requires at least $r(x,y)-p(x,y)$ moves, before counting the first move. Adding $L$ back to both states preserves the discrepancy, the maximum partition count and the constrained path lengths. This proves necessity of (E) for all permitted upper bounds.

### 4.4. Completing the equivalences

Universal isometry implies the original tests by Sections 4.1 and 4.3. These imply the truncated tests because truncation preserves the host and only removes available copies. Section 3.3 proves the converse. In a finite box, universal connectivity implies both tests by Sections 4.1 and 4.2. Isometry gives connectivity. This proves Theorem 1.

The lower bound from Section 3.3 and the constructions in Sections 4.1 and 4.2 give (1), including the case of an empty family. Odd closed trails have length at least three and each obstructing even cycle has length at least six. Both obstruction lengths are even. Truncation keeps $h,o$ unchanged. Widening at fixed support keeps $h$ unchanged and can only enlarge the family defining $o$. This proves Theorem 2. $\square$

## 5. The same discrepancy on different backgrounds

Start with the support and alternating difference drawn in [3, Figure 1]. We will compare the printed example with a saturated replacement. Set $L=0$. Give width one to the twelve edges of $K_{2,2,2}$ with parts $\{1,4\},\{2,5\},\{3,6\}$ and zero to the three remaining pairs. The cycle $1,2,3,4,5,6,1$ has no odd-distance chord. Thus $\delta=6$ and the first disconnected layer is three. Consider
$$
 M_+=\{12,34,56\},\qquad M_-=\{23,45,16\},\qquad
 D=\{13,15,35\}.
$$
**The printed pair.** Number the vertices of [3, Figure 1] clockwise from the top. The two states shown in the journal and preprint are $C\cup M_-$ and $C\cup M_+$ with $C=\{26,35\}$. Each has degree vector $(1,2,2,1,2,2)$. The text preceding the figure asserts that these two states cannot be joined by four-cycle switches in the simple fibre. The following path joins them. In each row delete the first two edges and add the next two.

| Step | Delete | Add | Resulting edge set |
|---|---|---|---|
| Start | | | $16,23,26,35,45$ |
| 1 | $16,45$ | $15,46$ | $15,23,26,35,46$ |
| 2 | $15,26$ | $12,56$ | $12,23,35,46,56$ |
| 3 | $23,46$ | $26,34$ | $12,26,34,35,56$ |

Each step uses four distinct vertices. The added edges belong to the support and are absent immediately before use. In particular, the second step releases the common edge $26$ and the last restores it. This correction concerns the illustrated pair only. Proposition 1 of [3] concerns the Graver basis and is unaffected.

**A disconnected replacement.** Use $D$ in place of $C$. The two states $D\cup M_+$ and $D\cup M_-$ have degrees $(3,1,3,1,3,1)$. Section 4.2 makes them the only two states of this fibre. Each state has six edges, three of them common.

The bare matchings $M_+,M_-$ have exactly the same signed difference. They belong to a connected fibre. In fact every perfect matching has one edge between each pair of parts, since the three pair counts have pairwise sums two. Order the three parts cyclically. In each part choose which of its two vertices is matched to the next part. The three choices determine the matching. Flipping one choice exchanges the partners of the two vertices of that part by a legal four-cycle switch. These flips connect all eight matchings.

## 6. Relation to previous work

Walkup [12, Theorems 1 and 2] obtained an interchange distance for binary matrices and a lower bound allowing cancellation. Majcher [6, Theorem 3 and Algorithm 2] treated classes of realizations including loopless multigraphs with a common multiplicity bound. For simple graphs, Will [13] and Erdős, Király and Miklós [10, Theorem 3.6] relate switch distance to maximum alternating partitions. Bousquet and Mary [8, Appendix A, Theorem 22] state the unrestricted loopless multigraph formula. We use this known formula as the benchmark. Our proofs of both inequalities work directly with copies.

Dyer and Müller [9, Lemmas 3 and 7] use odd chordality in their analysis of perfect matchings. The first-step argument in Section 4.3 uses their matching obstruction. We restore balanced parts to compare the two cost bounds. The present question ranges over all labelled degrees, including zeros and degrees greater than one. For complete bipartite support, connectivity with positive finite upper bounds follows from Rapallo and Yoshida [7, Theorem 3]. Their separate Problem 1 has a positive-margin hypothesis. Our constructions can have residual degree zero at unused labels.

The decomposition into compatible changes is related to the bounded-move arguments in Gross, Petrović and Stasi [1] and Hara and Takemura [2]. The structure of primitive graph walks is studied in [3, Condition 1 and Theorem 1] and [4, Theorem 3.1 and Corollary 3.2]. Section 3.2 also has to exclude support edges unused by the walk. Erdős, Kiss, Miklós and Soukup [5, Lemma 2.2 and Theorems 2.3 and 2.5] split an alternating circuit at an allowed pair and allow weighted longer swaps. Here the occupancy of such a pair determines the order of two shorter problems. Each path uses only unit four-cycle switches. Ohsugi and Hibi [11, Theorem 1.2] give a criterion for quadratic generation of the ordinary graph toric ideal. A fixed box constrains both the available support and the residual slack. Formula (1) measures the first discrepancy at which a fibre of that box can fail to be connected.

This article combines Theorem 1 of our manuscript *Degree-preserving switches in integer boxes and the complexity of attaining unrestricted distance* with Theorem 1 of *The first disconnected layer of four-cycle switches in a finite integer box*. The latter manuscript already records the connectivity criterion and truncation for finite boxes. We share its modules across the two comparisons of Theorem 1 and the two comparisons of Theorem 2. Its minimum formula also occurs in residual coordinates as Part I, Lemma 2 of *Counting edge doublings at fixed thresholds for switch disconnection and separated odd trails*. It is one result. The argument here derives the path bound by splitting directly at feasible intermediate states. We make no priority claim.

## 7. Formalization and contributions

The independent statement in `Challenge.lean` has five targets. The first two check Theorem 1 in finite and mixed boxes. For mixed boxes every finite trail fits under one finite common replacement for the infinite widths. Every finite path does too. The support and the list of edges with at least two copies are unchanged when all infinite widths are replaced by any common integer at least two. The proof uses these facts to pass between the constrained problems while keeping the prescribed finite widths fixed. The next two targets check (1) at every nonnegative integer budget and its consequences. The last target checks the printed pair and its replacement in Section 5, starting from explicit lists of edges.

The formal lower bound uses the cancellation process in Section 2. For the least discrepancy, the code separately treats a smallest disconnected difference, splits it by the same alternating-trail arguments and tests isolation of the saturated construction by excluding a first switch. Our earlier simple-graph work on signed switch orderings supplies background on alternating partitions. The extraction argument adapts a two-step degree invariant from [our simple-graph implementation](https://github.com/Ranbaixin/signed-switch-choices/blob/44628daabf2d4ae7679f77f2c47c0891dacd2199/TraceCounterExtract.lean), tracking the remaining copies of each colour by independent permutations. The transcription of the drawings and the exact sizes of the example fibres are outside the five comparisons. The results on specified-endpoint decision complexity, signed ordering and edge-doubling counts from the companion manuscripts are also outside these comparisons.

Ran Baixin set the direction and goals, organized the work, allocated computing resources, made project decisions, selected the results and managed maintenance and release preparation. OpenAI Codex GPT-6 and native research agents carried out the derivations, literature checks, Lean implementation, computational checks, exposition and automated review. No human mathematical verification or peer review is claimed.

## References

The numbering of results and pages follows the versions linked below.

1. E. Gross, S. Petrović and D. Stasi. [Goodness-of-fit for log-linear network models: Dynamic Markov bases using hypergraphs](https://arxiv.org/pdf/1401.4896v1#page=8). arXiv:1401.4896v1, pp. 8–9. Definition 2.7 and Proposition 2.8 on bounded moves.
2. H. Hara and A. Takemura. [Connecting tables with zero-one entries by a subset of a Markov basis](https://arxiv.org/pdf/0908.4461v2#page=4). arXiv:0908.4461v2, pp. 4–6. Propositions 2.1 and 2.4 on binary tables and distance reduction.
3. M. Ogawa, H. Hara and A. Takemura. [Graver basis for an undirected graph and its application to testing the beta model of random graphs](https://arxiv.org/pdf/1102.2583v3#page=7). arXiv:1102.2583v3, [Figure 1 and preceding text on p. 4](https://arxiv.org/pdf/1102.2583v3#page=4) and p. 7, Condition 1, Theorem 1 and Remark 2. *Annals of the Institute of Statistical Mathematics* **65** (2013), 191–212. See [pp. 194–195, Figure 1 and the text on accessibility](https://www.ism.ac.jp/editsec/aism/pdf/10463_2012_Article_367.pdf#page=4).
4. E. Reyes, C. Tatakis and A. Thoma. [Minimal generators of toric ideals of graphs](https://arxiv.org/pdf/1002.2045v1#page=5). arXiv:1002.2045v1, pp. 5–7, Theorem 3.1 and Corollary 3.2.
5. P. L. Erdős, S. Z. Kiss, I. Miklós and L. Soukup. [Constructing, sampling and counting graphical realizations of restricted degree sequences](https://arxiv.org/pdf/1301.7523v3#page=5). arXiv:1301.7523v3, pp. 5–8. Lemma 2.2 and Theorem 2.3 on splitting and allowed swaps, [Theorem 2.5 and equation (2.3) on weighted distance](https://arxiv.org/pdf/1301.7523v3#page=7).
6. Z. Majcher. [Alternating cycles and realizations of a degree sequence](https://dml.cz/bitstream/handle/10338.dmlcz/106561/CommentatMathUnivCarol_028-1987-3_10.pdf#page=11). *Commentationes Mathematicae Universitatis Carolinae* **28** (1987), 467–480.
7. F. Rapallo and R. Yoshida. [Markov bases and subbases for bounded contingency tables](https://arxiv.org/pdf/0905.4841v3#page=15). arXiv:0905.4841v3, p. 15, Theorem 3. See also [Problem 1 on structural zeros and positive margins, p. 20](https://arxiv.org/pdf/0905.4841v3#page=20).
8. N. Bousquet and A. Mary. [Reconfiguration of graphs with connectivity constraints](https://arxiv.org/pdf/1809.05443v1#page=17). arXiv:1809.05443v1 (2018), Appendix A.
9. M. Dyer and H. Müller. [Counting perfect matchings and the switch chain](https://arxiv.org/pdf/1705.05790v4#page=5). arXiv:1705.05790v4 (2018), pp. 5–8, 12.
10. P. L. Erdős, Z. Király and I. Miklós. [On the swap-distances of different realizations of a graphical degree sequence](https://arxiv.org/pdf/1205.2842v3#page=10). *Combinatorics, Probability and Computing* **22** (2013), 366–383.
11. H. Ohsugi and T. Hibi. [Toric ideals generated by quadratic binomials](https://doi.org/10.1006/jabr.1999.7918). *Journal of Algebra* **218** (1999), 509–527. Theorem 1.2.
12. D. W. Walkup. [Minimal interchanges of (0, 1)-matrices and disjoint circuits in a graph](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/E5DA6D6BAFCFB321758056DC7CBAA147/S0008414X00039778a.pdf/minimal-interchanges-of-0-1-matrices-and-disjoint-circuits-in-a-graph.pdf#page=1). *Canadian Journal of Mathematics* **17** (1965), 831–838.
13. T. G. Will. [Switching distance between graphs with the same degrees](https://epubs.siam.org/doi/10.1137/S0895480197331156). *SIAM Journal on Discrete Mathematics* **12** (1999), 298–306.
