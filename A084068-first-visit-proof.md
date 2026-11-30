# The first visit to each height in the A348295 walk

Set \(\alpha=\sqrt2-1\), \(f(j)=\lfloor j\alpha\rfloor\), \(B(j)=2j+f(j)\), and
\[
S(n)=\sum_{k=1}^n(-1)^{f(k)}.
\]
Let \(P_m\) be the Pell numbers with \((P_0,P_1)=(0,1)\) and \(Q_m\) the companion Pell numbers with \((Q_0,Q_1)=(1,1)\). Both satisfy \(R_{m+2}=2R_{m+1}+R_m\). The first time \(S(n)\) reaches height \(m\) is \(P_m\) for even \(m\) and \(Q_m\) for odd \(m\). For positive \(m\) this time is \(A084068(m)\). At height zero it is time zero.

## The run identity

Since \(1/\alpha=2+\alpha\), the positive indices with \(f(k)=j\) are exactly \(B(j)<k\le B(j+1)\). Their number is \(2+f(j+1)-f(j)\), with the final difference either zero or one. The walk rises by one per step in even runs and falls by one per step in odd runs.

Summing the first two steps of each run up to the endpoint \(B(j)\) gives \(1-(-1)^j\). The extra steps correspond to the increases of \(f\) from \(i-1\) to \(i\) for \(1\le i\le f(j)\). Each increase occurs from index \(B(i)\) to index \(B(i)+1\), so its associated extra step in the walk belongs to run \(B(i)\) and has sign \((-1)^{B(i)}=(-1)^{f(i)}\). This gives the identity used in the official Putnam 2020 B6 solution,
\[
S(B(j))=1-(-1)^j+S(f(j)).
\]
In particular, if \(r\) is odd, \(B(r)\) is a peak of height \(S(f(r))+2\).

## Lifting the first visit by two heights

Suppose the first visit to height \(m\) is at time \(u\). Every earlier height is strictly below \(m\), because the walk starts at zero and each step has size one. For \(m=0\) the assertion about earlier times is vacuous. Assume that \(r\) is the first odd index with \(f(r)=u\). Monotonicity of \(f\) gives \(f(j)<u\) for all earlier odd indices \(j\). Every earlier peak is therefore below \(m+2\). Between consecutive peaks the walk falls and then rises, and the final run up to \(B(r)\) is strictly increasing. As \(S(B(r))=S(u)+2=m+2\), the first visit to height \(m+2\) occurs at \(B(r)\).

Once a first visit occurs at \(u=B(r_0)\) for an odd index \(r_0\), the next required odd index is explicit. Write \(r_0/\alpha=u+d\) with \(0\le d<1\). Using \(\alpha^2+2\alpha=1\) gives
\[
(2u+r_0)\alpha=u+\alpha^2d.
\]
The index \(2u+r_0\) is odd and has floor value \(u\). The previous odd index, if present, has floor value below \(u\) since \(\alpha^2d<2\alpha\). Thus the first-visit time and its odd peak index change by
\[
(u,r_0)\longmapsto (5u+2r_0,\ 2u+r_0)
\]
when the height increases by two. Heights zero and one first occur at times zero and one. Applying the lift with \(f(1)=0\) and \(f(3)=1\) gives the initial peak pairs \((2,1)\) at height two and \((7,3)\) at height three.

## Identification with A084068

The Pell pair advances by \((P,Q)\mapsto(P+Q,2P+Q)\) per height, and by \((P,Q)\mapsto(3P+2Q,4P+3Q)\) per two heights. At height two the peak pair is \((P_2,Q_2-P_2)\). At height three it is \((Q_3,2P_3-Q_3)\). Substituting the two-height Pell update into these two formulas gives the same pair update as the first-visit lift. Induction over each parity branch proves the claimed first times.

Writing \(R(m)\) for the resulting times, the Pell pair update gives \(R(m+4)=6R(m+2)-R(m)\) with initial values \(0,1,2,7\). Its ordinary generating function is \(x(1+x)^2/(1-6x^2+x^4)\), the generating function recorded in A084068. Restricting to the positive index range gives the conjecture as stated.

## Attribution and scope

Jianing Song posed the first-visit conjecture in A084068 on July 16, 2022. Chai Wah Wu verified the first 32 terms in 2021. The Putnam solutions supply the run identity and the Pell calculation for the even heights. The cited *OEIS Open* result proves unboundedness, and the published Pell gcd proof covers a separate assertion in A084068. The first-visit proof here verifies minimality for all heights and includes the odd branch. It was developed with OpenAI Codex for GitHub user ruftyboy.

[OEIS A084068](https://oeis.org/A084068) · [OEIS A348295](https://oeis.org/A348295) · [Putnam 2020 B6](https://kskedlaya.org/putnam-archive/2020s.pdf#page=7) · [OEIS Open](https://arxiv.org/html/2608.11941v1) · [Pell gcd proof](https://www.trureturing.org/research/oeis-a084068-pell-companion-gcd/)
