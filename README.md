# First visits of the A348295 walk

Jianing Song conjectured that [OEIS A084068](https://oeis.org/A084068) gives the first time the [A348295 walk](https://oeis.org/A348295) reaches each positive height. This package proves the conjecture for every height, with time zero included for height zero.

If \(S(n)=\sum_{j=1}^{n}(-1)^{\lfloor j(\sqrt2-1)\rfloor}\), then the least time \(n\) with \(S(n)=m\) is the Pell number \(P_m\) when \(m\) is even and the companion Pell number \(Q_m\) when \(m\) is odd. Both Pell sequences satisfy the recurrence \(R_{m+2}=2R_{m+1}+R_m\), with \((P_0,P_1)=(0,1)\) and \((Q_0,Q_1)=(1,1)\).

## Proofs and code

- [Written proof](A084068-first-visit-proof.md)
- [Complete Lean first-visit proof](A348295FirstVisit.lean)
- [Lean walk definitions and run lemmas](A348299Recurrence.lean)
- [Independent integer verification](verify_a084068.py)

The main declaration is `A348295.recordIndex_isLeast`. The declarations `A348295.recordIndex_initial`, `A348295.recordIndex_three` and `A348295.recordIndex_four` verify the initial values and the recurrence from the A084068 generating function. The dependency file contains the earlier A348299 development from which this proof imports only the walk definitions and lemmas.

## Reproduction

Install [Lean and Elan](https://lean-lang.org/install/). From the root of this repository, run

```sh
lake update
lake exe cache get
lake build
python verify_a084068.py
```

The package pins Lean 4.33.1 and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474. The Lean kernel checks the all-height result using only propext, Classical.choice and Quot.sound. The Python program checks the integer walk through time 1,000,000 using integer square roots, and separately compares the two descriptions of A084068. The Pell formula also agrees with all 2,608 entries in the [published A084068 table](https://oeis.org/A084068/b084068.txt).

## Attribution

Jianing Song posed the first-visit conjecture and authored A348295. Chai Wah Wu checked the first 32 heights, and R. J. Mathar recorded the Pell description of A084068. The first-visit proof and its formalization were developed with OpenAI Codex for [ruftyboy](https://github.com/ruftyboy). The [official Putnam 2020 B6 solutions](https://kskedlaya.org/putnam-archive/2020s.pdf#page=7) supply the run identity and an even-height Pell calculation. The Lean run lemmas adapt work by [npnelson in Left to Solve PR 50211](https://github.com/lefttosolve2/open-math-agents/pull/50211). See [third-party notices](THIRD-PARTY-NOTICES.md) for the upstream license.
