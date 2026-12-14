# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Distinct prime factors in maximum-sum pairwise coprime sets

## Original statement

    For each positive integer $n$, call a set $S\subseteq\{1,\ldots,n\}$ admissible if its distinct elements are pairwise coprime. Write $G(n)$ for the maximum of $\sum_{a\in S}a$ over admissible sets. Is it true that for every positive integer $r$ there is a threshold $n_0(r)$ such that for every $n>n_0(r)$, every admissible $S$ attaining $G(n)$ contains an integer $a$ with more than $r$ distinct prime factors?

## Source or original work

    Paul Erdős, On two unconventional number theoretic functions and on some related problems, Calcutta Mathematical Society, Diamond-cum-Platinum Jubilee Commemoration Volume, Part I (1984), pp. 113–121. Printed p. 120, the distinct-prime-factor question following equations (29) and (30).

## Definitions and assumptions

    The interval includes $1$ and $n$. The integer $1$ is admissible as an element and has zero prime factors. Each prime divisor of an element is counted once, regardless of its exponent. A set $S$ attains the maximum if $\sum_{a\in T}a\le\sum_{a\in S}a$ for every admissible $T\subseteq\{1,\ldots,n\}$.
