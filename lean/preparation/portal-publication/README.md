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

## Source attribution

Authors: Paul Erdős

Location: Printed p. 120 (PDF p. 8), the second question after equation (30), referring to the maximizing sets in equation (29).

Paul Erdős states the question and points out the case of one prime factor. Kenta Kitamura gives a later unconditional refutation through the eventual upper bound of two distinct prime factors for every element of every maximizing set.

Previous manuscript commit: `c63bd50057c5ad7a5c7017cec169624e504ab9a9`

## 中文题名

最大总和的两两互素集合中是否必有多素因子的整数

## 中文题面

对每个正整数 $n$，若集合 $S\subseteq\{1,\ldots,n\}$ 中任意两个不同的元素互素，就称 $S$ 为可容许集合。记 $G(n)$ 为所有可容许集合的元素总和 $\sum_{a\in S}a$ 的最大值。对每个正整数 $r$，是否存在门槛 $n_0(r)$，使得对每个 $n>n_0(r)$，每个达到 $G(n)$ 的可容许集合 $S$ 都含有一个拥有超过 $r$ 个不同素因子的整数 $a$？

## 中文假设

区间包含两个端点 $1$ 和 $n$。整数 $1$ 可以入集，其素因子个数为零。每个素因子只计一次，与其指数无关。若每个可容许集合 $T\subseteq\{1,\ldots,n\}$ 都满足 $\sum_{a\in T}a\le\sum_{a\in S}a$，则 $S$ 达到最大总和。

## 中文来源说明

Paul Erdős，《On two unconventional number theoretic functions and on some related problems》，加尔各答数学会纪念文集第一册（1984 年），第 113–121 页。本问见印刷第 120 页，公式（29）和（30）后的素因子提问。
