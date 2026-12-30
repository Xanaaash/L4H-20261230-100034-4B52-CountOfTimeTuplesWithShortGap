# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting time tuples with a short gap

## Original statement

    Let $n$, $r$ and $h$ be nonnegative integers with $r\ge1$. A time tuple is a choice of integers $1\le t_1<\dots<t_r<n$, and its $r+1$ gaps are $t_1,\ t_2-t_1,\ \dots,\ t_r-t_{r-1},\ n-t_r$. Call the tuple bad when some gap is smaller than $h$. Then the number of bad tuples is at most $$(r+1)\sum_{\delta=1}^{h-1}\binom{n-\delta-1}{r-1}\le\frac{(r+1)\,r\,h\,n^{r-1}}{r!},$$ where a term with $\delta\ge n$ counts as zero.

## Source or original work

    Weiming Kong states this count inside the proof of Lemma 2 in a 2026 arXiv preprint on Lev's conjecture and obtains it from compositions of the order into positive gaps and a union bound.

## Definitions and assumptions

    The edition applies the bound with $h=\lceil 32(R_0+1)L\rceil$ and $1\le r\le R_0+1$ for large $n$. The counting argument does not use these choices, so the statement is made for all $n$, all $r\ge1$ and all $h$.
