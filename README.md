# Counting time tuples with a short gap

## Original statement

Let $n$, $r$ and $h$ be nonnegative integers with $r\ge1$. A time tuple is a choice of integers $1\le t_1<\dots<t_r<n$, and its $r+1$ gaps are $t_1,\ t_2-t_1,\ \dots,\ t_r-t_{r-1},\ n-t_r$. Call the tuple bad when some gap is smaller than $h$. Then the number of bad tuples is at most $$(r+1)\sum_{\delta=1}^{h-1}\binom{n-\delta-1}{r-1}\le\frac{(r+1)\,r\,h\,n^{r-1}}{r!},$$ where a term with $\delta\ge n$ counts as zero.

## Source or original work

Weiming Kong states this count inside the proof of Lemma 2 in a 2026 arXiv preprint on Lev's conjecture and obtains it from compositions of the order into positive gaps and a union bound.

## Definitions and assumptions

The edition applies the bound with $h=\lceil 32(R_0+1)L\rceil$ and $1\le r\le R_0+1$ for large $n$. The counting argument does not use these choices, so the statement is made for all $n$, all $r\ge1$ and all $h$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

On Lev's conjecture on random partial sums in finite abelian groups

https://arxiv.org/pdf/2612.33544v1

Paper 6b335e97735b7ec69de28586 / 13 / root

SHA-256: 30f7a7a938ab5f87a97e87a5f21339713e4330844a0919084c99f50be8e5bac9

Section 3 Quantitative inclusion-exclusion, page 3, proof of Lemma 2, display after A union bound gives, bounding the number of bad time tuples

Proof. Put $L = \log n$, $R_0 = \lceil 3L/\log L \rceil$, and $h = \lceil 32(R_0 + 1)L \rceil$ for sufficiently large $n$. For $1 \le r \le R_0 + 1$, call a time tuple good if each of its $r + 1$ positive gaps, including the first and last, is at least $h$. Eventually $h \le \lfloor n/8 \rfloor$, so (2) estimates each prescribed good event by $n^{-r}$ with error $(3/4)^h$. For a bad tuple use (1). To count bad tuples, note the bijection between time tuples and compositions of $n$ into $r + 1$ positive gaps. For a fixed gap index and a value $1 \le \delta < h$, the other $r$ gaps can be chosen in $\binom{n - \delta - 1}{r - 1}$ ways, interpreted as zero if infeasible. A union bound gives $$\#\mathrm{bad} \le (r + 1) \sum_{\delta = 1}^{h - 1} \binom{n - \delta - 1}{r - 1} \le (r + 1) r h\, n^{r - 1}/r!.$$ The bound holds also for $r = 1$.
