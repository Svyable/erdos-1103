# Erdős #1103: shorter uniform extension windows

**Theorem (written, unconditional).** Fix \(1/5-2/90935<\theta<1/5\). For a \(k\)-element set \(A\) of positive integers with all sums in \(A+A\) squarefree, set \(M=\max A\). The first \(x>M\) for which \(A\cup\{x\}\) is admissible satisfies
\[
x-M\le \exp(O_\theta(\sqrt{k}))(1+M^\theta).
\]
The same bound holds if \(x\) must [simultaneously increase all nonsaturated odd-prime projections](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md). More precisely let \(X\) be an integer \(\ge M\), \(H=\lceil X^\theta\rceil\), and \(\delta(A)\) be the product of local admissible proportions (use the stricter product for saturation). There are constants \(c_\theta>0\) and \(X_\theta\) such that, for \(X\ge X_\theta\) and \(k\le c_\theta(\log X)^2\), the count in \((X,X+H]\) is
\[
H\delta(A)\bigl(1+O_\theta(1/\log X)\bigr)
\]
uniformly in the seed. This improves the previous square-root endpoint dependence. It does not improve the greedy \(\exp(O(\sqrt n))\) growth order, prove the desired density-scale window for all seeds, or settle #1103.

## Large square input

Use [Pandey's short-interval proof, §2.1](https://arxiv.org/html/2401.13981v3#S2.SS1), in the explicit range from the pinned [Lean statement `Squarefree.key_dyadic_assembly_explicit`](https://github.com/mayankpandey9973/squarefree-explicit-formalized/blob/f0c7baf2d046503f49c8f220690ba1c91e42fe82/squarefree_lean/Squarefree/DyadicAssembly.lean). It is the **raw large-square divisor count**, not just an asymptotic for squarefree numbers. Set \(g=1-5\theta\in(0,2/18187)\). With \(h=N^\theta\), the theorem bounds the number of integers \(d\) in \([D,2D]\) whose square divides an integer in \([N,N+h]\) by \(O_\theta(hN^{-u_0})\) when \(hN^{-u_0}\le D\le \sqrt N\), for some \(u_0>0\). Shrink to \(u=\min(u_0,\theta/4)\). For \(d\ge N^{\theta-u}\) there is at most one hit per \(d\) since \(d^2>h\) for large \(N\). A dyadic cover and the interval \((\sqrt N,\sqrt{N+h}]\) (at most one further integer \(d\)) give \(O_\theta(hN^{-u}\log N+1)\) hits.

Take \(Y=\lceil(4X)^{\theta-u}\rceil\). For every shifted length-\(H\) interval belonging to \(x\), \(x+a\), or \(x-a\), all relevant integers lie in \([1,3X]\) for large \(X\). Discard values below \(X^{\theta/2}\), at a cost of at most \(X^{\theta/2}+1\) per shift. Cover the remainder by successive intervals starting at \(N\ge X^{\theta/2}\) of integer length \(\lfloor N^\theta\rfloor\), with only the final interval allowed to overshoot. Their total lengths are \(O_\theta(H)\), and their start points are at most \(3X\). Each is contained in the Pandey window and its cutoff \(N^{\theta-u}\) is at most \(Y\). Therefore the total error from primes \(p>Y\) is
\[
O_\theta\!\bigl(FH[X^{-\theta/2}+X^{-\theta u/2}\log X]\bigr)
\]
over at most \(F\) shifts, counting each shift separately. The \(+1\) per block is absorbed into \(hN^{-u}\) for large \(N\). This includes the leftmost \(x-a\) interval even when \(X-a=0\).

## The uniform sieve

Follow the [CRT and Bonferroni seed sieve](https://github.com/Svyable/formal-conjectures/blob/472592c77ba55a4e2c2043690605c3556be58826/research/erdos-1103/QUANTITATIVE-SATURATION.md), with one change: **condition on each medium prime before counting, and apply the raw divisor bound only to the far tail**. Take \(F=k+1\) ordinarily (shifts \(x,x+a\)), \(F=2k+1\) for saturation (also \(x-a\)), \(z=\lceil\sqrt{2F}\rceil\), and \(w=\lceil F\log X\rceil\). Retain every allowed class, say \(\ell\ge1\) classes, modulo \(W=4\prod_{3\le p\le z}p^2\). At \(p>z\) the seed cannot be saturated and the forbidden class count \(f_p\le F\) corresponds to the indicated shifts. Set \(g_p=f_p/p^2\), \(\Pi=\prod_{z<p\le w}(1-g_p)\), \(\lambda=\sum_{z<p\le w}g_p\), \(\Phi=\sum_{z<p\le w}f_p\). Let \(m\) be the least odd integer at least \(e^2\lambda+3+\log\log X\) and \(R=\sum_{j\le m+1}\Phi^j/j!\).

Within each allowed class modulo \(W\), every intersection of prescribed forbidden classes has its exact CRT density times \(H\), up to error one per residue. Odd/even Bonferroni therefore bounds the count through \(w\) above and below by \(H\ell\Pi/W\), with relative main-term error \(O(1/\log X)\) and absolute rounding error \(\ell R\). Specifically \(\Pi\ge e^{-2\lambda}\), and for \(j=m+1,m+2\) the elementary symmetric error is at most \((e\lambda/j)^j\le e^{-j}=O(\Pi/\log X)\).

For each forbidden class at \(w<p\le Y\), apply the same **even upper sieve** after imposing that class. This works for every modulus size, since the discrepancy per CRT class remains at most one. Summation gives medium-tail main term \(O(H\ell\Pi/(W\log X))\) and rounding at most \(\ell FRY\). The main-term estimate uses \(F\sum_{p>w}p^{-2}\le F/w\); the same bound shows \(\delta(A)=(\ell\Pi/W)(1+O(1/\log X))\). If the medium range is empty it contributes nothing.

The estimates \(\log(W/\Pi)=O(\sqrt{k})\), \(\lambda=O(\sqrt{k}/\log(k+2))\) follow from the Chebyshev prime bound, and \(\Phi=O(k^2\log X)\). Consequently
\[
\log R\ll(\sqrt{k}/\log(k+2)+1+\log\log X)(\log(k+2)+1+\log\log X)
=O(\sqrt{k})+o(\log X)
\]
uniformly for \(k\le(\log X)^2\): separate \(k\ge\log X\) from \(k<\log X\). Dividing the rounding error by \(H\ell\Pi/W\) leaves \((W/\Pi)R(1+FY)/H\), which saves a fixed power of \(X\) when \(c_\theta\) is sufficiently small because \(Y/H=O(X^{-u})\). The large-square error independently saves a power even after division by \(H\ell\Pi/W\), because \(W/\Pi=e^{O(\sqrt{k})}\) and \(\ell\ge1\). Applying these lower-tail subtractions to the odd sieve and using the even sieve alone for the upper bound proves the count.

For the uniform gap at every \(M\), use the count at \(X=M\) when \(M\ge\exp(C_\theta\sqrt{k})\). The main term then grows and the relative error is less than one. Below that threshold the old \(\exp(O(\sqrt{k}))(1+\sqrt M)\) bound is already \(\exp(O_\theta(\sqrt{k}))\).

## Independent elementary fallback: exponent \(1/3\)

In a shifted interval \((N,T]\) of length \(H\), an integer divisible by a prime square \(p^2\) with \(p>Y\) has the form \(q p^2\) for \(q\le T/Y^2\). For each \(q\), counting *all integer* \(p\) costs at most \(1+H/(\sqrt T\sqrt q)\). Summing gives \(T/Y^2+2H/Y\) hits. Apply one-class Bonferroni with the original \(w=4F\) and fixed relative truncation as in the original seed sieve. At \(w<p\le Y\) the main term costs at most \(9H/(32D)\), \(D=W/\Pi\), and rounding \(FRY\). Before the medium and far tails the lower bound is at least \(7H/(8D)-R\), hence after the medium tail it is at least \(H/(2D)-R-FRY\). All shifted \(T\) are at most \(2(X+H)\), so picking \(Y\) at least \(w+1,64DF,X^{1/3}\) absorbs the \(H\)-part of the far-tail error into the main term; the \(X\)-part is at most \(2FY\). With \(H=\lceil64DFRY\rceil\) the lower bound is positive. Thus the uniform exponent \(1/3\) uses only the original seed sieve and divisor switching.

## Verification boundary

The pinned upstream Lean theorem and its `dCard` interval definition were read; its build was not replayed here. The local `Erdos1103/ShortWindow.lean` checks unique multiples and a tail-absorption implication. The combination and the uniform counting estimates are written, not yet end-to-end Lean-certified or externally refereed. No priority claim.
