# Exact first-return gaps at a fixed extension density

**Theorem.** Let \(A\) be a fixed nonempty finite subset of the positive integers with all sums in \(A+A\) squarefree. Say \(x>\max A\) is a *saturating extension* if it is legal and at each odd prime \(p\) it increases the number of occupied residues modulo \(p^2\) by one unless that number already equals \((p^2-1)/2\).

There is a modulus \(W\), depending only on \(|A|\), such that for every positive multiple \(T\) of \(W\) there is a positive-natural-density set of \(x\) with these two properties:

1. \(x\) is a saturating extension of \(A\).
2. The **first** legal extension of \(A\cup\{x\}\) after \(x\) is exactly \(x+T\).

In fact for any positive integer \(T\) the existence of such an \(x\) is equivalent to a finite local test given below. Therefore the next-term gap can take arbitrarily large exact values even on seeds of one fixed size and **one fixed positive extension density**. This rules out an upper bound in terms of density alone for all seeds; it says nothing about the greedy sequence from a fixed starting seed.

## Exact local test for \(T\)

Put \(k=|A|\), and take \(z=\lceil\sqrt{3k+3}\rceil+1\). Necessarily \(4\mid T\): every member of an admissible set is odd by its self-sum, and any two members share the same class modulo four by their pair sum. At each odd \(p\le z\) require at least one class of \(x\bmod p^2\) such that \(x\) satisfies the saturating extension test for \(A\) and none of
\[
x+T,\qquad x+T+a\ (a\in A),\qquad 2x+T
\]
is zero modulo \(p^2\). These rules are necessary because \(x+T\) must itself also be legal. The local saturation test at odd \(p\) is explicit: if its residue set \(R_p\) is full, require \(x\in R_p\); otherwise avoid \(0\) and \(\pm R_p\). Admissibility of \(A\) implies \(0\notin R_p\) and \(R_p\cap(-R_p)=\varnothing\).

At \(p>z\) the seed cannot be saturated, and the combined test excludes at most \(3k+3\) distinct classes, arising from
\[
x,\quad x+T,\quad x+a,\quad x+T+a,\quad x-a\quad(a\in A),\quad 2x+T .
\]
All are linear and have slopes invertible modulo the odd prime square. Thus the combined test is automatically nonempty at these primes. In particular it passes everywhere if \(T\) is a positive multiple of \(W=4\prod_{3\le p\le z}p^2\): at \(p\le z\) a legal saturating class exists, and \(T\equiv0\bmod p^2\) makes the new conditions duplicate \(x,x+a,2x\).

For example, with \(A=\{1,5,21\}\) the gap \(T=4\) is impossible at \(p=3\): the only saturating choices are \(x\equiv2,7\pmod9\). The first makes \(x+4+21\equiv0\pmod9\); the second makes \(2x+4\equiv0\pmod9\). The same seed realizes gap 80 in the exact examples below.

## Force exactness without spoiling either endpoint

For each \(t\in4\mathbb Z\) with \(0<t<T\), select a distinct odd prime \(q_t>z\) not dividing any of the finitely many nonzero numerators obtained when substituting \(x=-t/2\) into the displayed linear forms and multiplying when needed by two. These numerators are, up to a nonzero factor two,
\[
-t,\quad 2T-t,\quad 2a-t,\quad 2T+2a-t,\quad -2a-t,\quad T-t.
\]
They are nonzero by \(0<t<T\), \(a>0\), and \(t,T\equiv0\bmod4\) while \(a\) is odd. Impose \(2x+t\equiv0\bmod q_t^2\). This does not violate the local combined test. But the candidate \(x+t\) now fails because its sum with \(x\) is divisible by \(q_t^2\). All other interior \(t\) fail the modulo-four condition. This plants every obstruction without banning the endpoint \(x+T\).

## Count the witnesses

At two choose the seed's prescribed class; at each \(q_t\) use the planted class; impose all other combined tests. For any finite prime cutoff beyond the planted primes, CRT gives a natural density equal to the product of the corresponding allowed proportions. The limiting product is positive because the finitely many special factors are positive and all other excluded proportions are \(O_A(p^{-2})\). To pass to infinitely many primes, count \(x\le X\): beyond a cutoff \(Y\) all possible failures come from one of the finitely many linear forms above. For \(x>\max A\) they are positive and at most \(2X+O_{A,T}(1)\); the count of exceptions for a fixed form is at most \(X\sum_{p>Y}p^{-2}+O_{A,T}(\sqrt X)\), as each odd prime square accounts for at most \(X/p^2+1\) hits. Let \(X\to\infty\) then \(Y\to\infty\). This proves positive density of witnesses and sufficiency of the finite test.

After adjoining any saturating \(x\) the residue counts \(r'_p=\min(r_p(A)+1,(p^2-1)/2)\) are the same for every witness, regardless of \(T\). The ordinary legal-extension density is \( \tfrac14\prod_{p>2}(1-(1+r'_p)/p^2)\), by CRT and the same tail bound, so it is fixed and positive. A bound depending only on this density, even if also allowed to depend on \(k+1\), cannot hold over all seeds.

## Reproducibility and limits

[Lean](../Erdos1103/GapPlanting.lean) checks the parity and numerator nonvanishing steps on the project Lean toolchain. [Exact examples](exact-gap-witnesses.py) use integer square tests to check three saturating extensions and their precise next terms. The positive-density theorem uses the written CRT and tail argument, not a compiled end-to-end proof. Related primary source: [van Doorn–Tao on squarefree translates](https://arxiv.org/abs/2512.01087). No claim of historical priority or resolution of #1103.
