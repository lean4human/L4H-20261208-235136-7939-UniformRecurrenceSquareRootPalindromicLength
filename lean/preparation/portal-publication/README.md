# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Square-root lower bound for a uniformly recurrent word (Ambrož et al., §7(iv))

## Original statement

    Let $u=u_0u_1\cdots$ be a one-sided infinite word over a finite alphabet $A$. A factor of length $n$ is a contiguous block of $n$ letters beginning at any position. The palindromic length $|w|_{\mathrm{pal}}$ of a finite word $w$ is the minimum number of nonempty palindromes whose concatenation is $w$, with $|\varepsilon|_{\mathrm{pal}}=0$. Define
    $$\mathrm{PL}_u(n)=\max\{\,|w|_{\mathrm{pal}} : w\text{ is a factor of }u\text{ of length }n\,\}.$$
    Call $u$ uniformly recurrent if, for each finite factor $w$ of $u$, there is a length $B$ such that every length-$B$ factor of $u$ contains $w$.
    
    Do there exist a finite alphabet $A$, a uniformly recurrent infinite word $u$ over $A$, and a real constant $c>0$ such that
    $$\mathrm{PL}_u(n)\ge c\sqrt{n}\qquad\text{for every integer }n\ge 0?$$

## Source or original work

    Petr Ambrož, Ondřej Kadlec, Zuzana Masáková, Edita Pelantová. Palindromic length of words and morphisms in class P. arXiv:1812.00711v2 (4 December 2018). Theoretical Computer Science 780 (2019), 74–83, DOI 10.1016/j.tcs.2019.02.024. arXiv:1812.00711v2, §7(iv), printed p. 15. See §1, p. 2, and Proposition 14, p. 12.

## Definitions and assumptions

    The same word and positive constant apply at every length. The quantifier follows Proposition 14, which gives its estimate at every natural length. The case $n=0$ follows from the empty-word convention.
