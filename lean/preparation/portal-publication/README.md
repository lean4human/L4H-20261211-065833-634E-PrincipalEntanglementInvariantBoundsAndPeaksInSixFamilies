# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bounds and peaks of the principal entanglement invariant in six tensor families

## Original statement

    Fix a tuple $p$ of initial dimensions. Write $(p,t)$ for the tuple obtained by appending the positive integer $t$ and $P$ for the product of the entries of $p$.
    
    - For each of the four-partite families with $p\in\{(2,2,2),(2,2,3),(2,2,4),(2,3,3)\}$, the authors conjecture that for every integer $t\ge 1$,
      $$
      N_{(p,t)}\ne 0\ \Longrightarrow\ 2\le t\le P-2 .
      $$
    - For each of the five-partite families with $p\in\{(2,2,2,2),(2,2,2,3)\}$, the authors conjecture that for every integer $t\ge 1$,
      $$
      N_{(p,t)}\ne 0\ \Longrightarrow\ 1\le t\le P-1 .
      $$
    
    For each of the six families, they also conjecture that the maximum over all positive integers $t$ is attained at $t=P/2$. All six products $P$ are even. Equivalently, the peak claim for each listed family is $N_{(p,t)}\le N_{(p,P/2)}$ for every integer $t\ge 1$.

## Source or original work

    Roman V. Buniy, Robert P. Feger, and Thomas W. Kephart. Decoherence and the Classes of Maximally Entangled States. 2022 preprint. Page fifteen, Section Three, subsection B, parts two and three. The four-partite and five-partite examples are in Tables Six through Eleven on pages fifteen and sixteen.

## Definitions and assumptions

    For a tuple of positive integer dimensions $D=(d_1,\ldots,d_n)$, put $I_D=\prod_{i=1}^n\{1,\ldots,d_i\}$ and use tensor coordinates over $\mathbb C$ in fixed local bases. For $x\in I_D$, let $x[i\leftarrow b]$ be $x$ with its coordinate at site $i$ replaced by $b$.
    
    For each coefficient array $v\in\mathbb C^{I_D}$, let $K_D(v)$ be the joint kernel consisting of all $w\in\mathbb C^{I_D}$ satisfying
    $$
    \sum_{\substack{x\in I_D\\ x_i=a}} v_x w_{x[i\leftarrow b]}=0
    \qquad (1\le i\le n,\quad 1\le a,b\le d_i).
    $$
    These are bilinear contractions over the complement of each singleton site. The principal entanglement invariant of the system is its least possible joint nullity,
    $$
    N_D=\min_{v\in\mathbb C^{I_D}}\dim_{\mathbb C}K_D(v).
    $$
    This is the value of the principal invariant on the maximally entangled class, whose members minimize every invariant in the paper.
