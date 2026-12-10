# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Moradi–Rampersad–Shallit Problem 1 on shifted Fibonacci–Thue–Morse state complexity

## Original statement

    Let $t(n)$ be the parity of the number of ones in the canonical Zeckendorf representation of $n$. For each $c\in\mathbb N$, let $s(c)$ be the least number of states in a partial Fibonacci DFAO generating $(t(i+c))_{i\ge 0}$ under the input and counting conventions below.
    
    Is $s(c)=\Theta(c)$ as $c$ tends to infinity through the natural numbers? The proposed assertion is equivalent to
    $$\exists a,b\in\mathbb R_{>0}\;\exists c_0\in\mathbb N\;\forall c\in\mathbb N,\quad c\ge c_0\ \Longrightarrow\ ac\le s(c)\le bc.$$

## Source or original work

    Delaram Moradi, Narad Rampersad, and Jeffrey Shallit, Complexity of Linear Subsequences of Fibonacci-Automatic Sequences, arXiv:2603.21645v1, 23 March 2026. DOI 10.48550/arXiv.2603.21645. §4, Problem 1, printed p. 13, immediately after Theorem 14.

## Definitions and assumptions

    Take $F_0=0$, $F_1=1$, and $F_{j+2}=F_{j+1}+F_j$. Read finite binary words from the most significant digit to the least. The value of a word $w=w_0\cdots w_{\ell-1}$ is $[w]=\sum_{j=0}^{\ell-1} w_j F_{\ell+1-j}$, with $[\varepsilon]=0$. A word is valid if it has no adjacent ones. Leading zeros and the empty word are allowed.
    
    A machine has finitely many states, partial deterministic transitions, and an output in $\{0,1\}$ at each state. It has a zero self-loop at the initial state and a defined run on every valid word $w$, whose output is $t([w]+c)$. Its run is undefined on every invalid word. Count the initial state and all other reachable states. The partial transition convention omits the rejecting sink.
