# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    OEIS A396798 Second Compositional Iterate Modulo 8

## Original statement

    Prove that for every integer $n>3$, the coefficient of $X^n$ in the second compositional iterate $A^{\circ 2}=A\circ A$ is divisible by $8$.

## Source or original work

    Paul D. Hanna, OEIS A396798 (2026), second conjecture. Dev D. Goyal’s October 2026 preprint proves this conjecture in Corollary 3.2.

## Definitions and assumptions

    Let $A\in\mathbb{Z}[[X]]$ be the zero-constant-term ordinary formal power series satisfying
    $$A=X+A^{\circ 4}\cdot A^{\circ 5}.$$
    Define $A^{\circ 0}=X$ and $A^{\circ(k+1)}=A^{\circ k}\circ A$ for $k\ge 0$. Here $\circ$ denotes formal substitution, and the dot is the ordinary product of formal power series.
