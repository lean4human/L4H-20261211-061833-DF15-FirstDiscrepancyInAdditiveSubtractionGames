# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First discrepancy in additive subtraction games

## Original statement

    Let $s_3,s_2,s_1$ be positive integers with $s_3<s_2<s_1$ and $s_1=s_3+s_2$, and take $S=\{s_3,s_2,s_1\}$. A heap $h$ has a discrepancy when the ordered payoff pairs $o_{\mathrm{FvF}}(h)$ and $o_{\mathrm{AvA}}(h)$ differ.
    
    Conjecture Fourteen asserts that there is a heap with a discrepancy if and only if $\frac{s_2}{s_3}$ is not an integer. In the noninteger case, let $n$ be the positive integer satisfying $n<\frac{s_2}{s_3}<n+1$. The least heap with a discrepancy is
    $$
    h=(n+2)s_2+ns_1=ns_3+(2n+2)s_2.
    $$

## Source or original work

    Anjali Bhagat, Tanmay Kulkarni, Urban Larsson, Divya Murali (2026). Tie-breaking in self interest cumulative subtraction games. arXiv preprint, second version. Section Four, page twelve, Conjecture Fourteen. The outcome function is Definition Two on pages four and five.

## Definitions and assumptions

    The heap size $h$ is a nonnegative integer. From a heap of size $h$, a legal move removes $s\in S$ with $s\le h$. The mover keeps what they remove, and the payoffs are the players' total removals when play stops.
    
    For $X\in\{\mathrm{FvF},\mathrm{AvA}\}$, write $o_X(h)$ for the ordered pair of payoffs of the player to move and the other player. If there is no legal move, set $o_X(h)=(0,0)$. A legal move $s$ with $o_X(h-s)=(a,b)$ gives the candidate pair $(s+b,a)$, since the roles exchange. In both conventions, choose a candidate with the greatest first coordinate. Among these candidates, FvF chooses the greatest second coordinate and AvA chooses the least.
