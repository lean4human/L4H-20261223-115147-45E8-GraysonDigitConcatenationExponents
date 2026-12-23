# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The first eighteen exponents and eight further examples for digit concatenation

## Original statement

    For $k\ge0$, let $S(k)$ and $P(k)$ be the sum and product of the decimal digits of $2^k$. Write $x\Vert y$ for the integer read by appending the decimal digits of $y$ to those of $x$, with $0$ written as a single digit. List in increasing order all exponents $k$ for which $S(k)\Vert P(k)$ or $P(k)\Vert S(k)$ is a power of two. Call this list $a$, starting at index $1$.
    
    The complete list through $k=387589$ is
    $$6,85,176,194,200,375,1517,1523,3042,$$
    $$5953,6043,6109,12068,12104,96251,193734,386797,387589.$$
    
    The following exponents also occur, without a claim that they are consecutive terms. $$1545477,\ 3092224,\ 3098800,\ 6188717,$$ $$6191693,\ 6199469,\ 24753865,\ 99084345.$$
    
    For each of the twenty-five listed exponents other than $6$, $2^k$ contains a zero, $P(k)=0$ and $P(k)\Vert S(k)=S(k)$.
    
    At $k=6$, $2^6=64$, $S(6)=10$ and $P(6)=24$, giving $10\Vert24=1024=2^{10}$. At $k=85$, $2^{85}=38685626227668133590597632$, $S(85)=128$ and $P(85)=0$. Thus $0\Vert128$ is read as $0128=128=2^7$.

## Source or original work

    Dean Grayson introduced A402181. Jason Yuen supplied terms thirteen through fifteen. Michael S. Branicky supplied terms sixteen through eighteen and eight additional examples from A095412.

## Definitions and assumptions

    Use nonnegative integer exponents, including zero. Write each number in ordinary decimal notation before joining. Zero occupies one position. Read the result as an integer, ignoring any leading zero.
