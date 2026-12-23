# The first eighteen exponents and eight further examples for digit concatenation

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Concatenating the digit sum and digit product of a power of two

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A402/A402181.seq

Paper 6b2b5ae35291bc5a93a9366c / 5 / root

SHA-256: a7f78afa07f13896793796f137f7bef6f17031759e6f7de7dd84bfa2001f5934

OEIS A402181, revision fifteen, lines two through four, six and eight through ten, initial list, further examples and digit checks. Lines twenty five through twenty seven credit the tabulators

%S A402181 6,85,176,194,200,375,1517,1523,3042,5953,6043,6109,12068,12104,96251,
%T A402181 193734,386797,387589
%N A402181 Numbers k such that the decimal concatenation of the sum and product of the digits of 2^k, in either order (allowing leading zeros), is a power of 2.
%C A402181 Assuming 2^86 is the largest power of 2 without a zero digit (A007377), every term after k = 6 is a number k whose digit sum of 2^k is a power of 2 (A063565).
%C A402181 Using A095412, the following are also terms: 1545477, 3092224, 3098800, 6188717, 6191693, 6199469, 24753865, 99084345. - _Michael S. Branicky_, Nov 16 2026
%F A402181 a(n) = A095412(n+5) for n >= 2 (conjectured). - _Michael S. Branicky_, Nov 16 2026
%e A402181 For k = 6, 2^6 = 64 has digit sum 10 and digit product 24, and their concatenation is 1024 = 2^10.
%e A402181 For all other known terms (k >= 85), 2^k contains at least one 0 digit, making the digit product 0. Concatenating 0 followed by the digit sum yields a leading-zero string whose numerical value equals the digit sum itself (for example, at k = 85, 0 || 128 = 128 = 2^7).
%e A402181 85 is a term because 2^85 = 38685626227668133590597632 has digit sum 128 and digit product 0, and concatenating 0 and 128 yields 0128 = 128 = 2^7.
