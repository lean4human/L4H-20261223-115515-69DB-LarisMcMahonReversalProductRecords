# First occurrences and the table of digit counts for reversal products

## Original statement

For a positive integer $n$, reverse the digits in its usual decimal expansion and read the result as an integer $r(n)$. Discard leading zeros in the reversal. Let $a(n)$ be the number of distinct decimal digits in $n\,r(n)$.

For every $1\le n\le10000$, $a(n)$ agrees with row $n$ of James C. McMahon’s table linked in A401895. All ten thousand values are included in the target.

The first indices where $a(n)$ equals $1,2,\ldots,10$, in this order, are $$1,4,13,17,119,147,1069,1089,10396,14979.$$ For counts from $3$ through $10$, the product at the corresponding first index contains a zero.

Among $1\le n<10^6$, exactly $1,2,3$ have $a(n)=1$.

The examples are $10\cdot1=10$, $12\cdot21=252$, $17\cdot71=1207$, $119\cdot911=108409$ and $14979\cdot97941=1467058239$. Their counts are $2,2,4,5,10$, respectively. In particular $a(10)=2$ while $a(r(10))=a(1)=1$.

## Source or original work

Tomas Laris reported the first indices, examples and finite range. James C. McMahon supplied the extended table. Results on repdigits in Open Math Agents cover the one-digit-count test beyond this range. The other counts and their first indices are separate data.

## Definitions and assumptions

Use the usual decimal expansion without padding. A zero appearing in the product counts as a digit. Multiple occurrences of a digit count once.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Distinct digits in the product of an integer and its decimal reversal

https://raw.githubusercontent.com/oeis/oeisdata/40ecb6c02197ffb0e02d362bfb872bcc77d8399b/seq/A401/A401895.seq

Paper 6b2b5350ca2843b0b3995d4b / 5 / root

SHA-256: 12018c8498ca2af8919402e460b02bd04ff60a1cc5f0eb0605f8e2c9b5f11e6f

OEIS A401895, revision twelve, lines two to six, eight to ten and fifteen to nineteen, data, least indices, finite search, linked table and examples

%S A401895 1,1,1,2,2,2,2,2,2,2,2,2,3,3,3,3,4,4,4,2,2,2,3,3,3,3,3,3,3,2,3,3,4,4,
%T A401895 3,3,4,4,4,3,3,3,4,4,4,3,4,4,3,3,3,3,3,4,4,4,4,4,3,3,3,3,3,3,4,4,4,3,
%U A401895 3,3,4,3,4,4,4,4,3,3,3,3,4,3,4,4,4,3,3,2,3,3
%N A401895 Number of distinct decimal digits in the product of n and its digit reversal.
%C A401895 The sequence counts the distinct decimal digits occurring in A061205(n). The first occurrences of the values 1 through 10 are at indices 1, 4, 13, 17, 119, 147, 1069, 1089, 10396, and 14979, respectively.
%C A401895 Every value from 2 through 10 occurs infinitely often.
%C A401895 For the values 3 through 10, the product at the first occurrence contains the digit 0, so by the formula below a(10^m*n) = a(n) for all m >= 1; for the value 2, a(10^m) = 2.
%C A401895 For 1 <= n < 10^6, a(n) = 1 only for n = 1, 2, 3. It is conjectured that these are the only such indices.
%H A401895 James C. McMahon, <a href="/A401895/b401895.txt">Table of n, a(n) for n = 1..10000</a>
%F A401895 a(n) = A043537(A061205(n)).
%F A401895 Let r(n) denote the decimal digit reversal of n.
%F A401895 For any n >= 1 and m >= 1, a(10^m*n) = a(n) if 0 occurs in n*r(n), and a(10^m*n) = a(n) + 1 otherwise.
%F A401895 If n is not divisible by 10, then a(n) = a(r(n)).
%e A401895 a(10) = 2 since 10*1 = 10 has two distinct digits, 0 and 1. Note that a(10) != a(r(10)) = a(1) = 1, so the symmetry a(n) = a(r(n)) requires that n is not divisible by 10.
%e A401895 a(12) = 2 since 12*21 = 252 has two distinct digits, 2 and 5.
%e A401895 a(17) = 4 since 17*71 = 1207 has four distinct digits.
%e A401895 a(119) = 5 since 119*911 = 108409 has five distinct digits.
%e A401895 a(14979) = 10 since 14979*97941 = 1467058239 contains all ten decimal digits.
