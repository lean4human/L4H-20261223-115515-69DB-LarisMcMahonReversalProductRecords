# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    First occurrences and the table of digit counts for reversal products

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
