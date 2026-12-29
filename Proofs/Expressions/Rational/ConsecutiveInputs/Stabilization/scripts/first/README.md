# When does the eventual gap first appear?

With nine consecutive inputs, 134 can be made from every window starting at 0 through 3001. At 3002 it becomes the smallest missing number. At 83746 it is attainable again, since dividing the middle input 83750 by four disjoint differences of 5 gives 134. This check finds the first occurrence of each gap, independently of the proof of its permanent cutoff.

Run `python3 check.py` in this directory. The script uses Python 3.8 or later and a C++17 compiler named `c++` with 128-bit integer support, such as GCC or Clang on a 64-bit platform. It builds in a temporary directory, needs no network access, and checks both integer and rational intermediates. Each input may occur at most once. The starting value is the smallest input, including zero.

| Inputs | Gap | First starting value |
|---:|---:|---:|
| 4 | 5 | 15 |
| 5 | 7 | 30 |
| 6 | 13 | 83 |
| 7 | 29 | 249 |
| 8 | 67 | 1042 |
| 9 | 134 | 3002 |

## Four to six inputs

[The C++ checker](exclude.cpp) computes both gaps at every start through the displayed value. For each nonempty subset of labels it combines every split into two subtrees, trying both orders for subtraction and division. Each expression is a leaf or has such a root split. Fractions are reduced exactly, discarding zero denominators and, in the integer pass, nonintegral results. Taking the union over subsets permits unused inputs. For raw numerator and denominator $(a,b)$ the norm $|a|+|b|$ is submultiplicative at every operation. Here it is at most $89^6$, safely within signed 64 bits.

## Seven to nine inputs

**Smaller targets.** [The Python checker](check.py) constructs every positive integer below the gap from disjoint differences $(x+j)-(x+i)=j-i$ by exact integer operations. Zero is $(x_1-x_0)-(x_3-x_2)$, with $x_i=x+i$.

**Earlier starts.** Work backwards from the gap. A demand $(S,a)$ means that producing $a$ from any subset of the remaining labels $S$ suffices. If a disjoint group of labels supplies a positive constant $b$, remove that group and demand any positive integer among

```math
a+b,\quad |a-b|,\quad ab,\quad a/b,\quad b/a.
```

Each choice can be combined with $b$ to recover $a$ by a legal integer operation. A remaining leaf $x+i$ supplies $a$ at $x=a-i$. This covers all earlier starts except 19 at width eight and two at width nine. The script checks those 21 expressions directly in postfix notation, with digit $i$ denoting $x+i$. It requires that the resulting set of starts be exactly the full interval from zero to one before the displayed start. These integer witnesses also work with fractions.

**Exclusion at the displayed start.** Suppose a rational expression gives the target. Take magnitudes and remove any zero child of a nonzero result, keeping the other child. Attach the target as another leaf at the root. Now every edge value is positive and each internal vertex has three values, one equal to the sum or product of the other two. Knowing any two gives the same five possible magnitudes as above, now allowing fractions.

Either an edge bisects the leaves or a vertex divides them into three parts each smaller than half. Indeed, if no edge bisects, direct each edge toward the larger side. A sink exists and must be internal. Thus every branch needed at the cut has at most five leaves, including a possible target leaf.

The checker enumerates all such cuts of every subset containing the target. It works modulo $p=2^{61}-1$, checking primality by Lucas–Lehmer. Applying the same norm bound **after cutting the rational tree** gives at most $3011^5<p$ on each branch. Every nonzero branch numerator and denominator therefore stays nonzero modulo $p$. Keeping residues up to sign is sufficient since the operation list includes both sum and difference. Any genuine solution would survive as an equal pair across an edge or a valid sum or product at a vertex. The checker finds neither in any of the three numerical tests. This excludes integer solutions as well.

These finite checks run outside Lean.
