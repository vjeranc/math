# Making numbers with the four arithmetic operations

Use addition, subtraction, multiplication and division, with parentheses in any order. Fractions and negative numbers are allowed along the way. Division by zero is forbidden.

## When every input is the same

You must use **exactly** the specified number of copies. Lean proves an exact recurrence for each question. We have no general closed form in $n$.

| Problem | Example inputs | What to return | Answer |
|---|---|---|---:|
| [A258097](RepeatedOperand/CountIntegers/README.md) | 3, 3, 3 | Number of distinct nonnegative integers you can make | 9 |
| [A182002](RepeatedOperand/FirstGapWithN/README.md) | 2, 2 | Smallest positive integer you cannot make | 2 |
| [A066409](RepeatedOperand/FirstGapWithNine/README.md) | 9, 9, 9 | Smallest positive integer you cannot make | 1 |

The [shared recurrence](RepeatedOperand/README.md) splits the copies between the two sides of the last operation. With three 3s the possible nonnegative integers are $0,2,3,4,6,9,12,18,27$. Counting them gives 9. Looking for the first missing positive integer in that same list gives 1.

## When the inputs are consecutive

You may use **any subset**, each input at most once. Return the smallest nonnegative integer you cannot make. For each of the following rows, the answer stays the same if you increase every example input by the same nonnegative integer.

| Problem | Example inputs | Answer |
|---|---|---:|
| [A143190](ConsecutiveInputs/FourInputs/README.md) | 15 to 18 | 5 |
| [A071110](ConsecutiveInputs/FiveInputs/README.md) | 62 to 66 | 7 |
| [A060316](ConsecutiveInputs/SixInputs/README.md) | 207 to 212 | 13 |
| [A143191](ConsecutiveInputs/SevenInputs/README.md) | 1,854 to 1,860 | 29 |
| [A143192](ConsecutiveInputs/EightInputs/README.md) | 8,373 to 8,380 | 67 |
| [A143193](ConsecutiveInputs/NineInputs/README.md) | 83,747 to 83,755 | 134 |

The [worked example with five inputs](ConsecutiveInputs/README.md) explains why the first 7 occurs at 30 and the permanent run of 7s begins at 62. The [general Lean proof](ConsecutiveInputs/Stabilization/README.md) shows that the answer settles down for every fixed number of inputs. An independent polynomial calculation proves the six exact cutoffs. The formula for the cutoffs does not give the earlier terms.
