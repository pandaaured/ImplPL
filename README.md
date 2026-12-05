# implPL
An implementation of programming languages for the purposes of proving progress, preservation,
canonical forms, inversion, and other programming language theory related results. The inspiration
for much of the code in this module comes from 15-312's SML code, but it is of course different
in being adapted to Lean 4.

## Implemented Languages
+ ULC, for Untyped Lambda Calculus. No proofs for this one.
+ FPS, for Functions, Products, Sums. So named because it consists of function types, product types, and
  sum types. This language is mostly complete with a few incomplete proofs.
+ MA, for Modernized Algol. This only exists as a skeleton.
+ PCF, for Programming Computable Functions. This also only exists as a skeleton.
