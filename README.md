# implPL
An implementation of programming languages for the purposes of proving progress, preservation,
canonical forms, inversion, and other programming language theory related results. The inspiration
for much of the code in this module comes from 15-312's SML code, but it is of course different
in being adapted to Lean 4.

## Implemented Languages
### ULC (Untyped Lambda Calculus)
This language has no proofs.

### FPS (Functions, Products, Sums)
Canonical forms are proved in theorems for each separate language form. These are
unit, arrow, product, sum, and void forms. Inversion, Progress, and Preservation are
not proved.

### PCF (Programming Computable Functions)
This only exists as a skeleton.

## MA (Modernized Algol)
This only exists as a skeleton.
