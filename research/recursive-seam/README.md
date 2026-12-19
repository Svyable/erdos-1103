# Recursive residue seam

For each square divisor modulus, the union of two legal blocks is legal exactly when their residue shadows have no opposing pair across the split. If a clean block already occupies one side of every nonzero opposite pair, the other clean block cannot introduce any residue the first block lacks.

Negative control: the singletons {1} and {17} each pass; they cannot be glued because 1 + 17 = 18 is divisible by 9. This is an all-squares test, not a truncated prime screen. The theorem does not establish that saturated blocks of the needed quantitative size exist, or give a growth rate for the original problem.

Standalone reproduction from this directory with the repository's Lean v4.35.0-rc2 toolchain (no Mathlib import):

```sh
lean -DwarningAsError=true -o ResidueSeam.olean ResidueSeam.lean
LEAN_PATH=. leanchecker ResidueSeam
```

Both commands exited zero. The five exported theorems use only propext and/or Quot.sound. The full repository and CI were not used for this replay.

## Finite cross-check

`BoundedSeam.lean` proves that when cross-block sums are positive and bounded above by `U + V`, squares above `U + V` cannot obstruct gluing. It keeps the tighter sum of the two endpoint bounds instead of twice their maximum. Equality matters: the singletons `{1}` and `{3}` look compatible with a strict cutoff, but the cross-sum is `4` and fails at `2² = U + V`. Neither this cutoff nor the residue seam supplies the infinite growth bound.

After building `ResidueSeam.olean`, replay both new theorems and the negative control with `LEAN_PATH=. lean -DwarningAsError=true -o BoundedSeam.olean BoundedSeam.lean && LEAN_PATH=. leanchecker BoundedSeam`.
