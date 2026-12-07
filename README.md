# Primitive vector envelopes

Lean 4 formalization for the paper *Reconstructing Free Modules from Primitive Vectors in Every Rank* by Deep Bhattacharjee and Priyanka Samal.

## Results checked

| Statement in the paper | Lean theorem |
|---|---|
| Theorem A core: in rank n ≥ 3, over any commutative ring, a function additive on pairs of columns of elementary frames agrees with one additive map on every such column (Steinberg relation and frame moves, Prop. 6.3) | `GrothendieckRank.additive_extension` |
| Lemma 4.2: common-neighbour identity for products | `GrothendieckRank.diff_common_neighbour` |
| Theorem 4.3, splitting step | `GrothendieckRank.split_of_mixed` |
| Theorem 4.3, constant correction | `GrothendieckRank.split_constant` |

All four depend only on the standard axioms (`propext`, `Classical.choice`, `Quot.sound`); see `GrothendieckRank/Axioms.lean`.

## Build

```
lake exe cache get
lake build
```

Lean `v4.24.0`, Mathlib `v4.24.0`.
