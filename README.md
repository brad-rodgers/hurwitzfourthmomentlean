# The fourth moment of the Hurwitz zeta function: a Lean formalization

This repository is a Lean 4 / Mathlib formalization of Theorem 1 of

> W. Heap, B. Rodgers, A. Sahay, *Dirichlet polynomial arguments for the fourth moment of Hurwitz
> zeta* (forthcoming).

**Theorem 1.** For `α` a fixed irrational number with finite irrationality exponent,

$$\frac1T\int_T^{2T} |\zeta(\tfrac12+it,\alpha)|^4\,dt \sim 2(\log T)^2 ,\qquad \zeta(s,\alpha)=\sum_{n\ge0}(n+\alpha)^{-s}.$$

## What is proved

The result is **conditional on one cited theorem**: Shiu's Brun–Titchmarsh bound for multiplicative
functions, applied to the divisor function in short arithmetic progressions:

> P. Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, J. reine angew. Math. **313**
> (1980), 161–170.

In Lean, this bound is the proposition `HRS.ShiuTau`.  It is an explicit **hypothesis** of the main
theorem, not an `axiom` and not a `sorry`:

```lean
theorem HRS.theorem1 (hShiu : HRS.ShiuTau) : HRS.Theorem1
```

The proof uses only Lean's three standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
Every other ingredient of the paper is proved here from Mathlib:

* Vaughan's lemma, and the paper's Lemmas 3, 4, 7 and 8;
* the approximate functional equation (Theorem 5);
* Propositions 9, 10 and 11.

## What you need to trust: `Challenge.lean`

[`Challenge.lean`](Challenge.lean) imports only Mathlib and is about 90 lines long.  It contains:

* the definitions used in the statements (`tau`, `ShiuTau`, `IrrExp`, `Theorem1`,
  `Theorem1UnitInterval`);
* three theorem statements, each with `sorry`:
  * `theorem1`: `ShiuTau → Theorem1`, the paper's statement for every `α > 0`;
  * `theorem1_unit_interval`: the same for `α ∈ (0,1)`, written with Mathlib's `hurwitzZeta`;
  * `paperZeta_exists`: the function `Z` in `Theorem1` exists, so the main theorem is not vacuous.

[`Solution.lean`](Solution.lean) proves these three statements by importing the rest of the
development.  The [comparator](https://github.com/leanprover/comparator) checks three things:
`Solution` proves exactly the statements in `Challenge`, with identical definitions; it uses only
the permitted axioms; and the Lean kernel accepts it.  So to accept the result you need to check
only that `Challenge.lean` says what it should.  The roughly 150 other files do not need to be read.

Notes on the statement (more detail in the docstring of `Challenge.lean`):

* **`ζ(s,α)` is not given by a definition.**  Mathlib's `hurwitzZeta` is 1-periodic in `α`, so it
  equals the paper's `ζ(s,α)` only for `0 < α < 1`.  `Theorem1` instead quantifies over every
  `Z : ℂ → ℂ` that is holomorphic on `ℂ ∖ {1}` and equals `∑_{n≥0}(n+α)^{-s}` for `Re s > 1`.  By
  the identity theorem this `Z` is unique.
* **The irrationality exponent.**  "Finite irrationality exponent" is expressed as
  `IrrExp α mu`, i.e. `|α − p/q| ≥ c q^{−mu}` for all `p/q`.  This implies that `α` is
  irrational.  The paper's `α` is implicitly positive, and the formal statement assumes `α > 0`.
* **The form of the assumption.**  `ShiuTau` gives the bound `∑ τ(un+v) ≪ (y/u) log x` for
  `x − y < un + v ≤ x`.  It follows from Shiu's theorem with `f = τ`, using
  `exp(∑_{p≤x, p∤u} 2/p) ≪ (log x)²(φ(u)/u)²`.

## Checking it yourself

Requirements: [elan](https://github.com/leanprover/elan).  The toolchain is pinned in
`lean-toolchain` (Lean 4.28.0), and Mathlib is pinned to `v4.28.0` in `lake-manifest.json`.

```bash
lake exe cache get        # download prebuilt Mathlib
lake build Solution       # builds the development and the solution
```

`Solution.lean` ends with `#guard_msgs` checks, so the build **fails** unless each of its three
theorems depends on exactly `[propext, Classical.choice, Quot.sound]`.

### With the comparator

[`comparator.json`](comparator.json) is the configuration.  The standalone comparator
(github.com/leanprover/comparator) must match Lean 4.28: use commit `11443b9` plus the one-line
upstream fix `9badaf4`, which passes `--` correctly through `landrun`.  It also needs
[`landrun`](https://github.com/Zouuup/landrun) and the `lean4export` that the comparator pins.

```bash
git clone https://github.com/leanprover/comparator && cd comparator
git checkout 11443b9 && git cherry-pick -n 9badaf4
lake build lean4export comparator
```

Then, from this repository, put `landrun`, the comparator's
`.lake/packages/lean4export/.lake/build/bin` and the Lean 4.28 toolchain directory
(`$(dirname "$(elan which lake)")`) on `PATH`, and run:

```bash
lake exe cache get
systemd-run --user --pty --property=RestrictAddressFamilies=~AF_UNIX -E PATH="$PATH" \
  --working-directory "$(pwd)" -- bash -c 'lake env /path/to/comparator comparator.json'
```

A successful run ends with `Your solution is okay!`.  From Lean v4.35 the comparator is part of
Lake (`lake comparator`), and the same Challenge/Solution pair applies once the project moves to
that toolchain.

## Provenance

This code was written on the basis of the mathematical work by Heap, Rodgers and Sahay cited above, which is forthcoming in human readable form.  The repository contains only the Lean code and its build configuration.  It does not include the preprint or any written account of the proof.

## How this was produced

All files in this directory are an autoformalization (developed using a combination of Aristotle, Open Math OS, and Claude) of the authors' proof.  The correctness of the proofs is guaranteed by the Lean kernel, not by the process.  Human judgment is still needed to check that the statements in `Challenge.lean` faithfully express the paper's theorem and Shiu's theorem.
