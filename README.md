# MatroidHodge

This project provides a Wolfram Language implementation of the combinatorial Hodge theory constructions developed in [*Hodge theory for combinatorial geometries*](https://arxiv.org/pdf/1511.02888) (arXiv:1511.02888). It supplements the reference text with executable code that:

- models loopless matroids from bases or abstract rank functions;
- enumerates flats, independent sets, closures, and characteristic polynomials;
- computes the reduced characteristic polynomial coefficients via initial descending flags;
- assembles the Feichtner–Yuzvinsky Chow ring presentation and checks log-concavity certificates;
- constructs the Bergman fan: rays, cones, Minkowski weights, and α/β piecewise-linear classes;
- supports minors (restriction, deletion, contraction), truncations, and direct sums with deletion–contraction characteristic polynomial recurrences;
- evaluates top-degree intersection numbers via the degree map for monomials in the Chow ring generators;
- links the intersection products $\deg(\alpha_\mathrm{M}^{r-k}\beta_\mathrm{M}^k)$ to the reduced characteristic polynomial coefficients.

## Repository layout

- `src/MatroidHodge/MatroidHodge.wl` – main package source.
- `tests/RunTests.wls` – automated regression tests executed with `wolframscript`.
- `docs/` – auxiliary documentation assets (currently unused).
- `reference_paper/` – original LaTeX source of the reference article (ignored by version control).
- Top-level Markdown files: `FORMULAS.md`, `TEST_SUMMARY.md`, and this README.

## Getting started

1. Ensure Mathematica or the standalone `wolframscript` executable is available. On this workstation the executable lives at  
   `D:\Software\Wolfram Research\Mathematica\14.0\wolframscript.exe`.
2. Load the package in a Mathematica session:
   ```wolfram
   Get["/path/to/repo/src/MatroidHodge/MatroidHodge.wl"];
   ```
   or via `wolframscript`:
   ```bash
   "/mnt/d/Software/Wolfram Research/Mathematica/14.0/wolframscript.exe" -code 'Get["/mnt/d/ExplorerDownload/arXiv-1511.02888v2/src/MatroidHodge/MatroidHodge.wl"];'
   ```
3. Construct matroids and evaluate invariants, for example:
   ```wolfram
   bases = Subsets[Range[0, 3], {3}];
   m = MatroidFromBases[bases];
   MatroidMuSequence[m]
   ```
4. Evaluate top-degree Chow ring intersections with `MatroidChowRingDegree` and symbolic generators:
   ```wolfram
   MatroidChowRingDegree[m, MatroidChowGenerator[{0}] * MatroidChowGenerator[{0, 1}]]
   ```

## Running the automated test suite

Execute the `RunTests.wls` script using `wolframscript`:

```bash
"/mnt/d/Software/Wolfram Research/Mathematica/14.0/wolframscript.exe" -script tests/RunTests.wls
```

All tests should succeed; refer to `TEST_SUMMARY.md` for a synopsis.

## Notes

- The code targets small to medium ground sets; algorithms such as flag enumeration use combinatorial search that scales exponentially with the number of flats.
- `MatroidInitialDescendingFlags` follows the initial/descending flag definition from the paper, filtering chains by rank increments and strictly decreasing minima.
- The Chow ring presentation mirrors the Feichtner–Yuzvinsky generators and relations and is delivered as symbolic data suitable for downstream algebraic manipulation.
- `MatroidChowRingDegree` accepts monomials supplied as lists, exponent associations, or symbolic expressions built from `MatroidChowGenerator[flat]`. It returns $1$ precisely for top-degree chains forming maximal flags and $0$ otherwise, enabling quick verification of intersection numbers.
- Numerical verification routines for Poincaré duality, hard Lefschetz, and Hodge–Riemann relations are not yet available; they remain on the roadmap described below.

For additional formal statements, see the formulas collected in `FORMULAS.md`.

## Future Extensions

- Add verification routines for Poincaré duality, hard Lefschetz, and Hodge–Riemann relations (Sections 6–8) via numerical linear algebra.
- Support α/β nef cone exploration, including testing amplifier cones and convex representatives (Section 9).
- Expose intersection number evaluation using the degree map for arbitrary monomials in the Chow ring presentation.
- Automate the reduced characteristic polynomial identification with intersection products for varying matroid families.
- Encode tropical intersection operations on the Bergman fan to recover additional Minkowski weights and products.
