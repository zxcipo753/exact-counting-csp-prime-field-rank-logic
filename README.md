# Exact Counting Constraint Satisfaction Problems in Prime-Field Rank Logic

Qian Peng and Peiwei Wu · 8 December 2026

Peng, Qian and Wu, Peiwei (2026). *Exact Counting Constraint Satisfaction Problems in Prime-Field Rank Logic*. Version 1.0.1. [Zenodo DOI 10.5281/zenodo.24939376](https://doi.org/10.5281/zenodo.24939376).

Correspondence: qianpeng@student.unimelb.edu.au

[Read the preprint](exact-counting-csp-prime-field-rank-logic.pdf) · [LaTeX source](exact-counting-csp-prime-field-rank-logic.tex)

For a fixed finite relational template, the full binary homomorphism count on unordered inputs is definable in finitary rank logic over a set of primes exactly when the template is strongly balanced and every scalar equation characteristic pp-constructible after naming its elements belongs to that set. The empty set of characteristics gives the fixed-point logic with counting case. The same classification holds for comparison with a binary threshold.

The proof uses prescribed-characteristic decision and finite-group moments on true projections. Its dependency table identifies the external theorem statements. The upper bound eliminates weighted coordinates in actual images of the solution relation. For a pp relation that violates strong balance, uniformly indexed counting queries and interpolation recover the exact number of independent sets in a bipartite graph.

## Reproduce the finite checks

```sh
python3 -B verify.py
```

Python 3.8 or later with its standard library suffices. The script writes [verification.json](verification.json) next to its source. The checks use exhaustive enumeration on the indicated finite ranges, exact integer and rational arithmetic, and a fixed seed for the additional matrix samples. The general classification is proved in the manuscript.

## Build the paper

```sh
SOURCE_DATE_EPOCH=1796688000 tectonic --keep-logs exact-counting-csp-prime-field-rank-logic.tex
```

The release PDF was built with Tectonic 0.17.0. The source contains its bibliography and the TikZ figure. It can also be compiled with pdfLaTeX (TeX Live 2025).

## Licensing

The manuscript and documentation are licensed under CC BY 4.0. The verifier and its results are licensed under MIT. See [LICENSE](LICENSE).
