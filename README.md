# Exact Counting Constraint Satisfaction Problems in Prime-Field Rank Logic

Qian Peng and Peiwei Wu · 7 December 2026

Correspondence: qianpeng@student.unimelb.edu.au

[Read the preprint](exact-counting-csp-prime-field-rank-logic.pdf) · [LaTeX source](exact-counting-csp-prime-field-rank-logic.tex)

For a fixed finite relational template, the full binary homomorphism count on unordered inputs is definable in finitary rank logic over a set of primes exactly when the template is strongly balanced and every scalar equation characteristic pp-constructible after naming its elements belongs to that set. The empty set of characteristics gives the fixed-point logic with counting case. The same classification holds for comparison with a binary threshold.

The proof uses prescribed-characteristic decision and finite-group moments on true projections. Its dependency table identifies the external theorem statements. The upper bound eliminates weighted coordinates in actual images of the solution relation. The lower bound interprets independent-set counting from a pp relation that violates strong balance.

## Reproduce the finite checks

```sh
python3 -B verify.py
```

Python 3.8 or later with its standard library suffices. The script writes [verification.json](verification.json) next to its source. The checks use exhaustive enumeration on the indicated finite ranges, exact integer and rational arithmetic, and a fixed seed for the additional matrix samples. The general classification is proved in the manuscript.

## Build the paper

```sh
SOURCE_DATE_EPOCH=1796601600 tectonic --keep-logs exact-counting-csp-prime-field-rank-logic.tex
```

The release PDF was built with Tectonic 0.17.0. The source contains its bibliography and the TikZ figure.

## Licensing

The manuscript and documentation are licensed under CC BY 4.0. The verifier and its results are licensed under MIT. See [LICENSE](LICENSE).
