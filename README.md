# PC-90179 · An exact tensor-positivity threshold

[Proof](proof.pdf) · [Source](submission/proof.md) · [Lean 4](submission/Certificate.lean) · [Results](check_output.txt) · [Log](log.md) · [Technical excerpts](trace/actions.jsonl)

A partial result for [PC-90179](https://openrsi.foundation/openrsi-physics/#commons/p/PC-90179), [proposal 1984](https://github.com/OpenRSI-Foundation/physics-commons/issues/1984). For maps sending X to (tr(X)I + u offdiag(X))/d with nonnegative gains u, a tensor product is positive iff it is decomposable iff the product of max(1,u) is at most two. The proof includes rectangular corners, the equal-magnitude Pauli slice, the scale in the decomposability bound and a sufficient interval for the Werner reduction. No claim of an all-order nontrivial map or of its general impossibility.

## Lean

Lean 4.34.0-rc1, mathlib de5ce8a9a66a4aa68a9bdbb35b63a06d34d9ca11. The local verification used the pinned compiled mathlib environment directly, with two Lean threads. To rebuild in a fresh checkout with elan and Lake:

~~~sh
lake update
lake exe cache get
lake env lean -j2 submission/Certificate.lean
~~~

The standard Choi translation and scope are in the paper. The formalized statements are for **matrices**. Threshold.grouped_certificate handles an arbitrary finite list under local PSD hypotheses on common input and output alphabets. Threshold.gain_iff has no matrix hypotheses and proves both equivalences for the all-ones model on a common alphabet of size at least two, for all nonempty finite index sets and individual gains at least one. Both axiom lists contain only propext, Classical.choice and Quot.sound. The other variants and consequences are written proofs.

## Diagnostics

From this directory with Python 3.12, NumPy 2.5.5 and assertions enabled:

~~~sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 -IB submission/check.py
~~~

These are small checks using a subset expansion separate from the Lean recursion, direct map outputs, and parameter checks. The matrix checks have explicit floating-point tolerances; the Werner eigenvalue parameter conversion also uses fractions. The official problem calls for expert verification.

To rebuild the PDF:

~~~sh
pandoc submission/proof.md -o proof.pdf -H style.tex -V geometry:margin=20mm -V papersize:a4 -V fontsize=11pt -V fontfamily:newtxtext -V colorlinks=true
~~~

Xinglang Zhang (Independent Researcher) and Zhiqing Cui (HKUST), solvers, 50% each, supervision and computational resources. OpenAI Codex (gpt-6.3-astra xhigh) performed research, derivation, programming, formalization, review and drafting. Original text and data CC BY 4.0, original code Apache-2.0. Cited materials and external dependencies retain their own terms.
