# Schanuel’s conjecture in Lean

**Kai Cheung** · ESG-i Research · [kai.cheung@esg-i.com](mailto:kai.cheung@esg-i.com)

This repository accompanies *Tangent Spaces and Logarithmic Jets in the Proof of Schanuel’s Conjecture*. It studies how a single terminal jet estimate can be used to deduce Schanuel’s inequality from the arithmetic and geometric results of [OpenAI](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean).

For complex numbers $z_1,\ldots,z_n$ linearly independent over $\mathbb Q$, the target is

$$
\operatorname{trdeg}_{\mathbb Q}\mathbb Q(z_1,\ldots,z_n,e^{z_1},\ldots,e^{z_n})\ge n.
$$

The differential form of the result asserts the linear independence over $\mathbb C$ of the forms $d z_i - e^{-z_i}d(e^{z_i})$ in $\Omega_{\mathbb C/\mathbb Q}$. Here $d$ is the universal derivation.

## Run the full verification

Use Linux on x86-64 with Bash, Docker, Python 3 and GNU coreutils. Run this command from the repository root.

```bash
bash verify.sh
```

The scripts invoke `sudo docker` by default. If your account has direct access to Docker, use `SCHANUEL_DOCKER=docker bash verify.sh` instead. On a memory-constrained machine set `SCHANUEL_JOBS=1`. The default is three concurrent jobs with two Lean threads per job.

The script checks the source hashes, builds the image and runs the full verification once. The image build needs network access for the toolchain, dependencies and Mathlib cache. The proof check runs with networking disabled and a fresh project cache. It includes dependency tracing, selected kernel replay and an independent check of the resulting archive. The two scripts [01-build.sh](01-build.sh) and [02-run.sh](02-run.sh) implement the same steps separately.

A successful run exits with status zero and ends with **`OVERALL RESULT: PASS (full)`**. Inspect the ZIP under `results/` for the exact sources, counts and logs associated with your run. No precomputed result is included.

| Full check | Required coverage |
| --- | ---: |
| Lean modules in the project | 1,964 |
| Axiom reports | 967 |
| Proof roots traced in compiled declarations | 27 |
| Modules selected for kernel replay | 133 |

The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [verification guide](tools/results.md) for the checks, the scope of the evidence and how to retry a failed run.

## Read the proof

Start with [Affine/Finish.lean](Affine/Finish.lean). The following declarations in the namespace `Schanuel.Affine` have the same target, `OAI.NumberTheory.Transcendence.Schanuel.Conjecture`. The second declaration in each row gives the corresponding differential result.

| Comparison | Declarations | Key step |
| --- | --- | --- |
| Auxiliary degree | `via_aux`, `aux_differential` | [Use a smaller transverse cutoff](Affine/AuxEstimate.lean) and [choose one pair at a prescribed rate](Affine/AuxEnd.lean). |
| Constant weights | `via_flat`, `flat_differential` | [Bound the missing dimension](Affine/FlatMargin.lean) and [compare constant dormant degrees](Affine/FlatEnd.lean). |
| Graded weights | `via_terminal`, `terminal_differential` | [Count the terminal codimension](Affine/TerminalCount.lean) and [compare graded profiles](Affine/Terminal.lean). |

The common [local argument](Affine/DirectLocal.lean) uses [projected residues](Affine/Trace.lean) to constrain a minimal counterexample. The [arithmetic assembly](upstream/ArithmeticAssembly.lean) supplies the measurement input. A [division map](upstream/OAI/NumberTheory/Transcendence/Schanuel/MomentPacking/Matching.lean) and a [one-sided estimate](upstream/OAI/NumberTheory/Transcendence/Schanuel/MomentPacking/Packing.lean) connect moment evaluations to the terminal jet comparison.

For the auxiliary route write $S(q,d)=\binom{q+d}{q}$. Under the slice-count hypotheses, if $e\le d$ and $S(N-1,m+e)<S(N,e)$, then the missing dimension $C$ satisfies $C\ge S(q,d-e)$. At fixed positive measurement rate $\delta$, the order $m=Md$ can be chosen with $\delta M\ge4$ independently of the ambient dimension $N$. The degree $d$ still depends on $N$. The [numerical examples](tools/table.py) illustrate that this may cost a larger degree in small dimensions.

## Scope and attribution

The project uses OpenAI results on logarithms, approximation, geometry, calibration and measurement. It supplies its own deductions of the target and excludes the upstream final proof module. A passing full check covers the integrated Lean declarations and their stated hypotheses. In particular, the formal auxiliary estimate uses a transverse slice count. The article’s direct polynomial argument, its geometric presentation and all of its applications are outside the scope of a blanket verification claim.

The [source notes](upstream/ORIGIN.md) identify the upstream commit, modifications and [Apache license](upstream/LICENSE). The [toolchain](lean-toolchain) and [download checksums](tools/downloads.sha256) pin the dependencies. ChatGPT assisted with the mathematical exploration, exposition and implementation. [Citation metadata](CITATION.cff) identifies the author of this adaptation.
