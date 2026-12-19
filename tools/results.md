# Verifying the Lean evidence

## Full check

For a fast local check, run `python3 -B tools/mathdb_check.py`. It scans the submission and its imported library files and runs regression cases for the source policy. MathDB performs its own checks separately.

Run `bash verify.sh` at the repository root. The script verifies the SHA-256 manifest before the build and checks the image’s source label before starting Lean. The proof container uses no network. It starts with an empty project cache and uses the Mathlib objects installed in the image. The compiler checks all project modules. The runner then traces dependencies, replays selected modules and exports the evidence. The host verifies the ZIP against the same source tree.

A full pass requires a successful exit and `OVERALL RESULT: PASS (full)`. The verification scripts write build logs, run logs and a time-stamped ZIP to `results/`. Git ignores these files.

| Evidence | How to read it |
| --- | --- |
| `mathdb/` | The frozen statement, local comparison, entry point, axiom report and two additional kernel replays. A full pass requires `mathdb_local_check = true`. The remote result remains `NOT_RUN` in this local archive. |
| `summary.json` | Check `target = full`, `module_run_status = PASS`, `final_theorem_proved = true`, `differential_statement_proved = true`, `additional_checks = PASS`, and both project and dependency trace success flags. A fresh check requires `modules_from_cache = 0`. |
| `module_status.csv`, `modules.json` | Every one of the 1,957 modules must pass. The JSON records commands, object hashes and any cache reuse. |
| `axiom_audit.csv`, `audits.json` | Each of the 967 requested Lean reports must use only `propext`, `Classical.choice` and `Quot.sound`. Missing reports and unapproved axioms fail the check. |
| `plan.json`, `import_status.csv` | Source imports and their transitive closures. An imported module can contain many declarations that a particular proof never uses. |
| `project_trace.txt`, `route_comparison.csv` | Dependencies in the types and proof terms reachable from 27 roots. Counts include generated project declarations and exclude library internals. |
| `replay/`, `dependency_trace.txt` | Kernel replay for 83 local modules, the assembly and 49 selected upstream modules, followed by a second trace of `Schanuel.Affine.schanuel`. |
| `sources/`, `source-SHA256SUMS` | Local, assembly and selected upstream sources, plus the manifest of the entire repository distribution. Other upstream files are available in the corresponding checkout. |
| `SHA256SUMS` | Checksums of the evidence files in the ZIP. |

To recheck the archive without rerunning Lean, replace the path below with the one printed by the script.

```bash
python3 -B tools/verify_results.py /path/to/results.zip --source . --target full --require-replay --require-fresh
```

The verifier compares the archive with the local source manifest, checks evidence hashes and parses the axiom reports independently. Hashes detect accidental changes. Independent mathematical verification requires rerunning the proof from trusted sources.

## What the traces establish

The following names have prefix `Schanuel.Affine.`. The path counts refer to designated dependencies. Each exclusion set is checked against the reachable declarations for that root.

| Statement | Differential result | Required paths, respectively | Route-specific exclusions |
| --- | --- | ---: | ---: |
| `via_aux` | `aux_differential` | 63 and 61 | 65 |
| `via_flat` | `flat_differential` | 53 and 51 | 53 |
| `via_terminal` | `terminal_differential` | 47 and 45 | 33 |

The auxiliary argument uses the quantitative rate and its own degree and order. The flat argument uses the selected diagram at the terminal parameters. Both use the constant dormant degree comparison. The terminal argument uses a graded profile. The direct comparisons in `diagnostics/` are size measurements and have no role in certification.

The integrated Lean proof uses OpenAI inputs. The comparison results for sheets and selected points retain their stated hypotheses. In particular, the sharp transfer requires a joint identification of local ideals. The fields `standalone_proposition71_proved` and `independent_manuscript_complete` remain false by design. They delimit the scope of the result. A full pass makes no assertion about every argument in the article.

## Failure and recovery

1. Find the first `FAIL` in `module_status.csv` and inspect the corresponding file under `logs/`. A `BLOCKED` row identifies an unbuilt dependent. If every module passed, inspect the trace and replay logs. If no archive was written, inspect the terminal output and the logs in `results/`.
2. A failed fresh full run leaves its temporary Docker volume available. Its identifier appears in the terminal and in `results/volume-*.txt`. Fix the cause first. To reuse successfully compiled upstream objects from your own run, use the exact command printed by the script, of the form `bash verify.sh --resume VOLUME_ID`.
3. A retry checks the source, dependency and object digests for reused upstream modules. Local modules and the assembly always recompile. Use one writer per volume. For a cached retry omit `--require-fresh` when checking the ZIP. The retry leaves the supplied volume in place. A successful fresh check removes its temporary volume.

For independent confirmation, run `bash verify.sh` with no arguments. A fresh check never consumes a previous project cache.

## Optional checks

- `python3 -B tools/runner.py --self-test` checks the manifest, dependency graph, expected traces and negative test cases without compiling Lean.
- The scripts `tools/check_aux.py`, `tools/check_flat.py`, `tools/check_terminal.py`, `tools/check_counts.py` and `tools/check_sections.py` check finite examples. The script `tools/table.py` prints example degree and order choices. Run them with Python 3.8 or newer and assertions enabled.
- After building the image, `SCHANUEL_TARGET=arithmetic bash 02-run.sh` checks four finite arithmetic modules and their 39 reports. Short targets cannot establish the full theorem.
