# Redacted log of the AI session

This folder contains the part of the Claude Code session in which the results of this repository were found, checked in Lean and written up. Times are UTC and are the original ones. Hours that the model wrote inside its own notes are guesses. Only the field `time` is reliable.

| File | Content |
|---|---|
| `session.jsonl` | Main session, 666 events, from 2026-12-22 19:51 to 2026-12-23 03:03 |
| `helper_scalar.jsonl` | Helper session that proved the scalar inequality in Lean (`Scalar.lean`) |
| `helper_tensor.jsonl` | Helper session that proved the lemmas on antisymmetric tensors in Lean (`Tensor.lean`) |

Each line is one event with its number `n`, its `time`, its `kind`, and the input or output. To read it:

```bash
python3 show.py session.jsonl            # list of all steps
python3 show.py session.jsonl 129 131    # events 129 to 131 in full
```

## Where the main steps are

| Time | `n` | Step |
|---|---|---|
| 22 Dec 20:13 | 3 | Numerical search for counterexamples in small cases. None found |
| 20:55 | 18 | First notes. The bound for two holes, and for K = 3 on states made of complete pairs |
| 23:14 | 26 | For odd K the operator T = a(φ) satisfies T² = 0. This leads to identities at critical points and to the operator inequalities of the article |
| 23:23 | 44 | K = 3 with N and M odd, with an exact certificate |
| 23:49 | 85 | K = 3 with N = 6 and every even M |
| 23:51 to 00:25 | 89 to 119 | Linear programmes for the multipliers, then closed forms |
| 23 Dec 00:31 | 129 | Complete proof for K = 3 and all even N and M |
| 00:33 | 138 | Each step tested numerically on critical states |
| 00:51 to 01:11 | 166 to 237 | The cases of K = 3 in Lean |
| 01:06 to 01:19 | 218 to 259 | Inequality between consecutive degrees, which gives K = 4. Proof and Lean |
| 01:30 | 297 | `yang_three` and `yang_four` in Lean, stated for the reduced density matrix |
| 02:01 | 443 | K = 2 for all N and M in Lean |
| 02:14 | 511 | First version of the article |
| 02:29 to 02:52 | 580, 602 | Independent review by another AI session: instructions and report |
| 02:55 to 03:03 | 611 to 650 | Other parities for K = 3 and corrections |

The extract covers about 4.7 hours of session time, without pauses of more than 20 minutes.

## Models

- Claude Opus 5.5 until 22 December 20:56, for the first numerical search and the first notes.
- Claude Opus 5.6 from 23:14 on, at maximum effort.
- GPT-6.3 Astra worked in a separate application. Its session is not included. Its messages appear here where the contributor pasted them (field `source`), and its files where they were read. From it come the averaging argument for six particles (`n` = 154), the uniqueness of the maximisers (`n` = 171) and the inequality between consecutive degrees (`n` = 218).

## What was removed

Every removed item keeps its time, with the reason in the field `removed`, except for images, internal messages of the program and the reasoning of the model, which are not part of the export.

- Private or unrelated material: local paths, accounts, notes on other projects, and the steps of publishing the repository. Paths are replaced by names such as `<notes>` and `<lean>`.
- Text of third parties: web pages, papers and search results. The queries and addresses are kept.
- Unpublished work on other degrees K.
- Automatic summaries that the program writes when its context is full. They repeat the work shown here.

In the log the Lean files are called `Papers/Yang3/*.lean`. They were exported to `lean/YangRDM/` in this repository.
