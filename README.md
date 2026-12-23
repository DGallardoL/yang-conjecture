# Yang's conjecture for three- and four-particle reduced density matrices

Article, Lean 4 formalisation and check scripts for partial progress on entry
[B26](https://openquantumproblems.com/p/B26) of *Open Quantum Problems*.

Take a state of `N = 2n` fermions in `M = 2m` orbitals. Let `γ^(K)` be its `K`-particle reduced density
matrix, normalised by `Tr γ^(K) = C(N,K)`. Yang conjectured the largest eigenvalue that `γ^(K)` can have:

| `K` | conjectured maximum |
|---|---|
| `2k` | `C(n,k) C(m-n+k,k) / C(m,k)` |
| `2k+1` | `C(n-1,k) C(m-n+k,k) / C(m-1,k)` |

## Results

| Result | Range | Proof |
|---|---|---|
| `K = 3`: the maximum is `(n-1)(m-n+1)/(m-1)` | all `2 ≤ n ≤ m` | article, Lean |
| `K = 4`: the maximum is `n(n-1)(m-n+1)(m-n+2)/(2m(m-1))` | all `2 ≤ n ≤ m` | article, Lean |
| The case `K = 2k+1` implies the case `K = 2k+2` | all `k`, same `n` and `m` | article, Lean |
| Even `K`: conjecture true if one of `K`, `N-K`, `M-N` is at most 4 | | article, Lean |
| Odd `K`: conjecture true if `K ≤ 3`, `N-K ≤ 3` or `M-N ≤ 2` | includes every `K` for `M = N+2` | article, Lean |
| `K = 2`: the maximum is `⌊N/2⌋(⌊(M-N)/2⌋+1)/(⌊N/2⌋+⌊(M-N)/2⌋)` | all `2 ≤ N ≤ M`, even or odd | article, Lean |
| Yang's value is attained by Yang's state | all `K ≤ N`, with `N`, `M` even | article, Lean |
| For `K = 3, 4` only Yang's states attain the maximum | `2 < n < m` | article only, **not formalised** |

For `K ≥ 5` the general conjecture stays open. The first open cases are `K = 5, N = 10, M = 14` and
`K = 6, N = 12, M = 18`.

## Contents

- `paper/`: the article (`yang.pdf`, `yang.tex`).
- `lean/`: a standalone Lean 4 project. The statements are in `YangRDM/Defs.lean` (definitions, Mathlib only),
  `YangRDM/Main.lean` and `YangRDM/Audit.lean` (explicit values and axioms).
- `checks/`: exact algebra checks and a numerical search that does not use the proof.

## Lean

Lean `v4.37.0-rc2`, Mathlib tag `v4.37.0-rc2` (commit `0c200c9b54fe785fbaeea52be8f47c60245788bc`).

```bash
cd lean
lake exe cache get
lake build
```

The project contains no `sorry` and no added axioms. `YangRDM/Audit.lean` makes the build fail if one of the
quoted theorems depends on anything other than `propext`, `Classical.choice` and `Quot.sound`.

Main statement for `K = 3` (`three_explicit` in `YangRDM/Audit.lean`):

```lean
theorem three_explicit {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsGreatest {l : ℝ | ∃ ρ : Fk (Fin (2 * m)) →ₗ[ℂ] Fk (Fin (2 * m)), IsState (2 * n) ρ ∧
        ∃ x : Sl (Fin (2 * m)) 3 → ℂ, x ≠ 0 ∧ (rdm 3 ρ).mulVec x = (l : ℂ) • x}
      (((n : ℝ) - 1) * ((m : ℝ) - n + 1) / ((m : ℝ) - 1))
```

Other names: `four_explicit`, `two_explicit`, `yang_even_of_odd`, `yang_even_cases`, `yang_odd_cases`,
`yang_two_holes`, `yang_attained`. Section 10 of the article maps every statement to its Lean theorem.

## Checks

```bash
python3 checks/certificates.py   # needs sympy; a few seconds; ends with "all checks passed"
python3 checks/numerics.py       # needs numpy; about one minute; ends with "no value above Phi was found"
```

The first script verifies the polynomial identities and the positivity tables printed in the article. The second
maximises the eigenvalue numerically from random starting points. It is evidence, not a proof.

## Status and use of AI

[TO BE COMPLETED AND CONFIRMED BY THE AUTHORS.] The proofs, the Lean formalisation, the scripts and the text were
produced with AI systems under the direction of the authors: Claude Opus 5.6 (Anthropic) and
[NAME AND VERSION OF THE SECOND ASSISTANT]. The arguments were cross-checked by AI systems. They have not been
refereed by a human expert. The statements marked "Lean" are checked by the Lean kernel. The uniqueness theorem is not.

## Licence

Text: CC BY 4.0 (`LICENSE-CONTENT.md`). Code: MIT (`LICENSE`).
