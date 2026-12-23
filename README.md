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
| `Λ_K(N,M) ≤ N(M-N+K)/(KM) · Λ_{K-1}(N,M)`, where `Λ_K(N,M)` is the maximum. So the case `K = 2k+1` of the conjecture implies the case `K = 2k+2` | all `2 ≤ K ≤ N ≤ M`, even or odd | article, Lean |
| The maximum is `Φ(⌊K/2⌋, ⌊L/2⌋, ⌊J/2⌋)`, see below | cases (a), (b), (c) below, even or odd | article, Lean |
| This value is attained | all `K ≤ N ≤ M`, even or odd | article, Lean |
| For `K = 3, 4` only Yang's states attain the maximum | `2 < n < m` | article only, **not formalised** |

Here `L = N-K`, `J = M-N` and `Φ(a,b,c) = (a+b)!(a+c)!(b+c)! / (a! b! c! (a+b+c)!)`. For even `N` and `M` this is Yang's
value. The cases are:

- (a) one of `K`, `L`, `J` is at most 2;
- (b) one of them is 3 and the other two are not both odd;
- (c) one of them is 4 and the other two are even.

They include `K = 2` for all `N` and `M`, `K = 3` unless `N` is even and `M` is odd, and every `K` when `M = N+2`.

For `K ≥ 5` the general conjecture stays open. The first open cases are `K = 5, N = 10, M = 14` and
`K = 6, N = 12, M = 18`.

## Contents

- `paper/`: the article (`yang.pdf`, `yang.tex`).
- `lean/`: a standalone Lean 4 project. The statements are in `YangRDM/Defs.lean` (definitions, Mathlib only),
  `YangRDM/Main.lean`, `YangRDM/Legs.lean` and `YangRDM/Audit.lean` (explicit values and axioms).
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

Other names: `four_explicit`, `two_explicit`, `three_all_explicit`, `legs_explicit`, `eigs_step`, `yang_even_of_odd`,
`attained_all`. Section 10 of the article lists the Lean names of the main statements and of the main steps.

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
