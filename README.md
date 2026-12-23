# Yang's conjecture for three- and four-particle reduced density matrices

Damian Gallardo Loya. Preprint, version 1.0, 22 December 2026: **[PDF](paper/yang.pdf)**.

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

For `K ≥ 5` the general conjecture stays open.

## Other recent work

Four works from 17 to 20 December 2026 also contain exact values for `K ≥ 3`. We have not verified them, and the proofs
here do not use them.

- [Nie](https://github.com/GhoulRabbit/yang-pairing-fixed-order/tree/v1.0): every fixed `K`, all parities, when `N-K` and
  `M-N` are larger than a constant that depends on `K` and is not explicit. Also the maximisers in that range.
- [Zhang and Cui](https://github.com/DelicateNorman/pc-90157/tree/bc4d9fa602a7c002111dcf5a1102b37c52a7b442): even `K` with
  `N ≤ 32`, with uniqueness.
- [Kuprel](https://isitsolved.com/journal/3ac6808bdc6e): all `K` if `M ≤ 14`, `N ≤ 8` or `M = N+2`, in Lean. The same files
  prove the inequality between `Λ_K` and `Λ_{K-1}` of the table above, for all parities.
- [Titov](https://github.com/OpenRSI-Foundation/physics-commons/issues/4248): `K = 3` if `(n-1)(m-n+1)/(m-1) ≥ 3+√2`.

The result for `K = 3` here has no restriction on the size. It includes cases that none of the explicit results above
covers, for example `N = 10` with `M ≥ 16`, and `M = N+4` or `M = N+6` with `M ≥ 16`. The result for `K = 4` also follows
if one combines Zhang and Cui, Titov, the inequality and the symmetry between `K`, `N-K` and `M-N`.

## Contents

- `paper/`: the article (`yang.pdf`, `yang.tex`).
- `lean/`: a standalone Lean 4 project. The statements are in `YangRDM/Defs.lean` (definitions, Mathlib only),
  `YangRDM/Main.lean`, `YangRDM/Legs.lean` and `YangRDM/Audit.lean` (explicit values and axioms).
- `checks/`: exact algebra checks and a numerical search that does not use the proof.
- `trace/`: redacted log of the AI session in which the results were found, with the original times.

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

The proofs, the Lean formalisation, the scripts and the text were
produced with AI systems under the direction of the author: Claude Opus 5.6 (Anthropic) and
GPT-6.3 Astra (OpenAI). The arguments were cross-checked by AI systems. They have not been
refereed by a human expert. The statements marked "Lean" are checked by the Lean kernel. The uniqueness theorem is not.

## Licence

Text: CC BY 4.0 (`LICENSE-CONTENT.md`). Code: MIT (`LICENSE`).
