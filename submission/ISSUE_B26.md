# Text for the contribution form of Open Quantum Problems (entry B26)

Form: <https://github.com/jpbruneton/open_quantum_problems/issues/new?template=contribution.yml>

Before sending: write the full commit hash in the two links and complete the AI-use statement. The repository must be
public, because the form asks to confirm that the source is public.

**Title**

[B26]: Yang's conjecture proved for K = 3 and K = 4 at every even N and M (Lean 4), with a reduction of even K to odd K

**Catalogue entry**

B26

**Type of contribution**

Partial progress

**Result**

Notation of the entry: `N = 2n ≤ M = 2m`, `Tr γ^(K) = C(N,K)`.

1. **K = 3, all `2 ≤ n ≤ m`.** The largest possible eigenvalue of `γ^(3)` is exactly `(n-1)(m-n+1)/(m-1)`. This is the
   statement of the entry for `K = 3`, with equality for Yang's state.
2. **K = 4, all `2 ≤ n ≤ m`.** The largest possible eigenvalue of `γ^(4)` is exactly `n(n-1)(m-n+1)(m-n+2)/(2m(m-1))`.
   This is the statement of the entry for `K = 4`, with equality for Yang's state.
3. **Even K follows from odd K.** Let `Λ_K(N,M)` be the largest possible eigenvalue. For all `2 ≤ K ≤ N ≤ M`, even or odd,
   `Λ_K(N,M) ≤ N(M-N+K)/(KM) · Λ_{K-1}(N,M)`. The factor is exactly the ratio of Yang's values for `K = 2k+2` and
   `K = 2k+1`. So the conjecture for `K = 2k+1` implies the conjecture for `K = 2k+2`, with the same `n` and `m`.
4. **Families for every K.** For even `K` the conjecture holds if one of `K`, `N-K`, `M-N` is at most 4. For odd `K` it
   holds if `K ≤ 3`, or `N-K ≤ 3`, or `M-N ≤ 2`. In particular it holds for every `K` when `M = N+2`.
5. **A variant outside the entry: odd N or M.** For `K = 2` and all `2 ≤ N ≤ M`, even or odd, the maximum is
   `⌊N/2⌋(⌊(M-N)/2⌋+1)/(⌊N/2⌋+⌊(M-N)/2⌋)`. For `K = 3` and `3 ≤ N ≤ M`, unless `N` is even and `M` is odd, it is
   `⌊(N-1)/2⌋(⌊(M-N)/2⌋+1)/(⌊(N-1)/2⌋+⌊(M-N)/2⌋)`.
6. **Maximisers, proved by hand only.** For `K = 3, 4` and `2 < n < m`, only Yang's states attain the maximum.

Relation to the entry: items 1 and 2 are the full statement for two values of `K`. Item 3 reduces even `K` to odd `K`.
Item 4 gives special cases for every `K`. The entry stays open for general `K ≥ 5`. The first cases not covered are `K = 5, N = 10, M = 14` and
`K = 6, N = 12, M = 18`.

**Fixed link to the source**

https://github.com/DGallardoL/yang-conjecture/tree/[COMMIT]

**Lean formalization**

https://github.com/DGallardoL/yang-conjecture/tree/[COMMIT]/lean (Lean 4.37.0-rc2, Mathlib v4.37.0-rc2). Theorems: three_explicit, four_explicit (items 1, 2), eigs_step, yang_even_of_odd (item 3), yang_even_cases, yang_odd_cases, yang_two_holes (item 4), two_explicit, three_all_explicit (item 5), attained_all (lower bounds). Items 1-5 are formalised, from the definition of the reduced density matrix to the values, with the lower bounds. Item 6 is not. No sorry, no added axioms.

**Verification and reproducibility**

- Lean: `cd lean && lake exe cache get && lake build`. The build ends with "Build completed successfully". The file
  `YangRDM/Audit.lean` fails to build if a quoted theorem uses an axiom other than `propext`, `Classical.choice` and
  `Quot.sound`.
- `python3 checks/certificates.py` (sympy, a few seconds): the polynomial identities and positivity tables of the
  article. The last line is "all checks passed".
- `python3 checks/numerics.py` (numpy, about one minute): a search for larger eigenvalues in 16 small cases, which include
  the open case `K = 5, N = 10, M = 14`. The last line is "no value above Phi was found". This is evidence, not a proof.

**AI-use statement**

[TO BE CONFIRMED BY THE AUTHORS.] The proofs, the Lean formalisation, the scripts, the literature search and the text were
produced with AI systems under the direction of the authors: Claude Opus 5.6 (Anthropic) and
[NAME AND VERSION OF THE SECOND ASSISTANT]. The arguments were cross-checked by AI systems and have not been refereed by a
human expert. Items 1-5 are checked by the Lean kernel.
