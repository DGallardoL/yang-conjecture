import YangRDM.TwoAll

/-!
# Yang's conjecture for `K = 3` and `K = 4`

`N = 2 n` fermions in `M = 2 m` orbitals. All definitions are in `Defs.lean`.

* `yang_three`, `yang_four`: Yang's value is the greatest eigenvalue that a `K`-particle reduced
  density matrix can have, for `K = 3` and `K = 4` (`yang_two` is the classical case `K = 2`).
* `two_all` (in `TwoAll.lean`): the greatest eigenvalue for `K = 2` and all `N`, `M`, even or odd.
* `yang_attained`: for every `K ≤ N`, Yang's value is an eigenvalue of `γ^(K)` for some state.
* `eigs_step`: an upper bound in degree `K` gives one in degree `K + 1`, for all `K`, `N`, `M` of any parity.
* `yang_even_of_odd`: for every `k`, the conjecture for `K = 2 k + 1` implies the conjecture for
  `K = 2 k + 2`, with the same `n` and `m`.
* `yang_swap`: the conjecture for `K` implies the conjecture for `N - K`, with the same `N` and `M`.
* `yang_even_cases`: for even `K` the conjecture holds whenever one of `K`, `N - K`, `M - N` is at most `4`.
* `yang_odd_cases`: for odd `K` the conjecture holds whenever `K ≤ 3`, or `N - K ≤ 3`, or `M - N ≤ 2`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem yang_even (k n m : ℕ) : yang (2 * k) n m = yangE k n m := by
  unfold yang yangE
  rw [ite_eq_left (even_two_mul k), Nat.mul_div_cancel_left k two_pos]

theorem yang_odd (k n m : ℕ) : yang (2 * k + 1) n m = yangO k n m := by
  unfold yang yangO
  have h1 : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [ite_eq_right h1, h2]

/-! ### the normalisation is the one of the conjecture -/

theorem count_mon : ∀ {K : ℕ} (t : Fin K → ι), Function.Injective t → ∀ (f : Fk ι) (S : Finset ι),
    (star (mon ann t) * mon ann t) f S = if univ.image t ⊆ S then f S else 0 := by
  intro K
  induction K with
  | zero => intro t _ f S; simp [mon_zero]
  | succ K ih =>
    intro t ht f S
    have hi : Function.Injective (Fin.init t) := fun p q hpq => Fin.castSucc_injective K (ht hpq)
    have e1 : mon ann t = mon (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) (Fin.init t) * ann (t (Fin.last K)) := by
      conv_lhs => rw [← Fin.snoc_init_self t]
      exact mon_snoc _ _
    have hmem : t (Fin.last K) ∉ univ.image (Fin.init t) := by
      intro h
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact (Fin.castSucc_lt_last j).ne (ht hj)
    have himg : univ.image t = insert (t (Fin.last K)) (univ.image (Fin.init t)) := by
      ext p
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨j, rfl⟩
        refine Fin.lastCases ?_ (fun j => ?_) j
        · exact Or.inl rfl
        · exact Or.inr ⟨j, rfl⟩
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨_, rfl⟩
        · exact ⟨j.castSucc, rfl⟩
    set i := t (Fin.last K)
    have e2 : (star (mon ann t) * mon ann t) f S
        = (star (ann i : Fk ι →ₗ[ℂ] Fk ι)) ((star (mon ann (Fin.init t)) * mon ann (Fin.init t)) (ann i f)) S := by
      rw [e1, star_mul]; rfl
    rw [e2, star_ann, cre_apply, himg]
    simp only [Finset.insert_subset_iff]
    by_cases hS : i ∈ S
    · rw [ite_eq_left hS, ih _ hi, ann_apply, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase hS]
      have h2 : univ.image (Fin.init t) ⊆ S.erase i ↔ univ.image (Fin.init t) ⊆ S := by
        rw [Finset.subset_erase]; exact ⟨fun h => h.1, fun h => ⟨h, hmem⟩⟩
      by_cases h3 : univ.image (Fin.init t) ⊆ S
      · rw [ite_eq_left (h2.mpr h3), ite_eq_left ⟨hS, h3⟩, ← mul_assoc, sg_mul_self, one_mul]
      · rw [ite_eq_right (fun h => h3 (h2.mp h)), ite_eq_right (fun h => h3 h.2), mul_zero]
    · rw [ite_eq_right hS, ite_eq_right (fun h => hS h.1)]

/-- The trace of `rdm K ρ` is the binomial coefficient `N choose K`. -/
theorem rdm_trace {K N : ℕ} {ρ : Fk ι →ₗ[ℂ] Fk ι} (hρ : IsState N ρ) :
    (rdm K ρ).trace = (N.choose K : ℂ) := by
  let W : Fk ι →ₗ[ℂ] Fk ι := ∑ I : Sl ι K, star (annI I) * annI I
  have h1 : (rdm K ρ).trace = LinearMap.trace ℂ (Fk ι) (ρ * W) := by
    simp only [Matrix.trace, Matrix.diag_apply, rdm, W, Finset.mul_sum, map_sum, LinearMap.star_eq_adjoint]
    rfl
  have h2 : W * ρ = (N.choose K : ℂ) • ρ := by
    ext f S
    have e1 : (W * ρ) f S = ∑ I : Sl ι K, if I.1 ⊆ S then (ρ f) S else 0 := by
      simp only [W, mul_apply_eq_comp, LinearMap.sum_apply]
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun I _ => ?_
      have := count_mon (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2).injective (ρ f) S
      rw [Finset.image_orderEmbOfFin_univ] at this
      exact this
    rw [e1, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
    by_cases hS : S.card = N
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [← hS, ← Finset.card_powersetCard K S]
      refine Finset.card_bij (fun I _ => I.1) ?_ ?_ ?_
      · intro I hI
        exact Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hI).2, I.2⟩
      · intro I _ J _ h; exact Subtype.ext h
      · intro I hI
        have := Finset.mem_powersetCard.mp hI
        exact ⟨⟨I, this.2⟩, by simp [this.1], rfl⟩
    · rw [hρ.particles f S hS]; simp
  rw [h1, LinearMap.trace_mul_comm, h2, map_smul, hρ.trace_one, smul_eq_mul, mul_one]

/-! ### the theorems -/

/-- **Yang's states attain Yang's value, for every `K ≤ N`.** -/
theorem yang_attained {K n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hK : K ≤ 2 * n) (hnm : n ≤ m) :
    yang K n m ∈ eigs ι K (2 * n) := by
  rcases Nat.even_or_odd' K with ⟨k, rfl | rfl⟩
  · rw [yang_even]; exact attained_even hcard (by omega) hnm
  · rw [yang_odd]; exact attained_odd hcard (by omega) hnm

/-- Yang's theorem, `K = 2`: the greatest eigenvalue is `n (m - n + 1) / m`. -/
theorem yang_two {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 1 ≤ n) (hnm : n ≤ m) :
    IsGreatest (eigs ι 2 (2 * n)) (yang 2 n m) := by
  refine ⟨yang_attained hcard (by omega) hnm, fun l hl => ?_⟩
  have hb := yang_bd_two (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann hcard hn hnm
  rw [show yang 2 n m = yangE 1 n m from yang_even 1 n m]
  exact eig_le (yangE_nonneg _ _ _) (by push_cast; exact hb) hl

/-- **Yang's conjecture for `K = 3`**: the greatest eigenvalue is `(n - 1) (m - n + 1) / (m - 1)`. -/
theorem yang_three {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsGreatest (eigs ι 3 (2 * n)) (yang 3 n m) := by
  refine ⟨yang_attained hcard (by omega) hnm, fun l hl => ?_⟩
  have hb := yang_bd_three (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann vac_ann hcard (by omega) hnm
  rw [show yang 3 n m = yangO 1 n m from yang_odd 1 n m]
  exact eig_le (yangO_nonneg _ _ _) (by push_cast; exact hb) hl

/-- **Yang's conjecture for `K = 4`**: the greatest eigenvalue is
`C(n, 2) C(m - n + 2, 2) / C(m, 2)`. -/
theorem yang_four {n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hn : 2 ≤ n) (hnm : n ≤ m) :
    IsGreatest (eigs ι 4 (2 * n)) (yang 4 n m) := by
  refine ⟨yang_attained hcard (by omega) hnm, fun l hl => ?_⟩
  have hb := yang_bd_four (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann vac_ann hcard (by omega) hnm (by omega)
  rw [show yang 4 n m = yangE 2 n m from yang_even 2 n m]
  exact eig_le (yangE_nonneg _ _ _) (by push_cast; exact hb) hl

/-- **Every even case of the conjecture follows from the preceding odd case**, with the same number
of particles and orbitals. -/
theorem yang_even_of_odd {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hk : 2 * k + 1 ≤ 2 * n) (hnm : n ≤ m)
    (h : IsGreatest (eigs ι (2 * k + 1) (2 * n)) (yang (2 * k + 1) n m)) :
    IsGreatest (eigs ι (2 * k + 2) (2 * n)) (yang (2 * k + 2) n m) := by
  refine ⟨yang_attained hcard (by omega) hnm, fun l hl => ?_⟩
  rw [yang_odd] at h
  have h1 : BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) (2 * k + 1) (2 * n : ℕ) (yangO k n m) :=
    bdN_of_eigs (yangO_nonneg _ _ _) fun l hl => h.2 hl
  have hkn : k + 1 ≤ n := by omega
  have h2 := even_of_odd (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann hcard (show 1 ≤ n by omega) hnm
    (hkn.trans hnm) (by push_cast at h1; exact h1)
  rw [show yang (2 * k + 2) n m = yangE (k + 1) n m from yang_even (k + 1) n m]
  exact eig_le (yangE_nonneg _ _ _) (by push_cast; exact h2) hl

/-- **Consecutive degrees, for all `K`, `N`, `M` of any parity**: if every eigenvalue of every `K`-particle
matrix is at most `C`, then every eigenvalue of every `(K+1)`-particle matrix is at most
`C * N (M - N + K + 1) / ((K + 1) M)`. -/
theorem eigs_step {K N : ℕ} {C : ℝ} (hC : 0 ≤ C) (hM : 0 < Fintype.card ι) (hN : N ≤ Fintype.card ι)
    (h : ∀ l ∈ eigs ι K N, l ≤ C) : ∀ l ∈ eigs ι (K + 1) N,
      l ≤ C * (N * ((Fintype.card ι : ℝ) - N + (K + 1)) / ((K + 1) * Fintype.card ι)) := by
  intro l hl
  have hN' : (N : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hK : (0 : ℝ) ≤ K := K.cast_nonneg
  have h1 := lift_gen (a := (ann : ι → (Fk ι →ₗ[ℂ] Fk ι))) car_ann hC (bdN_of_eigs hC h) N.cast_nonneg hM
    (by linarith)
  refine eig_le ?_ h1 hl
  have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - N + (K + 1) := by linarith
  positivity

/-! ### symmetric families -/

/-- `C(k+j,k) C(d+k,k) / C(k+j+d,k) = C(k+j,j) C(d+j,j) / C(k+j+d,j)`: both sides are
`(k+j)! (d+k)! (d+j)! / (k! j! d! (k+j+d)!)`. -/
theorem sym_value (k j d : ℕ) :
    ((k + j).choose k : ℝ) * ((d + k).choose k : ℝ) / ((k + j + d).choose k : ℝ)
      = ((k + j).choose j : ℝ) * ((d + j).choose j : ℝ) / ((k + j + d).choose j : ℝ) := by
  have f : ∀ x : ℕ, (x.factorial : ℝ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
  rw [Nat.cast_choose ℝ (show k ≤ k + j by omega), Nat.cast_choose ℝ (show k ≤ d + k by omega),
    Nat.cast_choose ℝ (show k ≤ k + j + d by omega), Nat.cast_choose ℝ (show j ≤ k + j by omega),
    Nat.cast_choose ℝ (show j ≤ d + j by omega), Nat.cast_choose ℝ (show j ≤ k + j + d by omega),
    show k + j - k = j by omega, show d + k - k = d by omega, show k + j + d - k = d + j by omega,
    show k + j - j = k by omega, show d + j - j = d by omega, show k + j + d - j = d + k by omega]
  have h1 := f k; have h2 := f j; have h3 := f d; have h4 := f (k + j); have h5 := f (d + k)
  have h6 := f (d + j); have h7 := f (k + j + d)
  field_simp

theorem yang_symm {K n m : ℕ} (hK : K ≤ 2 * n) (hnm : n ≤ m) : yang (2 * n - K) n m = yang K n m := by
  rcases Nat.even_or_odd' K with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = k + j + d := ⟨m - (k + j), by omega⟩
    rw [show 2 * (k + j) - 2 * k = 2 * j by omega, yang_even, yang_even, yangE, yangE,
      show k + j + d - (k + j) = d by omega]
    exact (sym_value k j d).symm
  · obtain ⟨j, rfl⟩ : ∃ j, n = k + j + 1 := ⟨n - k - 1, by omega⟩
    obtain ⟨d, rfl⟩ : ∃ d, m = k + j + d + 1 := ⟨m - (k + j + 1), by omega⟩
    rw [show 2 * (k + j + 1) - (2 * k + 1) = 2 * j + 1 by omega, yang_odd, yang_odd, yangO, yangO,
      show k + j + d + 1 - (k + j + 1) = d by omega, show k + j + 1 - 1 = k + j by omega,
      show k + j + d + 1 - 1 = k + j + d by omega]
    exact (sym_value k j d).symm

theorem yang_nonneg (K n m : ℕ) : 0 ≤ yang K n m := by unfold yang; split_ifs <;> positivity

/-- **Exchange symmetry**: the conjecture for `K` implies the conjecture for `N - K`. -/
theorem yang_swap {K n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hK : K ≤ 2 * n) (hnm : n ≤ m)
    (h : IsGreatest (eigs ι K (2 * n)) (yang K n m)) :
    IsGreatest (eigs ι (2 * n - K) (2 * n)) (yang (2 * n - K) n m) := by
  refine ⟨yang_attained hcard (by omega) hnm, fun l hl => ?_⟩
  rw [yang_symm hK hnm]
  have h1 : BdN (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) K (2 * n : ℕ) (yang K n m) :=
    bdN_of_eigs (yang_nonneg _ _ _) fun l hl => h.2 hl
  have e : K + (2 * n - K) = 2 * n := by omega
  have h2 := BdN.swap (L := 2 * n - K) car_ann vac_ann (yang_nonneg _ _ _) (by rw [e]; exact h1)
  rw [e] at h2
  exact eig_le (yang_nonneg _ _ _) h2 hl

/-- a `K`-body bound for the dual family (`J` holes play the role of `K`) -/
theorem greatest_of_holes {K J n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hK : K ≤ 2 * n) (hJ : 2 * n + J = 2 * m)
    (hb : BdN (fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) J ((J + K : ℕ) : ℝ) (yang K n m)) :
    IsGreatest (eigs ι K (2 * n)) (yang K n m) := by
  refine ⟨yang_attained hcard hK (by omega), fun l hl => ?_⟩
  have h2 := BdN.holes car_ann (yang_nonneg _ _ _) (BdN.swap (car_dual car_ann) vac_dual (yang_nonneg _ _ _) hb)
  have e : (Fintype.card ι : ℝ) - ((J + K : ℕ) : ℝ) + K = ((2 * n : ℕ) : ℝ) := by
    have : ((2 * n + J : ℕ) : ℝ) = ((2 * m : ℕ) : ℝ) := by rw [hJ]
    rw [hcard, ← this]; push_cast; ring
  rw [e] at h2
  exact eig_le (yang_nonneg _ _ _) h2 hl

/-- **Even `K`**: the conjecture holds whenever one of `K = 2 k`, `N - K`, `M - N` is at most `4`. -/
theorem yang_even_cases {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hkn : k ≤ n) (hnm : n ≤ m)
    (h : k ≤ 2 ∨ n ≤ k + 2 ∨ m ≤ n + 2) : IsGreatest (eigs ι (2 * k) (2 * n)) (yang (2 * k) n m) := by
  -- the case `k ≤ 2` for an arbitrary family with a vacuum
  have base : ∀ (a : ι → (Fk ι →ₗ[ℂ] Fk ι)) (Ω : Fk ι), CAR a → Vac a Ω → ∀ j p : ℕ, j ≤ 2 → j ≤ p → p ≤ m →
      BdN a (2 * j) ((2 * p : ℕ) : ℝ) (yang (2 * j) p m) := by
    intro a Ω ha hΩ j p hj hjp hpm
    rw [yang_even]
    interval_cases j
    · have : yangE 0 p m = 1 := by simp [yangE]
      rw [this]; exact bdN_zero
    · push_cast; exact yang_bd_two ha hcard hjp hpm
    · push_cast; exact yang_bd_four ha hΩ hcard (by omega) hpm (by omega)
  have direct : ∀ j p : ℕ, j ≤ 2 → j ≤ p → p ≤ m → IsGreatest (eigs ι (2 * j) (2 * p)) (yang (2 * j) p m) :=
    fun j p hj hjp hpm => ⟨yang_attained hcard (by omega) hpm, fun l hl =>
      eig_le (yang_nonneg _ _ _) (base _ _ car_ann vac_ann j p hj hjp hpm) hl⟩
  rcases h with h | h | h
  · exact direct k n h hkn hnm
  · have h1 := yang_swap hcard (by omega) hnm (direct (n - k) n (by omega) (by omega) hnm)
    rwa [show 2 * n - 2 * (n - k) = 2 * k by omega] at h1
  · obtain ⟨j, rfl⟩ : ∃ j, m = n + j := ⟨m - n, by omega⟩
    have h1 := base _ _ (car_dual car_ann) vac_dual j (j + k) (by omega) (by omega) (by omega)
    refine greatest_of_holes (J := 2 * j) hcard (by omega) (by ring) ?_
    have e1 : yang (2 * j) (j + k) (n + j) = yang (2 * k) n (n + j) := by
      obtain ⟨i, rfl⟩ : ∃ i, n = k + i := ⟨n - k, by omega⟩
      rw [yang_even, yang_even, yangE, yangE, show k + i + j - (j + k) + j = i + j by omega,
        show k + i + j - (k + i) + k = j + k by omega]
      have h2 := sym_value k i j
      have h3 := sym_value j k i
      have c1 : (j + k).choose j = (j + k).choose k := by
        rw [← Nat.choose_symm_of_eq_add (show j + k = k + j by ring)]
      rw [show k + i + j = j + k + i by ring] at h2 ⊢
      have c2 : (k + i).choose k = (i + k).choose k := by rw [add_comm]
      rw [h3, c2]
      rw [mul_comm]
    rw [e1, show 2 * (j + k) = 2 * j + 2 * k by ring] at h1
    exact h1

/-- **Two holes**: for `M = N + 2` the conjecture holds for every `K ≤ N`, even or odd. -/
theorem yang_two_holes {K n : ℕ} (hcard : Fintype.card ι = 2 * (n + 1)) (hK : K ≤ 2 * n) :
    IsGreatest (eigs ι K (2 * n)) (yang K n (n + 1)) := by
  refine greatest_of_holes (J := 2) hcard hK (by ring) ?_
  have h1 := bdN_two_all (Fintype.card ι) (a := fun i => star (ann i : Fk ι →ₗ[ℂ] Fk ι)) (car_dual car_ann) rfl
    K (2 * n - K) (by omega)
  have e : yang K n (n + 1) = fF 1 (K / 2) ((2 * n - K) / 2) := by
    rcases Nat.even_or_odd' K with ⟨k, rfl | rfl⟩
    · rw [yang_even, fF_yangE (by omega) (by omega), fF_swap13, fF_swap23, show n + 1 - n = 1 by omega,
        show 2 * k / 2 = k by omega, show (2 * n - 2 * k) / 2 = n - k by omega]
    · rw [yang_odd, fF_yangO (by omega) (by omega), fF_swap13, fF_swap23, show n + 1 - n = 1 by omega,
        show (2 * k + 1) / 2 = k by omega, show (2 * n - (2 * k + 1)) / 2 = n - 1 - k by omega]
  rw [e]; exact h1

/-- **Odd `K = 2 k + 1`**: the conjecture holds whenever `K ≤ 3`, or `N - K ≤ 3`, or `M - N ≤ 2`. -/
theorem yang_odd_cases {k n m : ℕ} (hcard : Fintype.card ι = 2 * m) (hkn : k + 1 ≤ n) (hnm : n ≤ m)
    (h : k ≤ 1 ∨ n ≤ k + 2 ∨ m ≤ n + 1) : IsGreatest (eigs ι (2 * k + 1) (2 * n)) (yang (2 * k + 1) n m) := by
  have direct : ∀ j p : ℕ, j ≤ 1 → j + 1 ≤ p → p ≤ m →
      IsGreatest (eigs ι (2 * j + 1) (2 * p)) (yang (2 * j + 1) p m) := by
    intro j p hj hjp hpm
    refine ⟨yang_attained hcard (by omega) hpm, fun l hl => eig_le (yang_nonneg _ _ _) ?_ hl⟩
    rw [yang_odd]
    interval_cases j
    · have : yangO 0 p m = 1 := by simp [yangO]
      rw [this]; exact bdN_one car_ann
    · push_cast; exact yang_bd_three car_ann vac_ann hcard (by omega) hpm
  rcases h with h | h | h
  · exact direct k n h hkn hnm
  · have h1 := yang_swap hcard (by omega) hnm (direct (n - k - 1) n (by omega) (by omega) hnm)
    rwa [show 2 * n - (2 * (n - k - 1) + 1) = 2 * k + 1 by omega] at h1
  · rcases Nat.eq_or_lt_of_le hnm with h' | h'
    swap
    · obtain rfl : m = n + 1 := by omega
      exact yang_two_holes hcard (by omega)
    subst h'
    refine greatest_of_holes (J := 0) hcard (by omega) (by ring) ?_
    have e1 : yang (2 * k + 1) n n = 1 := by
      have : ((n - 1).choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
      rw [yang_odd, yangO, Nat.sub_self, Nat.zero_add, Nat.choose_self, Nat.cast_one, mul_one, div_self this]
    rw [e1]; exact bdN_zero

/-! ### explicit values -/

theorem yang_three_value {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    yang 3 n m = ((n : ℝ) - 1) * ((m : ℝ) - n + 1) / ((m : ℝ) - 1) := by
  rw [show yang 3 n m = yangO 1 n m from yang_odd 1 n m, yangO_one hn hnm, Y3]

theorem yang_four_value {n m : ℕ} (hnm : n ≤ m) :
    yang 4 n m = (n : ℝ) * (n - 1) * ((m : ℝ) - n + 1) * ((m : ℝ) - n + 2) / (2 * m * ((m : ℝ) - 1)) := by
  rw [show yang 4 n m = yangE 2 n m from yang_even 2 n m, yangE, Nat.cast_choose_two, Nat.cast_choose_two,
    Nat.cast_choose_two]
  push_cast [Nat.cast_sub hnm]
  by_cases h0 : (m : ℝ) * (m - 1) = 0
  · have : 2 * (m : ℝ) * (m - 1) = 0 := by linear_combination 2 * h0
    rw [h0, this]; simp
  · have h1 : 2 * (m : ℝ) * (m - 1) ≠ 0 := by intro h; apply h0; linear_combination h / 2
    field_simp
    ring

end YangRDM
