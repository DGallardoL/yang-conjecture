import YangRDM.Attain

/-!
# Uniform pair states: norms and Yang's value for every `K`
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {a : ι → (H →ₗ[ℂ] H)} {b : κ ⊕ κ → (H →ₗ[ℂ] H)} {n : ℝ} {K : ℕ} {Ω : H}

/-! ### `K`-body annihilators are closed under products -/

def IsForm (a : ι → (H →ₗ[ℂ] H)) (K : ℕ) (X : H →ₗ[ℂ] H) : Prop := ∃ v : (Fin K → ι) → ℂ, opN a v = X

theorem isForm_one : IsForm a 0 (1 : H →ₗ[ℂ] H) := ⟨fun _ => 1, by rw [opN_zero, one_smul]⟩

theorem opN_add_arr (v w : (Fin K → ι) → ℂ) : opN a (fun t => v t + w t) = opN a v + opN a w := by
  simp only [opN, ← smul_add, ← Finset.sum_add_distrib, add_smul]

theorem IsForm.zero : IsForm a K (0 : H →ₗ[ℂ] H) := ⟨fun _ => 0, by simp [opN]⟩

theorem IsForm.add {X Y : H →ₗ[ℂ] H} (hX : IsForm a K X) (hY : IsForm a K Y) : IsForm a K (X + Y) := by
  obtain ⟨v, rfl⟩ := hX
  obtain ⟨w, rfl⟩ := hY
  exact ⟨fun t => v t + w t, opN_add_arr v w⟩

theorem IsForm.sum {γ : Type*} (s : Finset γ) {X : γ → (H →ₗ[ℂ] H)} (hX : ∀ p ∈ s, IsForm a K (X p)) :
    IsForm a K (∑ p ∈ s, X p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsForm.zero
  | insert p s hp ih =>
    rw [Finset.sum_insert hp]
    exact (hX p (Finset.mem_insert_self p s)).add (ih fun q hq => hX q (Finset.mem_insert_of_mem hq))

theorem IsForm.cons {X : H →ₗ[ℂ] H} (hX : IsForm a K X) (i : ι) : IsForm a (K + 1) (a i * X) := by
  obtain ⟨v, rfl⟩ := hX
  have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast K.succ_ne_zero
  refine ⟨fun t => if t 0 = i then ((K : ℂ) + 1) * v (Fin.tail t) else 0, ?_⟩
  have e : ∀ j, opN a (slice (fun t : Fin (K + 1) → ι => if t 0 = i then ((K : ℂ) + 1) * v (Fin.tail t) else 0) j)
      = if j = i then ((K : ℂ) + 1) • opN a v else 0 := by
    intro j
    split_ifs with hj
    · rw [← opN_smul_arr]; congr 1; funext t; simp [slice, hj]
    · have : slice (fun t : Fin (K + 1) → ι => if t 0 = i then ((K : ℂ) + 1) * v (Fin.tail t) else 0) j
          = fun _ => 0 := by funext t; simp [slice, hj]
      rw [this]; simp [opN]
  rw [opN_succ]
  simp only [e, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_smul_comm, smul_smul]
  rw [one_div, inv_mul_cancel₀ hK1, one_smul]

/-! ### the pair operator -/

/-- `P = ∑ p, b (inr p) b (inl p)` -/
noncomputable def pairOp (b : κ ⊕ κ → (H →ₗ[ℂ] H)) : H →ₗ[ℂ] H := ∑ p, b (Sum.inr p) * b (Sum.inl p)

theorem star_pairOp : star (pairOp b) = ∑ p, star (b (Sum.inl p)) * star (b (Sum.inr p)) := by
  simp [pairOp, star_sum, star_mul]

theorem pair_star_l (h : CAR b) (q : κ) :
    pairOp b * star (b (Sum.inl q)) = b (Sum.inr q) + star (b (Sum.inl q)) * pairOp b := by
  have e : ∀ p, b (Sum.inr p) * b (Sum.inl p) * star (b (Sum.inl q))
      = (if p = q then b (Sum.inr p) else 0) + star (b (Sum.inl q)) * (b (Sum.inr p) * b (Sum.inl p)) := by
    intro p
    rw [mul_assoc, h.swap' (Sum.inl p) (Sum.inl q), mul_sub, ← mul_assoc (b (Sum.inr p)) (star _),
      h.swap' (Sum.inr p) (Sum.inl q)]
    simp only [Sum.inl.injEq, reduceCtorEq, ite_false, zero_sub, neg_mul, sub_neg_eq_add, mul_ite, mul_one,
      mul_zero, mul_assoc]
  simp only [pairOp, Finset.sum_mul, e, Finset.sum_add_distrib, Finset.mul_sum]
  simp

theorem pair_star_r (h : CAR b) (q : κ) :
    pairOp b * star (b (Sum.inr q)) = - b (Sum.inl q) + star (b (Sum.inr q)) * pairOp b := by
  have e : ∀ p, b (Sum.inr p) * b (Sum.inl p) * star (b (Sum.inr q))
      = - (if p = q then b (Sum.inl p) else 0) + star (b (Sum.inr q)) * (b (Sum.inr p) * b (Sum.inl p)) := by
    intro p
    rw [mul_assoc, h.swap' (Sum.inl p) (Sum.inr q)]
    simp only [reduceCtorEq, ite_false, zero_sub, mul_neg]
    rw [← mul_assoc, h.swap' (Sum.inr p) (Sum.inr q), sub_mul]
    simp only [Sum.inr.injEq, ite_mul, one_mul, zero_mul, mul_assoc]
    abel
  simp only [pairOp, Finset.sum_mul, e, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_neg_distrib]
  simp

theorem pair_comm (h : CAR b) :
    pairOp b * star (pairOp b) = star (pairOp b) * pairOp b + ((Fintype.card κ : ℂ) • 1 - num b) := by
  have e : ∀ q, pairOp b * (star (b (Sum.inl q)) * star (b (Sum.inr q)))
      = star (b (Sum.inl q)) * star (b (Sum.inr q)) * pairOp b
        + (1 - (star (b (Sum.inl q)) * b (Sum.inl q) + star (b (Sum.inr q)) * b (Sum.inr q))) := by
    intro q
    rw [← mul_assoc, pair_star_l h, add_mul, mul_assoc (star _), pair_star_r h, mul_add, mul_neg,
      h.swap' (Sum.inr q) (Sum.inr q), ite_eq_left rfl, mul_assoc]
    abel
  rw [star_pairOp]
  simp only [Finset.mul_sum, Finset.sum_mul, e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  rw [num, Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]

theorem low_pairOp (h : CAR b) : Low b (pairOp b) 2 := by
  have := Low.sum (a := b) univ fun p _ => (low_a h (Sum.inr p)).mul (low_a h (Sum.inl p))
  norm_num at this
  exact this

/-- `j` pairs on top of `x` -/
noncomputable def pst (b : κ ⊕ κ → (H →ₗ[ℂ] H)) (x : H) (j : ℕ) : H := ((star (pairOp b)) ^ j) x

theorem pst_succ (x : H) (j : ℕ) : pst b x (j + 1) = (star (pairOp b)) (pst b x j) := by
  simp only [pst]; rw [pow_succ', mul_apply_eq_comp]

theorem sec_pst (h : CAR b) {x : H} (hx : Sec b 0 x) : ∀ j : ℕ, Sec b (2 * j) (pst b x j) := by
  intro j
  induction j with
  | zero => simpa [pst] using hx
  | succ j ih =>
    rw [pst_succ]
    have := ih.low (low_pairOp h).star
    have e : 2 * (j : ℝ) - -2 = 2 * ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rwa [e] at this

theorem pair_pst (h : CAR b) {x : H} (hx : Sec b 0 x) : ∀ j : ℕ,
    pairOp b (pst b x (j + 1)) = ((((j : ℝ) + 1) * ((Fintype.card κ : ℝ) - j) : ℝ) : ℂ) • pst b x j := by
  have step : ∀ j : ℕ, pairOp b (pst b x (j + 1))
      = (star (pairOp b)) (pairOp b (pst b x j)) + (((Fintype.card κ : ℝ) - 2 * j : ℝ) : ℂ) • pst b x j := by
    intro j
    have e1 := congrArg (fun Z : H →ₗ[ℂ] H => Z (pst b x j)) (pair_comm h)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self] at e1
    rw [pst_succ, e1, sec_pst h hx j, ← sub_smul]
    push_cast; rfl
  intro j
  induction j with
  | zero =>
    have h0 : pairOp b (pst b x 0) = 0 := by
      have := (sec_pst h hx 0).low (low_pairOp h)
      exact this.eq_zero (by norm_num)
    rw [step, h0, map_zero, zero_add]
    congr 2; push_cast; ring
  | succ j ih =>
    rw [step, ih, map_smul, ← pst_succ, ← add_smul]
    congr 1
    push_cast; ring

theorem norm_pst_succ (h : CAR b) {x : H} (hx : Sec b 0 x) (j : ℕ) :
    ‖pst b x (j + 1)‖ ^ 2 = (((j : ℝ) + 1) * ((Fintype.card κ : ℝ) - j)) * ‖pst b x j‖ ^ 2 := by
  have e1 : ((‖pst b x (j + 1)‖ ^ 2 : ℝ) : ℂ)
      = (((((j : ℝ) + 1) * ((Fintype.card κ : ℝ) - j)) * ‖pst b x j‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_self']
    conv_lhs => rw [pst_succ]
    rw [inner_star_left, ← pst_succ, pair_pst h hx, inner_smul_right, inner_self']
    push_cast; rfl
  exact_mod_cast e1

/-- product of the ladder coefficients -/
noncomputable def lad (D j k : ℕ) : ℝ := ((j + k).descFactorial k : ℝ) * ((D - j).descFactorial k : ℝ)

theorem lad_succ {D j k : ℕ} (hD : j + k + 1 ≤ D) :
    lad D j (k + 1) = (((j + k : ℕ) : ℝ) + 1) * ((D : ℝ) - ((j + k : ℕ) : ℝ)) * lad D j k := by
  unfold lad
  rw [show j + (k + 1) = (j + k) + 1 by ring, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
  have : ((D - j - k : ℕ) : ℝ) = (D : ℝ) - ((j + k : ℕ) : ℝ) := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
  push_cast at this ⊢
  rw [this]; ring

theorem lad_pos {D j k : ℕ} (hD : j + k ≤ D) : 0 < lad D j k := by
  unfold lad
  have h1 : 0 < (j + k).descFactorial k := Nat.pos_of_ne_zero (by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  have h2 : 0 < (D - j).descFactorial k := Nat.pos_of_ne_zero (by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega)
  positivity

theorem norm_pst (h : CAR b) {x : H} (hx : Sec b 0 x) (j : ℕ) : ∀ k : ℕ, j + k ≤ Fintype.card κ →
    ‖pst b x (j + k)‖ ^ 2 = lad (Fintype.card κ) j k * ‖pst b x j‖ ^ 2 := by
  intro k
  induction k with
  | zero => intro _; simp [lad]
  | succ k ih =>
    intro hk
    rw [show j + (k + 1) = (j + k) + 1 by ring, norm_pst_succ h hx, ih (by omega), lad_succ (by omega)]
    ring

theorem pair_pow_pst (h : CAR b) {x : H} (hx : Sec b 0 x) (j : ℕ) : ∀ k : ℕ, j + k ≤ Fintype.card κ →
    ((pairOp b) ^ k) (pst b x (j + k)) = ((lad (Fintype.card κ) j k : ℝ) : ℂ) • pst b x j := by
  intro k
  induction k with
  | zero => intro _; simp [lad]
  | succ k ih =>
    intro hk
    rw [show j + (k + 1) = (j + k) + 1 by ring, pow_succ, mul_apply_eq_comp, pair_pst h hx, map_smul,
      ih (by omega), smul_smul, lad_succ (by omega)]
    congr 1
    push_cast; ring

/-- the squared norm gained by removing `k` pairs -/
theorem norm_pair_pow (h : CAR b) {x : H} (hx : Sec b 0 x) {j k : ℕ} (hk : j + k ≤ Fintype.card κ) :
    ‖((pairOp b) ^ k) (pst b x (j + k))‖ ^ 2 = lad (Fintype.card κ) j k * ‖pst b x (j + k)‖ ^ 2 := by
  have hl := (lad_pos hk).le
  rw [pair_pow_pst h hx j k hk, norm_smul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hl,
    norm_pst h hx j k hk]
  ring

theorem lad_ratio {D N k : ℕ} (hk : k ≤ N) (hN : N ≤ D) :
    lad D (N - k) k = ((N.choose k : ℝ) * ((D - N + k).choose k : ℝ) / (D.choose k : ℝ)) * lad D 0 k := by
  unfold lad
  have hc : (0 : ℝ) < (D.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans hN)
  rw [show N - k + k = N by omega, show D - (N - k) = D - N + k by omega, Nat.zero_add, Nat.sub_zero,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_self]
  push_cast
  field_simp

end YangRDM
