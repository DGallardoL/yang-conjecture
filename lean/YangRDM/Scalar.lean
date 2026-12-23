import Mathlib

/-!
# The scalar inequality of the induction step (three-particle Yang bound)

`YangRDM.scalar_main` is a statement about real numbers only.  Helper lemmas are in `YangRDM.Scalar`.

Notation: `D = a + b + 1`, `ν = a b + 3 a + b`, `ω = b + 3 a (b + 1) / (a + 1)`, `F = b (ω - b)`,
`qm = 1 + b (1 - s)`, `A = min (b² D) E`, `U = (D + 1) / 2`.

* Parameters: `par_*`, by explicit polynomials with nonnegative coefficients in `a - 2`, `b - 2`.
* One orbital: `one_small` (`w ≤ 1`), `one_mid` (`w ≤ U`), `one_large` (`D / 2 ≤ w`).
* Summation over the orbitals: `sum_norm`, `sum_scaled`.
* Assembly: `star_cleared`, `sum_G`, `const_id`, `cert_increasing`, and then `scalar_main`.
-/

namespace YangRDM.Scalar
open Finset

/-! ### Parameter inequalities (substitution `a = 2 + x`, `b = 2 + y`) -/

/-- `ω² D ≤ 4 F ν` with `F = b (ω - b)`. -/
lemma par_disc (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    ω ^ 2 * (a + b + 1) ≤ 4 * (b * (ω - b)) * (a * b + 3 * a + b) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h3 : (2 + x + 1) ≠ 0 := by positivity
  have key : 4 * ((2 + y) * (ω - (2 + y))) * ((2 + x) * (2 + y) + 3 * (2 + x) + (2 + y))
      - ω ^ 2 * ((2 + x) + (2 + y) + 1)
      = (x^3*(12*y^3 + 104*y^2 + 284*y + 239) + x^2*(80*y^3 + 684*y^2 + 1845*y + 1531)
          + x*(180*y^3 + 1509*y^2 + 4002*y + 3264) + 135*y^3 + 1107*y^2 + 2880*y + 2304)
        / (2 + x + 1) ^ 2 := by
    rw [hω]; field_simp; ring
  have h0 : 0 ≤ (x^3*(12*y^3 + 104*y^2 + 284*y + 239) + x^2*(80*y^3 + 684*y^2 + 1845*y + 1531)
          + x*(180*y^3 + 1509*y^2 + 4002*y + 3264) + 135*y^3 + 1107*y^2 + 2880*y + 2304)
        / (2 + x + 1) ^ 2 := by positivity
  linarith

/-- The square-root free form of `H₀ ≤ 5B`. -/
lemma par_small (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    2 * (b + 1) * ω * (2 * (a * b + 3 * a + b) - ω)
      ≤ (6 * b ^ 2 + ω) * (4 * (a * b + 3 * a + b) - 3 * ω) := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h3 : (2 + x + 1) ≠ 0 := by positivity
  have key : (6 * (2 + y) ^ 2 + ω) * (4 * ((2 + x) * (2 + y) + 3 * (2 + x) + (2 + y)) - 3 * ω)
      - 2 * ((2 + y) + 1) * ω * (2 * ((2 + x) * (2 + y) + 3 * (2 + x) + (2 + y)) - ω)
      = (x^3*(8*y^3 + 60*y^2 + 108*y + 40) + x^2*(44*y^3 + 374*y^2 + 710*y + 267)
          + x*(54*y^3 + 618*y^2 + 1218*y + 360) + 243*y^2 + 504*y)
        / (2 + x + 1) ^ 2 := by
    rw [hω]; field_simp; ring
  have h0 : 0 ≤ (x^3*(8*y^3 + 60*y^2 + 108*y + 40) + x^2*(44*y^3 + 374*y^2 + 710*y + 267)
          + x*(54*y^3 + 618*y^2 + 1218*y + 360) + 243*y^2 + 504*y)
        / (2 + x + 1) ^ 2 := by positivity
  linarith

/-- First branch of the slope bound, `2 F ≤ (D + 1) B`. -/
lemma par_slope1 (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    2 * (b * (ω - b)) ≤ (a + b + 1 + 1) * b ^ 2 := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h3 : (2 + x + 1) ≠ 0 := by positivity
  have key : ((2 + x) + (2 + y) + 1 + 1) * (2 + y) ^ 2 - 2 * ((2 + y) * (ω - (2 + y)))
      = (x^2*(y^2 + 4*y + 4) + x*(y^3 + 7*y^2 + 10*y) + 3*y^3 + 18*y^2 + 24*y)
        / (2 + x + 1) := by
    rw [hω]; field_simp; ring
  have h0 : 0 ≤ (x^2*(y^2 + 4*y + 4) + x*(y^3 + 7*y^2 + 10*y) + 3*y^3 + 18*y^2 + 24*y)
        / (2 + x + 1) := by positivity
  linarith

/-- The constant `E` of the note. -/
noncomputable def Ec (a b : ℝ) : ℝ :=
  b ^ 2 * (3 * (a + b + 1) - 2) + (3 * b + 2) * (a + b + 1 - 2)
    - 20 / 9 * b * (b + 1) * (a + b + 1 - 1)

/-- Second branch of the slope bound, `2 D F ≤ (D + 1) E`. -/
lemma par_slope2 (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    2 * (a + b + 1) * (b * (ω - b)) ≤ (a + b + 1 + 1) * Ec a b := by
  unfold Ec
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h3 : (2 + x + 1) ≠ 0 := by positivity
  have key : ((2 + x) + (2 + y) + 1 + 1) * ((2 + y) ^ 2 * (3 * ((2 + x) + (2 + y) + 1) - 2)
        + (3 * (2 + y) + 2) * ((2 + x) + (2 + y) + 1 - 2)
        - 20 / 9 * (2 + y) * ((2 + y) + 1) * ((2 + x) + (2 + y) + 1 - 1))
      - 2 * ((2 + x) + (2 + y) + 1) * ((2 + y) * (ω - (2 + y)))
      = (x^3*(7*y^2 + 35*y + 60) + x^2*(14*y^3 + 116*y^2 + 314*y + 420)
          + x*(7*y^4 + 102*y^3 + 440*y^2 + 681*y + 648)
          + 21*y^4 + 234*y^3 + 843*y^2 + 1026*y + 432)
        / (9 * (2 + x + 1)) := by
    rw [hω]; field_simp; ring
  have h0 : 0 ≤ (x^3*(7*y^2 + 35*y + 60) + x^2*(14*y^3 + 116*y^2 + 314*y + 420)
          + x*(7*y^4 + 102*y^3 + 440*y^2 + 681*y + 648)
          + 21*y^4 + 234*y^3 + 843*y^2 + 1026*y + 432)
        / (9 * (2 + x + 1)) := by positivity
  linarith

/-- `5 B ≤ E`. -/
lemma par_E (a b : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) : 5 * b ^ 2 ≤ Ec a b := by
  unfold Ec
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h0 : 0 ≤ (x*(7*y^2 + 35*y + 60) + 7*y^3 + 27*y^2 + 29*y + 24) / 9 := by positivity
  have key : (2 + y) ^ 2 * (3 * ((2 + x) + (2 + y) + 1) - 2)
        + (3 * (2 + y) + 2) * ((2 + x) + (2 + y) + 1 - 2)
        - 20 / 9 * (2 + y) * ((2 + y) + 1) * ((2 + x) + (2 + y) + 1 - 1) - 5 * (2 + y) ^ 2
      = (x*(7*y^2 + 35*y + 60) + 7*y^3 + 27*y^2 + 29*y + 24) / 9 := by ring
  linarith

/-- `ω < ν`. -/
lemma par_lt (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    ω < a * b + 3 * a + b := by
  obtain ⟨x, hx, rfl⟩ : ∃ x : ℝ, 0 ≤ x ∧ a = 2 + x := ⟨a - 2, by linarith, by ring⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y : ℝ, 0 ≤ y ∧ b = 2 + y := ⟨b - 2, by linarith, by ring⟩
  have h3 : (2 + x + 1) ≠ 0 := by positivity
  have key : ((2 + x) * (2 + y) + 3 * (2 + x) + (2 + y)) - ω
      = (x^2*(y + 5) + x*(2*y + 16) + 12) / (2 + x + 1) := by
    rw [hω]; field_simp; ring
  have h0 : 0 < (x^2*(y + 5) + x*(2*y + 16) + 12) / (2 + x + 1) := by positivity
  linarith

/-- `3 b + 2 ≤ ω`. -/
lemma par_ge (a b ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hω : ω = b + 3 * a * (b + 1) / (a + 1)) :
    3 * b + 2 ≤ ω := by
  have h3 : 0 < a + 1 := by linarith
  have h4 : 2 * (b + 1) ≤ 3 * a * (b + 1) / (a + 1) := by
    rw [le_div_iff₀ h3]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ a - 2 by linarith) (show (0:ℝ) ≤ b + 1 by linarith)]
  linarith

/-! ### One orbital -/

/-- The one-orbital function of the note, before maximising over `q`. -/
def G (b ω ν w u q : ℝ) : ℝ :=
  (w - 1) * (ω * u - b ^ 2 * w) + ν * ((1 - q ^ 2) * u + (q - 1) * (2 * b + 1 - q) * w)

/-- `√z ≥ 2 z / (1 + z)` in the form used for the small occupations. -/
lemma root_bound (ν ω q : ℝ) (hω : 0 < ω) (hων : ω < ν) (hq : 0 ≤ q)
    (h : ν - ω ≤ ν * q ^ 2) : 2 * (ν - ω) ≤ q * (2 * ν - ω) := by
  by_contra hcon
  push Not at hcon
  have hν : 0 < ν := hω.trans hων
  have h2 : 0 < 2 * ν - ω := by linarith
  have h0 : 0 ≤ q * (2 * ν - ω) := mul_nonneg hq h2.le
  have hsq : (q * (2 * ν - ω)) ^ 2 < (2 * (ν - ω)) ^ 2 := by
    exact pow_lt_pow_left₀ hcon h0 (by norm_num)
  have h3 : (ν - ω) * (2 * ν - ω) ^ 2 ≤ ν * q ^ 2 * (2 * ν - ω) ^ 2 :=
    mul_le_mul_of_nonneg_right h (sq_nonneg _)
  have h4 : ν * (q * (2 * ν - ω)) ^ 2 < ν * (2 * (ν - ω)) ^ 2 := mul_lt_mul_of_pos_left hsq hν
  have h5 : (ν - ω) * (2 * ν - ω) ^ 2 < ν * (2 * (ν - ω)) ^ 2 := by
    calc (ν - ω) * (2 * ν - ω) ^ 2 ≤ ν * q ^ 2 * (2 * ν - ω) ^ 2 := h3
      _ = ν * (q * (2 * ν - ω)) ^ 2 := by ring
      _ < _ := h4
  have h6 : (ν - ω) * ω ^ 2 < 0 := by
    have : (ν - ω) * (2 * ν - ω) ^ 2 - ν * (2 * (ν - ω)) ^ 2 = (ν - ω) * ω ^ 2 := by ring
    linarith
  have h7 : 0 ≤ (ν - ω) * ω ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Bound for `w ≤ 1`. -/
lemma one_small (b ω ν A w u : ℝ) (hω : 0 < ω) (hων : ω < ν)
    (hA : 5 * b ^ 2 ≤ A)
    (hP : 2 * (b + 1) * ω * (2 * ν - ω) ≤ (6 * b ^ 2 + ω) * (4 * ν - 3 * ω))
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ A * (w * (w - 1)) ≤ G b ω ν w u q := by
  have hν : 0 < ν := hω.trans hων
  have h2 : 0 < 2 * ν - ω := by linarith
  have hβ : ω / ν ≤ 1 := by rw [div_le_one hν]; exact hων.le
  have hβ0 : 0 ≤ ω / ν := by positivity
  have hr0 : 0 ≤ 1 - ω / ν * (1 - w) := by
    have : ω / ν * (1 - w) ≤ 1 * 1 := mul_le_mul hβ (by linarith) (by linarith) (by norm_num)
    linarith
  have hr1 : 1 - ω / ν * (1 - w) ≤ 1 := by
    have : 0 ≤ ω / ν * (1 - w) := mul_nonneg hβ0 (by linarith)
    linarith
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - ω / ν * (1 - w)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; exact Real.sqrt_nonneg _
  have hq1 : q ≤ 1 := by rw [hq]; exact Real.sqrt_le_one.mpr hr1
  have hqs : q ^ 2 = 1 - ω / ν * (1 - w) := by rw [hq]; exact Real.sq_sqrt hr0
  have hk : ν * (1 - q ^ 2) = ω * (1 - w) := by
    rw [hqs]; field_simp; ring
  have hge : ν - ω ≤ ν * q ^ 2 := by
    have : 0 ≤ ω * w := mul_nonneg hω.le hw0
    linarith
  have hroot := root_bound ν ω q hω hων hq0 hge
  -- `2 (b+1) ω ≤ (6 b² + ω) (1 + q)`
  have h3 : 2 * (b + 1) * ω ≤ (6 * b ^ 2 + ω) * (1 + q) := by
    have h6 : 0 < 6 * b ^ 2 + ω := by positivity
    have : 2 * (b + 1) * ω * (2 * ν - ω) ≤ (6 * b ^ 2 + ω) * (1 + q) * (2 * ν - ω) := by
      calc _ ≤ (6 * b ^ 2 + ω) * (4 * ν - 3 * ω) := hP
        _ ≤ (6 * b ^ 2 + ω) * ((1 + q) * (2 * ν - ω)) :=
            mul_le_mul_of_nonneg_left (by linarith) h6.le
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h2
  have h4 : 2 * (b + 1) * ω ≤ (A + b ^ 2 + ω) * (1 + q) := by
    refine h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  -- `2 (b+1) ν (1 - q) ≤ (A + b² + ω) (1 - w)`
  have h5 : 2 * (b + 1) * ν * (1 - q) ≤ (A + b ^ 2 + ω) * (1 - w) := by
    have h1q : 0 < 1 + q := by linarith
    have : 2 * (b + 1) * ν * (1 - q) * (1 + q) ≤ (A + b ^ 2 + ω) * (1 - w) * (1 + q) := by
      calc 2 * (b + 1) * ν * (1 - q) * (1 + q) = 2 * (b + 1) * (ν * (1 - q ^ 2)) := by ring
        _ = 2 * (b + 1) * ω * (1 - w) := by rw [hk]; ring
        _ ≤ (A + b ^ 2 + ω) * (1 + q) * (1 - w) := mul_le_mul_of_nonneg_right h4 (by linarith)
        _ = _ := by ring
    exact le_of_mul_le_mul_right this h1q
  refine ⟨q, hq0, hq1, ?_⟩
  have hG : G b ω ν w u q
      = w * ((b ^ 2 + ω) * (1 - w) - 2 * (b + 1) * ν * (1 - q)) := by
    unfold G
    linear_combination (u + w) * hk
  rw [hG]
  have := mul_le_mul_of_nonneg_left h5 hw0
  linarith

/-- The unconstrained maximiser `q = (b+1) w / (w+u)`. -/
lemma free_opt (b ω ν D F w u q : ℝ) (hF : F = b * (ω - b)) (hF0 : 0 < F)
    (hdisc : ω ^ 2 * D ≤ 4 * F * ν) (ht : 0 < w + u) (htD : w + u ≤ D)
    (hq : q * (w + u) = (b + 1) * w) : F * (w - 1) ≤ G b ω ν w u q := by
  have hid : G b ω ν w u q - F * (w - 1)
      = F * (w - 1) ^ 2 + ω * (w - 1) * (u - b * w)
        + ν * (u - (2 * b + 1) * w + q ^ 2 * (w + u)) := by
    unfold G
    rw [hF]
    linear_combination (-2 * ν * q) * hq
  obtain ⟨z, hz⟩ : ∃ z, z = u - (2 * b + 1) * w + q ^ 2 * (w + u) := ⟨_, rfl⟩
  have hzt : z * (w + u) = (u - b * w) ^ 2 := by
    rw [hz]
    linear_combination (q * (w + u) + (b + 1) * w) * hq
  have hz0 : 0 ≤ z := by
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_neg_of_pos hcon ht
    have := sq_nonneg (u - b * w)
    linarith
  have hzD : (u - b * w) ^ 2 ≤ z * D := by
    rw [← hzt]; exact mul_le_mul_of_nonneg_left htD hz0
  have h1 : 0 ≤ 4 * F * (F * (w - 1) ^ 2 + ω * (w - 1) * (u - b * w) + ν * z) := by
    have e : 4 * F * (F * (w - 1) ^ 2 + ω * (w - 1) * (u - b * w) + ν * z)
        = (2 * F * (w - 1) + ω * (u - b * w)) ^ 2 + (4 * F * ν * z - ω ^ 2 * (u - b * w) ^ 2) := by
      ring
    have h2 : ω ^ 2 * (u - b * w) ^ 2 ≤ 4 * F * ν * z := by
      calc ω ^ 2 * (u - b * w) ^ 2 ≤ ω ^ 2 * (z * D) :=
            mul_le_mul_of_nonneg_left hzD (sq_nonneg _)
        _ = ω ^ 2 * D * z := by ring
        _ ≤ 4 * F * ν * z := mul_le_mul_of_nonneg_right hdisc hz0
    rw [e]
    have := sq_nonneg (2 * F * (w - 1) + ω * (u - b * w))
    linarith
  have h3 : 0 ≤ F * (w - 1) ^ 2 + ω * (w - 1) * (u - b * w) + ν * z := by
    by_contra hcon
    push Not at hcon
    have := mul_neg_of_pos_of_neg (show (0:ℝ) < 4 * F by linarith) hcon
    linarith
  rw [← hz] at hid
  linarith

/-- The value at the right end `q = q_m`. -/
lemma G_end (b ω ν D w u qm : ℝ)
    (hqm : ν * ((qm - 1) * (2 * b + 1 - qm)) = b ^ 2 * (D - 1)) :
    G b ω ν w u qm
      = b ^ 2 * w * (D - w) + (ω * (w - 1) - ν * (qm ^ 2 - 1)) * u := by
  unfold G
  linear_combination w * hqm

/-- Bound for `D / 2 ≤ w`. -/
lemma one_large (b ω ν D A w u qm : ℝ) (hD : 0 < D) (hω : 0 ≤ ω) (hν : 0 ≤ ν) (hqm1 : 1 ≤ qm)
    (hqm : ν * ((qm - 1) * (2 * b + 1 - qm)) = b ^ 2 * (D - 1))
    (hA1 : A ≤ b ^ 2 * D)
    (hA2 : A ≤ b ^ 2 * D + ω * (D - 2) - 2 * (ν * (qm ^ 2 - 1)))
    (hwD : D / 2 ≤ w) (hu : 0 ≤ u) (hwu : w + u ≤ D) :
    A * (w * (D - w) / D) ≤ G b ω ν w u qm := by
  rw [G_end b ω ν D w u qm hqm]
  have hw0 : 0 ≤ w := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = ν * (qm ^ 2 - 1) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    rw [hN]; exact mul_nonneg hν (by nlinarith)
  rw [← hN] at hA2 ⊢
  -- slope at `u = 0`
  have h1 : A * w ≤ D * (b ^ 2 * w) := by
    calc A * w ≤ b ^ 2 * D * w := mul_le_mul_of_nonneg_right hA1 hw0
      _ = _ := by ring
  -- slope at `u = D - w`
  have h2 : A * w ≤ D * (b ^ 2 * w + (ω * (w - 1) - N)) := by
    have hC : D * (ω + N) ≤ 2 * w * (ω + N) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h3 : A * w ≤ (b ^ 2 * D + ω * (D - 2) - 2 * N) * w :=
      mul_le_mul_of_nonneg_right hA2 hw0
    linarith
  have hv : 0 ≤ D - w - u := by linarith
  have h4 := mul_le_mul_of_nonneg_right h1 hv
  have h5 := mul_le_mul_of_nonneg_right h2 hu
  have h6 : A * (w * (D - w) / D) = (A * w * (D - w - u) + A * w * u) / D := by
    field_simp; ring
  rw [h6, div_le_iff₀ hD]
  linarith

/-- An affine function nonnegative at two points is nonnegative between them. -/
lemma affine_between (α β u v : ℝ) (h0 : 0 ≤ α) (h1 : 0 ≤ α + β * v) (hu : 0 ≤ u) (huv : u ≤ v) :
    0 ≤ α + β * u := by
  rcases le_total 0 β with h | h
  · have := mul_nonneg h hu
    linarith
  · have := mul_le_mul_of_nonpos_left huv h
    linarith

/-- A concave quadratic nonnegative at two points is nonnegative between them. -/
lemma concave_between (α β γ p r w : ℝ) (hα : α ≤ 0) (hp : p ≤ w) (hr : w ≤ r)
    (h1 : 0 ≤ α * p ^ 2 + β * p + γ) (h2 : 0 ≤ α * r ^ 2 + β * r + γ) :
    0 ≤ α * w ^ 2 + β * w + γ := by
  rcases eq_or_lt_of_le (hp.trans hr) with h | h
  · have : w = p := le_antisymm (by linarith) hp
    rw [this]; exact h1
  · have h3 : 0 < r - p := by linarith
    have e : (r - p) * (α * w ^ 2 + β * w + γ)
        = (r - w) * (α * p ^ 2 + β * p + γ) + (w - p) * (α * r ^ 2 + β * r + γ)
          + (-α) * ((w - p) * (r - w) * (r - p)) := by ring
    have h4 : 0 ≤ (r - p) * (α * w ^ 2 + β * w + γ) := by
      rw [e]
      have a1 := mul_nonneg (show 0 ≤ r - w by linarith) h1
      have a2 := mul_nonneg (show 0 ≤ w - p by linarith) h2
      have a3 : 0 ≤ (-α) * ((w - p) * (r - w) * (r - p)) :=
        mul_nonneg (by linarith)
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) h3.le)
      linarith
    exact nonneg_of_mul_nonneg_right h4 h3

/-- The left end `u = 0` of the constrained region. -/
lemma left_end (b D F w : ℝ) (hw0 : 0 ≤ w) (hF0 : 0 ≤ F)
    (hF : 2 * F ≤ (D + 1) * b ^ 2) (hwU : w ≤ (D + 1) / 2) (hwD : w ≤ D) :
    0 ≤ b ^ 2 * w * (D - w) - F * (w - 1) := by
  rcases le_total w 1 with h | h
  · have h1 : 0 ≤ b ^ 2 * w * (D - w) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hw0) (by linarith)
    have h2 : 0 ≤ F * (1 - w) := mul_nonneg hF0 (by linarith)
    linarith
  · have h1 : F * (w - 1) ≤ (D + 1) / 2 * b ^ 2 * (w - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h2 : 0 ≤ b ^ 2 * (((D + 1) / 2 - w) * (w + 1)) :=
      mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith))
    have e : b ^ 2 * w * (D - w) - (D + 1) / 2 * b ^ 2 * (w - 1)
        = b ^ 2 * (((D + 1) / 2 - w) * (w + 1)) := by ring
    linarith

/-- Bound for `w ≤ U = (D + 1) / 2`. -/
lemma one_mid (b ω ν D A F w u qm : ℝ) (hb : 0 ≤ b) (hD : 1 ≤ D) (hω : 0 ≤ ω) (hν : 0 ≤ ν)
    (hF : F = b * (ω - b)) (hF0 : 0 < F)
    (hqm1 : 1 ≤ qm)
    (hqm : ν * ((qm - 1) * (2 * b + 1 - qm)) = b ^ 2 * (D - 1))
    (hdisc : ω ^ 2 * D ≤ 4 * F * ν)
    (hA1 : A ≤ b ^ 2 * D)
    (hA2 : A ≤ b ^ 2 * D + ω * (D - 2) - 2 * (ν * (qm ^ 2 - 1)))
    (hFA : 2 * D * F ≤ (D + 1) * A)
    (hw0 : 0 ≤ w) (hu : 0 ≤ u) (hwu : w + u ≤ D) (hwU : w ≤ (D + 1) / 2) :
    ∃ q, 0 ≤ q ∧ q ≤ qm ∧ F * (w - 1) ≤ G b ω ν w u q := by
  have hD0 : 0 < D := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hqm0 : 0 < qm := by linarith
  rcases eq_or_lt_of_le (add_nonneg hw0 hu) with h0 | ht
  · -- the origin
    have hw : w = 0 := by linarith
    have hu' : u = 0 := by linarith
    refine ⟨0, le_rfl, hqm0.le, ?_⟩
    rw [hw, hu']
    unfold G
    nlinarith
  rcases le_total ((b + 1) * w) (qm * (w + u)) with hq | hq
  · -- unconstrained maximiser
    refine ⟨(b + 1) * w / (w + u), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ ht]; exact hq
    · exact free_opt b ω ν D F w u _ hF hF0 hdisc ht hwu (by field_simp)
  · -- constrained: `q = qm`
    refine ⟨qm, hqm0.le, le_rfl, ?_⟩
    have hwpos : 0 < w := by
      have : 0 < qm * (w + u) := mul_pos hqm0 ht
      have : 0 < (b + 1) * w := by linarith
      exact (mul_pos_iff_of_pos_left hb1).mp this
    have hF2 : 2 * F ≤ (D + 1) * b ^ 2 := by
      have : 2 * F * D ≤ (D + 1) * b ^ 2 * D := by
        calc 2 * F * D = 2 * D * F := by ring
          _ ≤ (D + 1) * A := hFA
          _ ≤ (D + 1) * (b ^ 2 * D) := mul_le_mul_of_nonneg_left hA1 (by linarith)
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hD0
    have hleft := left_end b D F w hw0 hF0.le hF2 hwU (by linarith)
    have hrepr : ∀ x y : ℝ, G b ω ν x y qm - F * (x - 1)
        = (b ^ 2 * x * (D - x) - F * (x - 1)) + (ω * (x - 1) - ν * (qm ^ 2 - 1)) * y := by
      intro x y
      rw [G_end b ω ν D x y qm hqm]; ring
    suffices hs : 0 ≤ G b ω ν w u qm - F * (w - 1) by linarith
    rw [hrepr]
    rcases le_total ((b + 1) * w) (D * qm) with hc | hc
    · -- the free point `q_f = qm` is inside the triangle
      obtain ⟨v, hv⟩ : ∃ v, v = (b + 1 - qm) * w / qm := ⟨_, rfl⟩
      have hvq : qm * (w + v) = (b + 1) * w := by rw [hv]; field_simp; ring
      have huv : u ≤ v := by
        have : qm * (w + u) ≤ qm * (w + v) := by rw [hvq]; exact hq
        have := le_of_mul_le_mul_left this hqm0
        linarith
      have hvD : w + v ≤ D := by
        have : qm * (w + v) ≤ qm * D := by rw [hvq]; linarith
        exact le_of_mul_le_mul_left this hqm0
      have hfree := free_opt b ω ν D F w v qm hF hF0 hdisc (by linarith) hvD hvq
      have hr := hrepr w v
      exact affine_between _ _ u v hleft (by rw [← hr]; linarith) hu huv
    · -- the edge `u = D - w`
      have hedge : 0 ≤ (b ^ 2 * w * (D - w) - F * (w - 1))
          + (ω * (w - 1) - ν * (qm ^ 2 - 1)) * (D - w) := by
        obtain ⟨p, hp⟩ : ∃ p, p = D * qm / (b + 1) := ⟨_, rfl⟩
        have hpq : qm * (p + (D - p)) = (b + 1) * p := by rw [hp]; field_simp; ring
        have hpw : p ≤ w := by rw [hp, div_le_iff₀ hb1]; linarith
        have hfree := free_opt b ω ν D F p (D - p) qm hF hF0 hdisc (by linarith) (by linarith) hpq
        have hrp := hrepr p (D - p)
        have hU : D / 2 ≤ (D + 1) / 2 := by linarith
        have hlarge := one_large b ω ν D A ((D + 1) / 2) (D - (D + 1) / 2) qm hD0 hω hν hqm1 hqm
          hA1 hA2 hU (by linarith) (by linarith)
        have hrU := hrepr ((D + 1) / 2) (D - (D + 1) / 2)
        have hUF : F * ((D + 1) / 2 - 1) ≤ A * ((D + 1) / 2 * (D - (D + 1) / 2) / D) := by
          have e : A * ((D + 1) / 2 * (D - (D + 1) / 2) / D) = (D + 1) * A * (D - 1) / (4 * D) := by
            field_simp; ring
          rw [e, le_div_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_right hFA (show 0 ≤ D - 1 by linarith)
          linarith
        have key := concave_between (-(b ^ 2 + ω))
          (b ^ 2 * D - F + ω * D + ω + ν * (qm ^ 2 - 1))
          (F - (ω + ν * (qm ^ 2 - 1)) * D) p ((D + 1) / 2) w
          (by have := sq_nonneg b; linarith) hpw hwU
          (by linarith) (by linarith)
        linarith
      exact affine_between _ _ u (D - w) hleft hedge hu (by linarith)

/-! ### Summing over all orbitals -/

/-- Summing an affine lower bound over a finite set. -/
lemma sum_affine_le {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (c d : ℝ)
    (h : ∀ i ∈ s, c * w i - d ≤ p i) :
    c * ∑ i ∈ s, w i - (s.card : ℝ) * d ≤ ∑ i ∈ s, p i := by
  have := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  exact this

/-- Lower bound for the `n` remaining orbitals of total weight `ρ`, when three are large. -/
lemma rest_bound {ι : Type*} (s : Finset ι) (w p : ι → ℝ) (U θ ρ n : ℝ)
    (hn : 0 < n) (hcard : (s.card : ℝ) = n) (hsum : ∑ i ∈ s, w i = ρ)
    (hρ0 : 0 ≤ ρ) (hρn : ρ ≤ n) (hwU : ∀ i ∈ s, w i ≤ U)
    (h1 : ∀ i, w i ≤ 1 → w i * (w i - 1) ≤ p i)
    (h2 : ∀ i, w i ≤ U → θ * (w i - 1) ≤ p i) :
    ρ ^ 2 / n - ρ ≤ ∑ i ∈ s, p i := by
  obtain ⟨t, ht⟩ : ∃ t, t = ρ / n := ⟨_, rfl⟩
  have htn : t * n = ρ := by rw [ht]; field_simp
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have ht1 : t ≤ 1 := by rw [ht, div_le_one hn]; exact hρn
  have hgoal : ρ ^ 2 / n - ρ = n * (t * (t - 1)) := by
    rw [← htn]; field_simp
  rw [hgoal]
  rcases le_total θ t with h | h
  · -- the linear bound suffices
    have hs := sum_affine_le s w p θ θ (fun i hi => by
      have := h2 i (hwU i hi); linarith)
    rw [hsum, hcard, ← htn] at hs
    have h3 : 0 ≤ (t - θ) * (n * (1 - t)) :=
      mul_nonneg (by linarith) (mul_nonneg hn.le (by linarith))
    linarith
  · -- the tangent bound
    have hs := sum_affine_le s w p (2 * t - 1) (t ^ 2) (fun i hi => by
      rcases le_total (w i) 1 with hw | hw
      · have h4 := h1 i hw
        have h5 := sq_nonneg (w i - t)
        linarith
      · have h4 := h2 i (hwU i hi)
        have h5 : 0 ≤ (θ - 2 * t + 1) * (w i - 1) :=
          mul_nonneg (by linarith) (by linarith)
        have h6 := sq_nonneg (1 - t)
        linarith)
    rw [hsum, hcard, ← htn] at hs
    linarith

/-- The normalised summation lemma (`A = 1`). -/
lemma sum_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (D θ : ℝ) (hD : 5 ≤ D) (hθ0 : 0 ≤ θ)
    (hθ : 2 * D * θ ≤ D + 1) (w p : ι → ℝ)
    (hcard : (Fintype.card ι : ℝ) = 2 * D + 2)
    (hw0 : ∀ i, 0 ≤ w i) (hwD : ∀ i, w i ≤ D) (hsum : ∑ i, w i = 3 * D)
    (h1 : ∀ i, w i ≤ 1 → w i * (w i - 1) ≤ p i)
    (h2 : ∀ i, w i ≤ (D + 1) / 2 → θ * (w i - 1) ≤ p i)
    (h3 : ∀ i, D / 2 ≤ w i → w i * (D - w i) / D ≤ p i)
    (tri : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ w i + w j - D ≤ w k)
    (ker : ∀ i, ∃ k, k ≠ i ∧ w k ≤ D - w i) : 0 ≤ ∑ i, p i := by
  have hD0 : 0 < D := by linarith
  -- every term is at least `- f (w i)`
  have hlow : ∀ i, -(w i * (D - w i) / D) ≤ p i := by
    intro i
    have hf : 0 ≤ w i * (D - w i) / D :=
      div_nonneg (mul_nonneg (hw0 i) (by linarith [hwD i])) hD0.le
    rcases le_total (w i) 1 with h | h
    · have h4 := h1 i h
      have e : w i * (w i - 1) + w i * (D - w i) / D = w i ^ 2 * (D - 1) / D := by
        field_simp; ring
      have h5 : 0 ≤ w i ^ 2 * (D - 1) / D :=
        div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) hD0.le
      linarith
    · rcases le_total (w i) ((D + 1) / 2) with h' | h'
      · have h4 := h2 i h'
        have h5 : 0 ≤ θ * (w i - 1) := mul_nonneg hθ0 (by linarith)
        linarith
      · have h4 := h3 i (by linarith)
        linarith
  have hlow' : ∀ i, -(w i) ≤ p i := by
    intro i
    have h4 := hlow i
    have h5 : w i * (D - w i) / D ≤ w i := by
      rw [div_le_iff₀ hD0]
      have := mul_nonneg (hw0 i) (hw0 i)
      linarith
    linarith
  -- large orbitals: `p ≥ v / 2`
  have hhalf : ∀ i, D / 2 ≤ w i → (D - w i) / 2 ≤ p i := by
    intro i hi
    have h4 := h3 i hi
    have h5 : (D - w i) / 2 ≤ w i * (D - w i) / D := by
      rw [le_div_iff₀ hD0]
      have := mul_nonneg (show 0 ≤ w i - D / 2 by linarith) (show 0 ≤ D - w i by linarith [hwD i])
      linarith
    linarith
  -- order the first three
  have hc0 : (univ : Finset ι).card = Fintype.card ι := Finset.card_univ
  have hne0 : (univ : Finset ι).Nonempty := by
    rw [← Finset.card_pos, hc0]
    have : (0 : ℝ) < Fintype.card ι := by rw [hcard]; linarith
    exact_mod_cast this
  obtain ⟨x, -, hx⟩ := Finset.exists_max_image univ w hne0
  have hxmax : ∀ i, w i ≤ w x := fun i => hx i (mem_univ i)
  have hc1 : (((univ : Finset ι).erase x).card : ℝ) = 2 * D + 1 := by
    have := Finset.card_erase_add_one (mem_univ x)
    rw [hc0] at this
    have h' : (((univ : Finset ι).erase x).card : ℝ) + 1 = Fintype.card ι := by exact_mod_cast this
    linarith
  have hs1 : p x + ∑ i ∈ univ.erase x, p i = ∑ i, p i := Finset.add_sum_erase _ _ (mem_univ x)
  have hw1 : w x + ∑ i ∈ univ.erase x, w i = 3 * D := by
    rw [← hsum]; exact Finset.add_sum_erase _ _ (mem_univ x)
  rcases le_total (w x) ((D + 1) / 2) with hxU | hxU
  · -- no orbital above `U`
    have hs := sum_affine_le univ w p θ θ (fun i _ => by
      have := h2 i ((hxmax i).trans hxU); linarith)
    rw [hsum, hc0, hcard] at hs
    have : 0 ≤ θ * (D - 2) := mul_nonneg hθ0 (by linarith)
    linarith
  have hne1 : ((univ : Finset ι).erase x).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < ((univ : Finset ι).erase x).card := by rw [hc1]; linarith
    exact_mod_cast this
  obtain ⟨y, hyR, hy⟩ := Finset.exists_max_image (univ.erase x) w hne1
  have hyx : y ≠ x := Finset.ne_of_mem_erase hyR
  have hymax : ∀ i, i ≠ x → w i ≤ w y := fun i hi => hy i (mem_erase.mpr ⟨hi, mem_univ i⟩)
  rcases le_total (w y) ((D + 1) / 2) with hyU | hyU
  · -- exactly one orbital above `U`
    obtain ⟨z, hzx, hz⟩ := ker x
    have hzR : z ∈ (univ : Finset ι).erase x := mem_erase.mpr ⟨hzx, mem_univ z⟩
    have hs2 : p z + ∑ i ∈ (univ.erase x).erase z, p i = ∑ i ∈ univ.erase x, p i :=
      Finset.add_sum_erase _ _ hzR
    have hw2 : w z + ∑ i ∈ (univ.erase x).erase z, w i = ∑ i ∈ univ.erase x, w i :=
      Finset.add_sum_erase _ _ hzR
    have hc2 : ((((univ : Finset ι).erase x).erase z).card : ℝ) = 2 * D := by
      have := Finset.card_erase_add_one hzR
      have h' : ((((univ : Finset ι).erase x).erase z).card : ℝ) + 1
          = ((univ : Finset ι).erase x).card := by exact_mod_cast this
      linarith
    have hs := sum_affine_le ((univ.erase x).erase z) w p θ θ (fun i hi => by
      have hix : i ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have := h2 i ((hymax i hix).trans hyU); linarith)
    have hw2' : ∑ i ∈ (univ.erase x).erase z, w i = 3 * D - w x - w z := by linarith
    rw [hw2', hc2] at hs
    have hpx := h3 x (by linarith)
    have hpz := hlow z
    have hz0 := hw0 z
    have e : w x * (D - w x) / D - w z * (D - w z) / D
        = (D - w x - w z) * (w x - w z) / D := by
      field_simp; ring
    have h4 : 0 ≤ (D - w x - w z) * (w x - w z) / D :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hD0.le
    have h5 : 0 ≤ θ * (D - w x - w z) := mul_nonneg hθ0 (by linarith)
    linarith
  -- at least two orbitals above `U`
  have hs2 : p y + ∑ i ∈ (univ.erase x).erase y, p i = ∑ i ∈ univ.erase x, p i :=
    Finset.add_sum_erase _ _ hyR
  have hw2 : w y + ∑ i ∈ (univ.erase x).erase y, w i = ∑ i ∈ univ.erase x, w i :=
    Finset.add_sum_erase _ _ hyR
  have hc2 : ((((univ : Finset ι).erase x).erase y).card : ℝ) = 2 * D := by
    have := Finset.card_erase_add_one hyR
    have h' : ((((univ : Finset ι).erase x).erase y).card : ℝ) + 1
        = ((univ : Finset ι).erase x).card := by exact_mod_cast this
    linarith
  have hne2 : (((univ : Finset ι).erase x).erase y).Nonempty := by
    rw [← Finset.card_pos]
    have : (0 : ℝ) < (((univ : Finset ι).erase x).erase y).card := by rw [hc2]; linarith
    exact_mod_cast this
  obtain ⟨z, hzR, hz⟩ := Finset.exists_max_image ((univ.erase x).erase y) w hne2
  have hzmax : ∀ i, i ≠ x → i ≠ y → w i ≤ w z := fun i hi hj =>
    hz i (mem_erase.mpr ⟨hj, mem_erase.mpr ⟨hi, mem_univ i⟩⟩)
  have hzy : z ≠ y := Finset.ne_of_mem_erase hzR
  have hzx : z ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hzR)
  obtain ⟨k, hkx, hky, hk⟩ := tri x y hyx.symm
  have hkz : w x + w y - D ≤ w z := hk.trans (hzmax k hkx hky)
  have hxy := hxmax y
  have hyz := hymax z hzx
  rcases lt_or_ge (w z) (D / 2) with hzD | hzD
  · -- the third is below `D / 2`
    have hs := sum_affine_le ((univ.erase x).erase y) w p θ θ (fun i hi => by
      have hiy : i ≠ y := Finset.ne_of_mem_erase hi
      have hix : i ≠ x := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      have h4 := hzmax i hix hiy
      have := h2 i (by linarith); linarith)
    have hw2' : ∑ i ∈ (univ.erase x).erase y, w i = 3 * D - w x - w y := by linarith
    rw [hw2', hc2] at hs
    have hU : ∀ i, (D + 1) / 2 ≤ w i → (D + 1) * (D - w i) / (2 * D) ≤ p i := by
      intro i hi
      have h4 := h3 i (by linarith)
      have h5 : (D + 1) * (D - w i) / (2 * D) ≤ w i * (D - w i) / D := by
        rw [div_le_div_iff₀ (by linarith) hD0]
        have := mul_nonneg (mul_nonneg (show 0 ≤ w i - (D + 1) / 2 by linarith)
          (show 0 ≤ D - w i by linarith [hwD i])) hD0.le
        linarith
      linarith
    have hpx := hU x hxU
    have hpy := hU y hyU
    -- total `≥ (U / D + θ) s' - θ D`
    have e : (D + 1) * (D - w x) / (2 * D) + (D + 1) * (D - w y) / (2 * D)
        + (θ * (3 * D - w x - w y) - 2 * D * θ)
        = ((D + 1 + 2 * D * θ) * (2 * D - w x - w y - D / 2) + (D + 1 - 2 * D * θ) * D / 2)
          / (2 * D) := by
      field_simp; ring
    have h4 : 0 ≤ ((D + 1 + 2 * D * θ) * (2 * D - w x - w y - D / 2)
        + (D + 1 - 2 * D * θ) * D / 2) / (2 * D) := by
      have h5 : 0 ≤ 2 * D * θ := by positivity
      have h6 : 0 ≤ (D + 1 + 2 * D * θ) * (2 * D - w x - w y - D / 2) :=
        mul_nonneg (by linarith) (by linarith)
      have h7 : 0 ≤ (D + 1 - 2 * D * θ) * D := mul_nonneg (by linarith) hD0.le
      exact div_nonneg (by linarith) (by linarith)
    linarith
  -- three orbitals above `D / 2`
  have hs3 : p z + ∑ i ∈ ((univ.erase x).erase y).erase z, p i = ∑ i ∈ (univ.erase x).erase y, p i :=
    Finset.add_sum_erase _ _ hzR
  have hw3 : w z + ∑ i ∈ ((univ.erase x).erase y).erase z, w i = ∑ i ∈ (univ.erase x).erase y, w i :=
    Finset.add_sum_erase _ _ hzR
  have hc3 : ((((univ : Finset ι).erase x).erase y).erase z).card = 2 * D - 1 := by
    have := Finset.card_erase_add_one hzR
    have h' : (((((univ : Finset ι).erase x).erase y).erase z).card : ℝ) + 1
        = (((univ : Finset ι).erase x).erase y).card := by exact_mod_cast this
    linarith
  by_cases hall : ∀ i ∈ ((univ.erase x).erase y).erase z, w i ≤ (D + 1) / 2
  · -- all the others are at most `U`
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (D - w x) + (D - w y) + (D - w z) := ⟨_, rfl⟩
    have hwx := hwD x
    have hwy := hwD y
    have hwz := hwD z
    have hw3' : ∑ i ∈ ((univ.erase x).erase y).erase z, w i = ρ := by linarith
    have hr := rest_bound (((univ.erase x).erase y).erase z) w p ((D + 1) / 2) θ ρ (2 * D - 1)
      (by linarith) hc3 hw3' (by linarith) (by linarith) hall h1 h2
    have hpx := h3 x (by linarith)
    have hpy := h3 y (by linarith)
    have hpz := h3 z hzD
    -- each deficit is at most `ρ / 2`
    have hq : ∀ i, D - w i ≤ ρ / 2 → (D - w i) - (D - w i) * (ρ / 2) / D ≤ w i * (D - w i) / D := by
      intro i hi
      have e : w i * (D - w i) / D = (D - w i) - (D - w i) * (D - w i) / D := by
        field_simp; ring
      rw [e]
      have : (D - w i) * (D - w i) / D ≤ (D - w i) * (ρ / 2) / D :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hi (by linarith [hwD i])) hD0.le
      linarith
    have hqx := hq x (by linarith)
    have hqy := hq y (by linarith)
    have hqz := hq z (by linarith)
    have e : (D - w x) - (D - w x) * (ρ / 2) / D + ((D - w y) - (D - w y) * (ρ / 2) / D)
        + ((D - w z) - (D - w z) * (ρ / 2) / D) = ρ - ρ ^ 2 / (2 * D) := by
      rw [hρ]; field_simp
    have h4 : ρ ^ 2 / (2 * D) ≤ ρ ^ 2 / (2 * D - 1) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by linarith)
    linarith
  · -- a fourth orbital above `U`
    push Not at hall
    obtain ⟨t, htR, ht⟩ := hall
    have hs4 : p t + ∑ i ∈ (((univ.erase x).erase y).erase z).erase t, p i
        = ∑ i ∈ ((univ.erase x).erase y).erase z, p i := Finset.add_sum_erase _ _ htR
    have hw4 : w t + ∑ i ∈ (((univ.erase x).erase y).erase z).erase t, w i
        = ∑ i ∈ ((univ.erase x).erase y).erase z, w i := Finset.add_sum_erase _ _ htR
    have hs := sum_affine_le ((((univ.erase x).erase y).erase z).erase t) w p (-1) 0 (fun i _ => by
      have := hlow' i; linarith)
    have hpx := hhalf x (by linarith)
    have hpy := hhalf y (by linarith)
    have hpz := hhalf z hzD
    have hpt := hhalf t (by linarith)
    linarith

/-- The summation lemma with a general scale `A > 0`. -/
lemma sum_scaled {ι : Type*} [Fintype ι] [DecidableEq ι] (D A F : ℝ) (hD : 5 ≤ D) (hA : 0 < A)
    (hF : 0 ≤ F) (hFA : 2 * D * F ≤ (D + 1) * A) (w g : ι → ℝ)
    (hcard : (Fintype.card ι : ℝ) = 2 * D + 2)
    (hw0 : ∀ i, 0 ≤ w i) (hwD : ∀ i, w i ≤ D) (hsum : ∑ i, w i = 3 * D)
    (h1 : ∀ i, w i ≤ 1 → A * (w i * (w i - 1)) ≤ g i)
    (h2 : ∀ i, w i ≤ (D + 1) / 2 → F * (w i - 1) ≤ g i)
    (h3 : ∀ i, D / 2 ≤ w i → A * (w i * (D - w i) / D) ≤ g i)
    (tri : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ w i + w j - D ≤ w k)
    (ker : ∀ i, ∃ k, k ≠ i ∧ w k ≤ D - w i) : 0 ≤ ∑ i, g i := by
  have h := sum_norm D (F / A) hD (by positivity)
    (by rw [← mul_div_assoc, div_le_iff₀ hA]; exact hFA) w (fun i => g i / A) hcard hw0 hwD hsum
    (fun i hi => by rw [le_div_iff₀ hA]; have := h1 i hi; linarith)
    (fun i hi => by
      rw [le_div_iff₀ hA]
      have e : F / A * (w i - 1) * A = F * (w i - 1) := by field_simp
      rw [e]; exact h2 i hi)
    (fun i hi => by rw [le_div_iff₀ hA, mul_comm]; exact h3 i hi) tri ker
  rw [← Finset.sum_div] at h
  by_contra hcon
  push Not at hcon
  have := div_neg_of_neg_of_pos hcon hA
  linarith

/-! ### Assembly -/

/-- `l h ≤ σ² h + (1 - σ)² l` when `l + h ≤ 1`. -/
lemma lh_le (σ l h : ℝ) (hl : 0 ≤ l) (hh : 0 ≤ h) (hlh : l + h ≤ 1) :
    l * h ≤ σ ^ 2 * h + (1 - σ) ^ 2 * l := by
  have h1 : 0 ≤ σ ^ 2 * h + (1 - σ) ^ 2 * l := by positivity
  have h2 := mul_nonneg h1 (show 0 ≤ 1 - (l + h) by linarith)
  have h3 := sq_nonneg (σ * h - (1 - σ) * l)
  linarith

/-- The mixed sum is at most `6 b / (2 b + 3)`. -/
lemma mixed_le {ι : Type*} [Fintype ι] (b : ℝ) (hb : 0 < b) (l h : ι → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hh : ∀ i, 0 ≤ h i) (hlh : ∀ i, l i + h i ≤ 1)
    (sl : ∑ i, l i = 3) (sh : ∑ i, h i = 2 * b) :
    (∑ i, l i * h i) * (2 * b + 3) ≤ 6 * b := by
  have h1 := Finset.sum_le_sum (s := (univ : Finset ι)) (fun i _ =>
    lh_le (3 / (2 * b + 3)) (l i) (h i) (hl i) (hh i) (hlh i))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sl, sh] at h1
  have hb3 : 0 < 2 * b + 3 := by linarith
  have e : (3 / (2 * b + 3)) ^ 2 * (2 * b) + (1 - 3 / (2 * b + 3)) ^ 2 * 3
      = 6 * b / (2 * b + 3) := by
    field_simp; ring
  rw [e, le_div_iff₀ hb3] at h1
  exact h1

/-- The scalar certificate is strictly increasing above `Y = (a+1)(b+1)/D`. -/
lemma cert_increasing (a b Y lam c12 c13 R : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hY : Y = (a + 1) * (b + 1) / (a + b + 1)) (hlam : Y < lam) (hc : c13 * (2 * b + 3) ≤ 6 * b) :
    b ^ 2 * (a + b + 1) * (Y - 1 + c12) - (b + 1) ^ 2 * (a * b + 3 * a + b) * ((2 - c13) / Y - 2) - R
      < b ^ 2 * (a + b + 1) * (lam - 1 + c12)
        - (b + 1) ^ 2 * (a * b + 3 * a + b) * ((2 - c13) / lam - 2) - R := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hD : 0 < a + b + 1 := by linarith
  have hν : 0 < a * b + 3 * a + b := by positivity
  have hYpos : 0 < Y := by rw [hY]; positivity
  have hlpos : 0 < lam := hYpos.trans hlam
  -- the key strict inequality
  have h1 : (a * b + 3 * a + b) * (a + b + 1) * (c13 - 2) < ((a + 1) * b) ^ 2 := by
    have hb3 : 0 < 2 * b + 3 := by linarith
    have h2 : (a * b + 3 * a + b) * (a + b + 1) * (c13 - 2) * (2 * b + 3)
        ≤ (a * b + 3 * a + b) * (a + b + 1) * (2 * b - 6) := by
      have : (c13 - 2) * (2 * b + 3) ≤ 2 * b - 6 := by linarith
      calc _ = (a * b + 3 * a + b) * (a + b + 1) * ((c13 - 2) * (2 * b + 3)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : (a * b + 3 * a + b) * (a + b + 1) * (2 * b - 6) < ((a + 1) * b) ^ 2 * (2 * b + 3) := by
      rcases le_total b 3 with h | h
      · have h4 : (a * b + 3 * a + b) * (a + b + 1) * (2 * b - 6) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        have h5 : 0 < ((a + 1) * b) ^ 2 * (2 * b + 3) := by positivity
        linarith
      · have h4 : a + b + 1 ≤ (a + 1) * b := by nlinarith
        have h5 : a * b + 3 * a + b ≤ (a + 1) * (b + 3) := by nlinarith
        have h6 : (a * b + 3 * a + b) * (a + b + 1) ≤ (a + 1) * (b + 3) * ((a + 1) * b) :=
          mul_le_mul h5 h4 hD.le (by positivity)
        have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 2 * b - 6 by linarith)
        have h8 : (a + 1) * (b + 3) * ((a + 1) * b) * (2 * b - 6)
            = (a + 1) ^ 2 * b * (2 * b ^ 2 - 18) := by ring
        have h9 : ((a + 1) * b) ^ 2 * (2 * b + 3) = (a + 1) ^ 2 * b * (2 * b ^ 2 + 3 * b) := by ring
        have h10 : (a + 1) ^ 2 * b * (2 * b ^ 2 - 18) < (a + 1) ^ 2 * b * (2 * b ^ 2 + 3 * b) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        linarith
    exact lt_of_mul_lt_mul_right (h2.trans_lt h3) hb3.le
  have h2 : 0 < b ^ 2 * (a + b + 1) * (Y * Y)
      + (b + 1) ^ 2 * (a * b + 3 * a + b) * (2 - c13) := by
    have e : b ^ 2 * (a + b + 1) * (Y * Y) + (b + 1) ^ 2 * (a * b + 3 * a + b) * (2 - c13)
        = (b + 1) ^ 2 * (((a + 1) * b) ^ 2
            - (a * b + 3 * a + b) * (a + b + 1) * (c13 - 2)) / (a + b + 1) := by
      rw [hY]; field_simp; ring
    rw [e]
    exact div_pos (mul_pos (by positivity) (by linarith)) hD
  have h3 : 0 < b ^ 2 * (a + b + 1) * (lam * Y)
      + (b + 1) ^ 2 * (a * b + 3 * a + b) * (2 - c13) := by
    have : b ^ 2 * (a + b + 1) * (Y * Y) ≤ b ^ 2 * (a + b + 1) * (lam * Y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlam.le hYpos.le) (by positivity)
    linarith
  have e : (b ^ 2 * (a + b + 1) * (lam - 1 + c12)
        - (b + 1) ^ 2 * (a * b + 3 * a + b) * ((2 - c13) / lam - 2) - R)
      - (b ^ 2 * (a + b + 1) * (Y - 1 + c12)
        - (b + 1) ^ 2 * (a * b + 3 * a + b) * ((2 - c13) / Y - 2) - R)
      = (lam - Y) * (b ^ 2 * (a + b + 1) * (lam * Y)
          + (b + 1) ^ 2 * (a * b + 3 * a + b) * (2 - c13)) / (lam * Y) := by
    field_simp; ring
  have h4 : 0 < (lam - Y) * (b ^ 2 * (a + b + 1) * (lam * Y)
          + (b + 1) ^ 2 * (a * b + 3 * a + b) * (2 - c13)) / (lam * Y) :=
    div_pos (mul_pos (by linarith) h3) (mul_pos hlpos hYpos)
  linarith

/-- The sum of the one-orbital functions. -/
lemma sum_G {ι : Type*} [Fintype ι] (b ω ν D : ℝ) (l h q : ι → ℝ)
    (sl : ∑ i, l i = 3) (sh : ∑ i, h i = 2 * b) :
    ∑ i, G b ω ν (D * l i) (D * h i) (q i)
      = D * (ω * D * (∑ i, l i * h i) - b ^ 2 * D * (∑ i, l i ^ 2) - ω * (2 * b) + b ^ 2 * 3
          + ν * (2 * b + b ^ 2 * 3) - ν * ∑ i, ((q i) ^ 2 * h i + (b + 1 - q i) ^ 2 * l i)) := by
  have h1 : ∀ i, G b ω ν (D * l i) (D * h i) (q i)
      = D * ω * D * (l i * h i) - D * b ^ 2 * D * (l i ^ 2) - D * ω * h i + D * b ^ 2 * l i
        + D * ν * h i + D * ν * b ^ 2 * l i
        - D * ν * ((q i) ^ 2 * h i + (b + 1 - q i) ^ 2 * l i) := by
    intro i; unfold G; ring
  rw [Finset.sum_congr rfl (fun i _ => h1 i)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, sl, sh]
  ring

/-- The constants in the exact identity at `Y`. -/
lemma const_id (a b ω Y c13 L2 : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hω : ω = b + 3 * a * (b + 1) / (a + 1)) (hY : Y = (a + 1) * (b + 1) / (a + b + 1)) :
    b ^ 2 * (a + b + 1) * (Y - 1 + (3 - L2 - c13))
      - (b + 1) ^ 2 * (a * b + 3 * a + b) * ((2 - c13) / Y - 2)
      = ω * (a + b + 1) * c13 - b ^ 2 * (a + b + 1) * L2 - ω * (2 * b) + b ^ 2 * 3
          + (a * b + 3 * a + b) * (2 * b + b ^ 2 * 3) := by
  have h1 : a + 1 ≠ 0 := by positivity
  have h2 : b + 1 ≠ 0 := by positivity
  have h3 : a + b + 1 ≠ 0 := by positivity
  rw [hω, hY]
  field_simp
  ring

/-- The one-orbital function attains its maximum on `[0, qm]`. -/
lemma exists_best (b ω ν w u qm : ℝ) (hqm : 0 ≤ qm) :
    ∃ q, 0 ≤ q ∧ q ≤ qm ∧ ∀ q', 0 ≤ q' → q' ≤ qm → G b ω ν w u q' ≤ G b ω ν w u q := by
  have hcont : ContinuousOn (fun q => G b ω ν w u q) (Set.Icc 0 qm) := by
    apply Continuous.continuousOn
    unfold G
    fun_prop
  obtain ⟨q, hq, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hqm) hcont
  exact ⟨q, hq.1, hq.2, fun q' h0 h1 => hmax ⟨h0, h1⟩⟩

/-- The hypothesis `star`, for `k_i = q_i / (b+1)` and after clearing denominators. -/
lemma star_cleared {ι : Type*} [Fintype ι] (a b s X W : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hs : s ^ 2 * (a * b + 3 * a + b) = a * (b + 2)) (l h q : ι → ℝ)
    (hst : (b * s / (b + 1)) ^ 2 * X
      ≤ (a * (b + 2) / (a + b + 1)) *
          (W + ∑ i, ((q i / (b + 1)) ^ 2 * h i + (1 - q i / (b + 1)) ^ 2 * l i))) :
    b ^ 2 * (a + b + 1) * X
      ≤ (b + 1) ^ 2 * (a * b + 3 * a + b) * W
        + (a * b + 3 * a + b) * ∑ i, ((q i) ^ 2 * h i + (b + 1 - q i) ^ 2 * l i) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b + 1 := by linarith
  have hD : 0 < a + b + 1 := by linarith
  have hν : 0 < a * b + 3 * a + b := by positivity
  have hP : 0 < a * (b + 2) := by positivity
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, ((q i) ^ 2 * h i + (b + 1 - q i) ^ 2 * l i) := ⟨_, rfl⟩
  have hT' : ∑ i, ((q i / (b + 1)) ^ 2 * h i + (1 - q i / (b + 1)) ^ 2 * l i) = T / (b + 1) ^ 2 := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
  rw [hT'] at hst
  rw [← hT]
  have h1 := mul_le_mul_of_nonneg_right hst
    (show 0 ≤ (b + 1) ^ 2 * (a + b + 1) * (a * b + 3 * a + b) by positivity)
  have e1 : (b * s / (b + 1)) ^ 2 * X * ((b + 1) ^ 2 * (a + b + 1) * (a * b + 3 * a + b))
      = (a * (b + 2)) * (b ^ 2 * (a + b + 1) * X) := by
    rw [← hs]; field_simp
  have e2 : (a * (b + 2) / (a + b + 1)) * (W + T / (b + 1) ^ 2)
        * ((b + 1) ^ 2 * (a + b + 1) * (a * b + 3 * a + b))
      = (a * (b + 2)) * ((b + 1) ^ 2 * (a * b + 3 * a + b) * W + (a * b + 3 * a + b) * T) := by
    field_simp
  rw [e1, e2] at h1
  exact le_of_mul_le_mul_left h1 hP

/-- `4/5 ≤ s ≤ 1`. -/
lemma s_facts (a b s : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ^ 2 * (a * b + 3 * a + b) = a * (b + 2)) : 4 / 5 ≤ s ∧ s ≤ 1 := by
  have hν : 0 < a * b + 3 * a + b := by positivity
  constructor
  · by_contra hcon
    push Not at hcon
    have h1 : s ^ 2 < (4 / 5) ^ 2 := pow_lt_pow_left₀ hcon hs0 (by norm_num)
    have h2 := mul_lt_mul_of_pos_right h1 hν
    have h3 : 0 ≤ (a - 2) * b := mul_nonneg (by linarith) (by linarith)
    have h4 : 0 ≤ a * b := by positivity
    linarith
  · by_contra hcon
    push Not at hcon
    have h1 : 1 ^ 2 < s ^ 2 := pow_lt_pow_left₀ hcon (by norm_num) (by norm_num)
    have h2 := mul_lt_mul_of_pos_right h1 hν
    linarith

/-- `ν (qm - 1) (2 b + 1 - qm) = b² (D - 1)`. -/
lemma qm_id (a b s : ℝ) (hs : s ^ 2 * (a * b + 3 * a + b) = a * (b + 2)) :
    (a * b + 3 * a + b) * ((1 + b * (1 - s) - 1) * (2 * b + 1 - (1 + b * (1 - s))))
      = b ^ 2 * (a + b + 1 - 1) := by
  linear_combination (-b ^ 2) * hs

/-- The value `2 ν (qm² - 1)` against the constant `E`. -/
lemma E_le (a b s ω : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs45 : 4 / 5 ≤ s) (hs1 : s ≤ 1)
    (hs : s ^ 2 * (a * b + 3 * a + b) = a * (b + 2)) (hω : 3 * b + 2 ≤ ω) :
    Ec a b ≤ b ^ 2 * (a + b + 1) + ω * (a + b + 1 - 2)
      - 2 * ((a * b + 3 * a + b) * ((1 + b * (1 - s)) ^ 2 - 1)) := by
  have hν : 0 < a * b + 3 * a + b := by positivity
  obtain ⟨N, hN⟩ : ∃ N, N = (a * b + 3 * a + b) * ((1 + b * (1 - s)) ^ 2 - 1) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by
    have h1 : 0 ≤ b * (1 - s) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ (1 + b * (1 - s)) ^ 2 - 1 := by nlinarith
    rw [hN]; exact mul_nonneg hν.le h2
  have hid : (2 * N + 2 * b ^ 2 * (a + b)) * (1 + s) = 4 * b * (b + 1) * (a + b) := by
    rw [hN]
    linear_combination (-4 * b - 2 * b ^ 2 * (1 - s)) * hs
  have hM0 : 0 ≤ 2 * N + 2 * b ^ 2 * (a + b) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (show 9 / 5 ≤ 1 + s by linarith) hM0
  have h2 : (3 * b + 2) * (a + b + 1 - 2) ≤ ω * (a + b + 1 - 2) :=
    mul_le_mul_of_nonneg_right hω (by linarith)
  rw [← hN]
  unfold Ec
  linarith

end YangRDM.Scalar

namespace YangRDM
open Finset

set_option linter.unusedVariables false in
/-- The real inequality behind the induction step of the three-particle bound. -/
theorem scalar_main {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b s : ℝ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hs0 : 0 ≤ s)
    (hs : s ^ 2 * (a * b + 3 * a + b) = a * (b + 2))
    (hcard : (Fintype.card ι : ℝ) = 2 * (a + b + 1) + 2)
    (l h : ι → ℝ) (hl : ∀ i, 0 ≤ l i) (hh : ∀ i, 0 ≤ h i) (hlh : ∀ i, l i + h i ≤ 1)
    (sl : ∑ i, l i = 3) (sh : ∑ i, h i = 2 * b)
    (tri : ∀ i j, i ≠ j → ∃ k, k ≠ i ∧ k ≠ j ∧ l i + l j - 1 ≤ l k)
    (ker : ∀ i, ∃ k, k ≠ i ∧ l k ≤ 1 - l i)
    (lam : ℝ) (hlam : 0 < lam)
    (star : ∀ k : ι → ℝ, (∀ i, 0 ≤ k i) → (∀ i, b * s / (b + 1) ≤ 1 - k i) →
      (b * s / (b + 1)) ^ 2 * (lam - 1 + ∑ i, l i * (1 - l i - h i))
        ≤ (a * (b + 2) / (a + b + 1)) *
          ((2 - ∑ i, l i * h i) / lam - 2 + ∑ i, ((k i) ^ 2 * h i + (1 - k i) ^ 2 * l i))) :
    lam ≤ (a + 1) * (b + 1) / (a + b + 1) := by
  by_contra hcon
  push Not at hcon
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b + 1 := by linarith
  obtain ⟨hs45, hs1⟩ := Scalar.s_facts a b s ha hb hs0 hs
  -- parameters
  obtain ⟨ω, hω⟩ : ∃ ω, ω = b + 3 * a * (b + 1) / (a + 1) := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = a * b + 3 * a + b := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = a + b + 1 := ⟨_, rfl⟩
  obtain ⟨qm, hqm⟩ : ∃ qm, qm = 1 + b * (1 - s) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = b * (ω - b) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = min (b ^ 2 * D) (Scalar.Ec a b) := ⟨_, rfl⟩
  have hω3 := Scalar.par_ge a b ω ha hb hω
  have hων : ω < ν := by rw [hν]; exact Scalar.par_lt a b ω ha hb hω
  have hω0 : 0 < ω := by linarith
  have hν0 : 0 < ν := hω0.trans hων
  have hD5 : 5 ≤ D := by rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  have hF0 : 0 < F := by rw [hF]; exact mul_pos hb0 (by linarith)
  have hqm1 : 1 ≤ qm := by
    rw [hqm]; have := mul_nonneg hb0.le (show 0 ≤ 1 - s by linarith); linarith
  have hqmν : ν * ((qm - 1) * (2 * b + 1 - qm)) = b ^ 2 * (D - 1) := by
    rw [hν, hqm, hD]; exact Scalar.qm_id a b s hs
  have hdisc : ω ^ 2 * D ≤ 4 * F * ν := by
    rw [hD, hF, hν]; exact Scalar.par_disc a b ω ha hb hω
  have hsmall : 2 * (b + 1) * ω * (2 * ν - ω) ≤ (6 * b ^ 2 + ω) * (4 * ν - 3 * ω) := by
    rw [hν]; exact Scalar.par_small a b ω ha hb hω
  have hA1 : A ≤ b ^ 2 * D := by rw [hA]; exact min_le_left _ _
  have hA2 : A ≤ b ^ 2 * D + ω * (D - 2) - 2 * (ν * (qm ^ 2 - 1)) := by
    refine (show A ≤ Scalar.Ec a b by rw [hA]; exact min_le_right _ _).trans ?_
    rw [hD, hν, hqm]; exact Scalar.E_le a b s ω ha hb hs45 hs1 hs hω3
  have hA5 : 5 * b ^ 2 ≤ A := by
    rw [hA]
    refine le_min ?_ (Scalar.par_E a b ha hb)
    have := mul_le_mul_of_nonneg_left hD5 (sq_nonneg b)
    linarith
  have hA0 : 0 < A := by have : 0 < b ^ 2 := by positivity
                         linarith
  have hFA : 2 * D * F ≤ (D + 1) * A := by
    rcases min_choice (b ^ 2 * D) (Scalar.Ec a b) with hm | hm
    · rw [hA, hm]
      have h1 := Scalar.par_slope1 a b ω ha hb hω
      rw [← hF, ← hD] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hD0.le
      linarith
    · rw [hA, hm]
      have h1 := Scalar.par_slope2 a b ω ha hb hω
      rw [← hF, ← hD] at h1
      exact h1
  -- the maximisers
  have hbest : ∀ i, ∃ q, 0 ≤ q ∧ q ≤ qm ∧ ∀ q', 0 ≤ q' → q' ≤ qm →
      Scalar.G b ω ν (D * l i) (D * h i) q' ≤ Scalar.G b ω ν (D * l i) (D * h i) q :=
    fun i => Scalar.exists_best b ω ν (D * l i) (D * h i) qm (by linarith)
  choose q hq0 hqle hqmax using hbest
  have hw0 : ∀ i, 0 ≤ D * l i := fun i => mul_nonneg hD0.le (hl i)
  have hu0 : ∀ i, 0 ≤ D * h i := fun i => mul_nonneg hD0.le (hh i)
  have hwu : ∀ i, D * l i + D * h i ≤ D := by
    intro i
    have := mul_le_mul_of_nonneg_left (hlh i) hD0.le
    linarith
  -- the sum is nonnegative
  have hsum : 0 ≤ ∑ i, Scalar.G b ω ν (D * l i) (D * h i) (q i) := by
    refine Scalar.sum_scaled D A F hD5 hA0 hF0.le hFA (fun i => D * l i) _
      (by rw [hcard, hD]) hw0 (fun i => by linarith [hu0 i, hwu i])
      (by rw [← Finset.mul_sum, sl]; ring) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      obtain ⟨q', h0, h1, h2⟩ := Scalar.one_small b ω ν A (D * l i) (D * h i) hω0 hων hA5 hsmall
        (hw0 i) hi
      exact h2.trans (hqmax i q' h0 (h1.trans hqm1))
    · intro i hi
      obtain ⟨q', h0, h1, h2⟩ := Scalar.one_mid b ω ν D A F (D * l i) (D * h i) qm hb0.le
        (by linarith) hω0.le hν0.le hF hF0 hqm1 hqmν hdisc hA1 hA2 hFA (hw0 i) (hu0 i) (hwu i) hi
      exact h2.trans (hqmax i q' h0 h1)
    · intro i hi
      exact (Scalar.one_large b ω ν D A (D * l i) (D * h i) qm hD0 hω0.le hν0.le hqm1 hqmν hA1 hA2
        hi (hu0 i) (hwu i)).trans (hqmax i qm (by linarith) le_rfl)
    · intro i j hij
      obtain ⟨k, hki, hkj, hk⟩ := tri i j hij
      refine ⟨k, hki, hkj, ?_⟩
      have := mul_le_mul_of_nonneg_left hk hD0.le
      linarith
    · intro i
      obtain ⟨k, hki, hk⟩ := ker i
      refine ⟨k, hki, ?_⟩
      have := mul_le_mul_of_nonneg_left hk hD0.le
      linarith
  rw [Scalar.sum_G b ω ν D l h q sl sh] at hsum
  -- the hypothesis at `k = q / (b + 1)`
  have hst := star (fun i => q i / (b + 1)) (fun i => div_nonneg (hq0 i) hb1.le) (fun i => by
    rw [div_le_iff₀ hb1]
    have e : (1 - q i / (b + 1)) * (b + 1) = b + 1 - q i := by field_simp
    rw [e]
    have h1 := hqle i
    rw [hqm] at h1
    linarith)
  have hst' := Scalar.star_cleared a b s _ _ ha hb hs l h q hst
  -- the certificate at `Y` and above it
  have hc := Scalar.mixed_le b hb0 l h hl hh hlh sl sh
  have hinc := Scalar.cert_increasing a b ((a + 1) * (b + 1) / (a + b + 1)) lam
    (∑ i, l i * (1 - l i - h i)) (∑ i, l i * h i)
    ((a * b + 3 * a + b) * ∑ i, ((q i) ^ 2 * h i + (b + 1 - q i) ^ 2 * l i)) ha hb rfl hcon hc
  have hc12 : ∑ i, l i * (1 - l i - h i) = 3 - ∑ i, l i ^ 2 - ∑ i, l i * h i := by
    rw [← sl, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hid := Scalar.const_id a b ω ((a + 1) * (b + 1) / (a + b + 1)) (∑ i, l i * h i)
    (∑ i, l i ^ 2) ha hb hω rfl
  rw [← hc12, ← hν, ← hD] at hid
  rw [← hν, ← hD] at hinc hst'
  have hpos := nonneg_of_mul_nonneg_right hsum hD0
  linarith

end YangRDM
