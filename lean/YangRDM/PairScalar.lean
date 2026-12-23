import Mathlib

/-!
# The symmetric form of Yang's value, and the scalar inequality for one pair of orbitals

`fF a b c = (a+b)! (a+c)! (b+c)! / (a! b! c! (a+b+c)!)` is symmetric and increasing.
-/

namespace YangRDM

/-- Yang's value as a function of `a = ⌊K/2⌋`, `b = ⌊(N-K)/2⌋`, `c = ⌊(M-N)/2⌋`. -/
noncomputable def fF (a b c : ℕ) : ℝ :=
  (((a + b).factorial : ℝ) * (a + c).factorial * (b + c).factorial)
    / ((a.factorial : ℝ) * b.factorial * c.factorial * (a + b + c).factorial)

theorem fF_pos (a b c : ℕ) : 0 < fF a b c := by unfold fF; positivity

theorem fF_swap12 (a b c : ℕ) : fF a b c = fF b a c := by
  unfold fF; rw [add_comm a b]; congr 1 <;> ring

theorem fF_swap23 (a b c : ℕ) : fF a b c = fF a c b := by
  unfold fF; rw [add_comm b c, show a + b + c = a + c + b by ring]; congr 1 <;> ring

theorem fF_swap13 (a b c : ℕ) : fF a b c = fF c b a := by
  rw [fF_swap12, fF_swap23, fF_swap12]

theorem fF_succ (a b c : ℕ) :
    fF a b c * (((a : ℝ) + 1 + b) * ((a : ℝ) + 1 + c)) = fF (a + 1) b c * (((a : ℝ) + 1) * ((a : ℝ) + b + c + 1)) := by
  have f : ∀ x : ℕ, (x.factorial : ℝ) ≠ 0 := fun x => by exact_mod_cast x.factorial_ne_zero
  have h1 := f a; have h2 := f b; have h3 := f c; have h4 := f (a + b + c)
  have h5 : (a : ℝ) + 1 ≠ 0 := by positivity
  have h6 : (a : ℝ) + b + c + 1 ≠ 0 := by positivity
  unfold fF
  rw [show a + 1 + b = (a + b) + 1 by ring, show a + 1 + c = (a + c) + 1 by ring,
    show a + b + 1 + c = (a + b + c) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ a,
    Nat.factorial_succ (a + b + c)]
  push_cast
  field_simp
  ring

theorem fF_le_succ (a b c : ℕ) : fF a b c ≤ fF (a + 1) b c := by
  have h1 := fF_succ a b c
  have h2 := fF_pos a b c
  have h3 : ((a : ℝ) + 1) * ((a : ℝ) + b + c + 1) ≤ ((a : ℝ) + 1 + b) * ((a : ℝ) + 1 + c) := by
    have : (0 : ℝ) ≤ (b : ℝ) * c := by positivity
    linarith
  have h4 : 0 < ((a : ℝ) + 1) * ((a : ℝ) + b + c + 1) := by positivity
  have h5 : fF a b c * (((a : ℝ) + 1) * ((a : ℝ) + b + c + 1)) ≤ fF (a + 1) b c * (((a : ℝ) + 1) * ((a : ℝ) + b + c + 1)) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_left h3 h2.le
  exact le_of_mul_le_mul_right h5 h4

theorem fF_mono1 {a a' : ℕ} (h : a ≤ a') (b c : ℕ) : fF a b c ≤ fF a' b c :=
  monotone_nat_of_le_succ (f := fun x => fF x b c) (fun x => fF_le_succ x b c) h

theorem fF_mono {a a' b b' c c' : ℕ} (h1 : a ≤ a') (h2 : b ≤ b') (h3 : c ≤ c') : fF a b c ≤ fF a' b' c' := by
  refine (fF_mono1 h1 b c).trans ?_
  rw [fF_swap12 a' b c, fF_swap12 a' b' c']
  refine (fF_mono1 h2 a' c).trans ?_
  rw [fF_swap13 b' a' c, fF_swap13 b' a' c']
  exact fF_mono1 h3 a' b'

/-- the ratio `F(a-1,b,c) / F(a,b,c)`, equal to `0` for `a = 0` -/
noncomputable def rr (a b c : ℕ) : ℝ := (a : ℝ) * ((a : ℝ) + b + c) / (((a : ℝ) + b) * ((a : ℝ) + c))

theorem rr_nonneg (a b c : ℕ) : 0 ≤ rr a b c := by unfold rr; positivity

theorem rr_le_one (a b c : ℕ) : rr a b c ≤ 1 := by
  unfold rr
  refine div_le_one_of_le₀ ?_ (by positivity)
  have : (0 : ℝ) ≤ (b : ℝ) * c := by positivity
  linarith

theorem rr_zero (b c : ℕ) : rr 0 b c = 0 := by unfold rr; simp

theorem fF_pred (a b c : ℕ) : fF a b c = rr (a + 1) b c * fF (a + 1) b c := by
  have h1 := fF_succ a b c
  have h2 : ((a : ℝ) + 1 + b) * ((a : ℝ) + 1 + c) ≠ 0 := by positivity
  unfold rr
  push_cast
  rw [div_mul_eq_mul_div, eq_div_iff h2, h1]
  ring

theorem rr_swap (a b c : ℕ) : rr a b c = rr a c b := by unfold rr; congr 1 <;> ring

/-- weighted arithmetic-geometric mean -/
theorem amgm {α β t P Q : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (ht : 0 ≤ t) (h : t ^ 2 = α * β) :
    2 * t * (P * Q) ≤ α * P ^ 2 + β * Q ^ 2 := by
  have h1 : t = √α * √β := by
    rw [← Real.sqrt_mul hα, ← h, Real.sqrt_sq ht]
  have h2 := sq_nonneg (√α * P - √β * Q)
  have h3 := Real.sq_sqrt hα
  have h4 := Real.sq_sqrt hβ
  rw [h1]
  nlinarith

/-- **The scalar inequality for one pair.** -/
theorem pair_scalar (a b c : ℕ) {A B C F p q r s : ℝ} (hF : 0 ≤ F) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (hA : A ^ 2 ≤ rr c a b * F * (p ^ 2 * r ^ 2)) (hB : B ^ 2 ≤ rr a b c * F * (q ^ 2 * s ^ 2))
    (hC : C ^ 2 ≤ rr b a c * F * (p ^ 2 * s ^ 2)) :
    (A + B) ^ 2 + C ^ 2 ≤ F * ((p ^ 2 + q ^ 2) * (r ^ 2 + s ^ 2)) := by
  have up : ∀ {x y z : ℕ} {W : ℝ}, 0 ≤ W → rr x y z * F * W ≤ F * W := by
    intro x y z W hW
    have h1 := mul_le_mul_of_nonneg_right (rr_le_one x y z) (mul_nonneg hF hW)
    linarith
  have n1 : 0 ≤ F * (p ^ 2 * r ^ 2) := by positivity
  have n2 : 0 ≤ F * (q ^ 2 * s ^ 2) := by positivity
  have n3 : 0 ≤ F * (p ^ 2 * s ^ 2) := by positivity
  have n4 : 0 ≤ F * (q ^ 2 * r ^ 2) := by positivity
  rcases Nat.eq_zero_or_pos a with ha | ha
  · subst ha
    rw [rr_zero, zero_mul, zero_mul] at hB
    have hB' : B = 0 := by nlinarith
    have h1 := hA.trans (up (by positivity))
    have h2 := hC.trans (up (by positivity))
    rw [hB', add_zero]
    linarith
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    rw [rr_zero, zero_mul, zero_mul] at hA
    have hA' : A = 0 := by nlinarith
    have h1 := hB.trans (up (by positivity))
    have h2 := hC.trans (up (by positivity))
    rw [hA', zero_add]
    linarith
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hb' : (0 : ℝ) ≤ b := by positivity
  have hab : (0 : ℝ) < a + b := by linarith
  have hbc : (0 : ℝ) < b + c := by linarith
  have hac : (0 : ℝ) < a + c := by linarith
  -- the three complements
  have e1 : 1 - rr c a b = a * b / ((a + c) * (b + c)) := by
    unfold rr
    have : (c : ℝ) + a ≠ 0 := by linarith
    have : (c : ℝ) + b ≠ 0 := by linarith
    field_simp; ring
  have e2 : 1 - rr a b c = b * c / ((a + b) * (a + c)) := by unfold rr; field_simp; ring
  have e3 : 1 - rr b a c = a * c / ((a + b) * (b + c)) := by
    unfold rr
    have : (b : ℝ) + a ≠ 0 := by linarith
    field_simp; ring
  have e4 : rr c a b * rr a b c = a * c / ((a + b) * (b + c)) * ((a + b + c) / (a + c)) ^ 2 := by
    unfold rr
    have : (c : ℝ) + a ≠ 0 := by linarith
    have : (c : ℝ) + b ≠ 0 := by linarith
    field_simp; ring
  obtain ⟨z, hz⟩ : ∃ z, z = √((a : ℝ) * c / ((a + b) * (b + c))) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; exact Real.sqrt_nonneg _
  have hz2 : z ^ 2 = a * c / ((a + b) * (b + c)) := by rw [hz]; exact Real.sq_sqrt (by positivity)
  -- `A B ≤ z (a+b+c)/(a+c) F p q r s`
  have h1 : A * B ≤ z * ((a + b + c) / (a + c)) * F * (p * r * (q * s)) := by
    have hrhs : 0 ≤ z * ((a + b + c) / (a + c)) * F * (p * r * (q * s)) := by positivity
    refine abs_le_of_sq_le_sq' ?_ hrhs |>.2
    calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
      _ ≤ (rr c a b * F * (p ^ 2 * r ^ 2)) * (rr a b c * F * (q ^ 2 * s ^ 2)) :=
          mul_le_mul hA hB (sq_nonneg _) (by have := rr_nonneg c a b; positivity)
      _ = (rr c a b * rr a b c) * (F * (p * r * (q * s))) ^ 2 := by ring
      _ = _ := by rw [e4, ← hz2]; ring
  have h2 := amgm (α := 1 - rr c a b) (β := 1 - rr a b c) (t := z * (b / (a + c))) (P := p * r) (Q := q * s)
    (by linarith [rr_le_one c a b]) (by linarith [rr_le_one a b c]) (by positivity) (by
      rw [e1, e2, mul_pow, hz2]; field_simp)
  have h3 := amgm (α := 1 - rr b a c) (β := 1) (t := z) (P := p * s) (Q := q * r)
    (by linarith [rr_le_one b a c]) zero_le_one hz0 (by rw [e3, hz2, mul_one])
  have h4 : (a + b + c : ℝ) / (a + c) = b / (a + c) + 1 := by field_simp; ring
  rw [h4] at h1
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hF
  nlinarith

end YangRDM
