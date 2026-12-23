import YangRDM.Holes
import YangRDM.SixB

/-!
# The bound for three particles, for any representation of the anticommutation relations
with a one-dimensional zero-particle sector
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

variable {a : ι → (H →ₗ[ℂ] H)} {Ω : H}

/-- the conjectured value `(n-1)(m-n+1)/(m-1)` -/
noncomputable def Y3 (n m : ℕ) : ℝ := ((n : ℝ) - 1) * ((m : ℝ) - n + 1) / ((m : ℝ) - 1)

theorem vac_rot (v : Vac a Ω) {U : ι → ι → ℂ}
    (hU : ∀ i j, ∑ p, (starRingEnd ℂ) (U p i) * U p j = if i = j then 1 else 0) : Vac (rotA U a) Ω where
  norm := v.norm
  sec := num_rot' hU v.sec
  span x hx := v.span x (by unfold Sec at *; rwa [num_rot hU] at hx)

/-- For `2 ≤ n ≤ m`, every cubic annihilator restricted to `2n` particles in `2m` orbitals has squared
norm at most `(n-1)(m-n+1)/(m-1)` times the squared norm of its three-form. -/
theorem bd_main {m : ℕ} (hcard : Fintype.card ι = 2 * m) : ∀ n : ℕ, 2 ≤ n → n ≤ m →
    ∀ (a : ι → (H →ₗ[ℂ] H)) (Ω : H), CAR a → Vac a Ω → Bd a (2 * n) (Y3 n m) := by
  have heven : Even (Fintype.card ι) := ⟨m, by rw [hcard]; ring⟩
  have hcardR : (Fintype.card ι : ℝ) = 2 * m := by rw [hcard]; push_cast; ring
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro h2 hnm a Ω h v
    have hnmR : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    rcases Nat.lt_or_ge n 2 with hn | hn
    · -- four particles
      have hn1 : n = 1 := by omega
      subst hn1
      have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hnm
      have hm : (m : ℝ) - 1 ≠ 0 := by intro h0; linarith
      have : Y3 (1 + 1) m = 1 := by unfold Y3; push_cast; field_simp; ring
      rw [this]
      have h4 := bd_four h
      push_cast; norm_num; exact h4
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rcases Nat.lt_or_ge (n + 1) m with hlt | hge
    swap
    · -- all orbitals filled
      have hm : m = n + 1 := by omega
      subst hm
      have h0 : (n : ℝ) ≠ 0 := by linarith
      have : Y3 (n + 1) (n + 1) = 1 := by
        unfold Y3; push_cast
        rw [show (n : ℝ) + 1 - 1 = n by ring, show (n : ℝ) + 1 - (n + 1) + 1 = 1 by ring, mul_one,
          div_self h0]
      rw [this]
      exact bd_full h (by rw [hcardR])
    rcases Nat.eq_or_lt_of_le hn with hn2 | hn3
    · -- six particles
      subst hn2
      have hmR : (4 : ℝ) ≤ m := by exact_mod_cast hlt
      have : Y3 (2 + 1) m = 2 * (((m : ℝ) - 3) + 1) / (((m : ℝ) - 3) + 2) := by
        unfold Y3; push_cast; congr 1 <;> ring
      rw [this]
      have h6 := bd_six h v (e := (m : ℝ) - 3) (by linarith) (by rw [hcardR]; ring)
      have e : (2 * ((2 + 1 : ℕ) : ℝ)) = 6 := by push_cast; norm_num
      rw [e]; exact h6
    have hn3R : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    rcases Nat.eq_or_lt_of_le hlt with hm2 | hm3
    · -- two holes
      have hmR : (m : ℝ) = n + 2 := by rw [← hm2]; push_cast; ring
      have hD : (m : ℝ) - 1 ≠ 0 := by linarith
      have : Y3 (n + 1) m = 2 - 2 / ((m : ℝ) - 1) := by
        unfold Y3; push_cast; field_simp; rw [hmR]; ring
      rw [this]
      exact bd_two_holes h (by linarith) (by rw [hcardR]; ring) heven (by rw [hcardR, hmR]; push_cast; ring)
    · -- the general step
      have hmR : (n : ℝ) + 3 ≤ m := by exact_mod_cast hm3
      have hD : (m : ℝ) - 1 ≠ 0 := by linarith
      have e1 : Y3 (n + 1) m = (((n : ℝ) - 1) + 1) * (((m : ℝ) - n - 1) + 1) / (((n : ℝ) - 1) + ((m : ℝ) - n - 1) + 1) := by
        unfold Y3; push_cast; congr 1 <;> ring
      rw [e1]
      refine step_general (by linarith) (by linarith) (by rw [hcardR]; ring) heven (by push_cast; ring) h ?_
      intro U hU hU'
      have h3 := ih hn (by omega) (rotA U a) Ω (car_rot h hU') (vac_rot v hU)
      have e2 : Y3 n m = ((n : ℝ) - 1) * (((m : ℝ) - n - 1) + 2) / (((n : ℝ) - 1) + ((m : ℝ) - n - 1) + 1) := by
        unfold Y3; congr 1 <;> ring
      have e3 : (2 * ((n + 1 : ℕ) : ℝ)) - 2 = 2 * n := by push_cast; ring
      rw [e3, ← e2]; exact h3

end YangRDM
