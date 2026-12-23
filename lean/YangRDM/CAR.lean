import Mathlib

/-!
# Operator identities for a cubic fermionic annihilator

`a i` are elements of a star algebra over `ℂ` satisfying the canonical anticommutation relations,
`c` is an antisymmetric three-index tensor, and
`B i j = ∑ k, c i j k a k`, `A i = (1/2) ∑ j, a j B i j`, `T = (1/3) ∑ i, a i A i`
(so `T = (1/6) ∑ c i j k a i a j a k`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [StarModule ℂ 𝒜]

/-- Canonical anticommutation relations. -/
structure CAR (a : ι → 𝒜) : Prop where
  anti : ∀ i j, a i * a j + a j * a i = 0
  car : ∀ i j, a i * star (a j) + star (a j) * a i = if i = j then 1 else 0

/-- Totally antisymmetric three-index tensors. -/
structure Asym (c : ι → ι → ι → ℂ) : Prop where
  h12 : ∀ i j k, c i j k = - c j i k
  h23 : ∀ i j k, c i j k = - c i k j

noncomputable def opB (c : ι → ι → ι → ℂ) (a : ι → 𝒜) (i j : ι) : 𝒜 := ∑ k, c i j k • a k
noncomputable def opA (c : ι → ι → ι → ℂ) (a : ι → 𝒜) (i : ι) : 𝒜 := (1 / 2 : ℂ) • ∑ j, a j * opB c a i j
noncomputable def opT (c : ι → ι → ι → ℂ) (a : ι → 𝒜) : 𝒜 := (1 / 3 : ℂ) • ∑ i, a i * opA c a i

variable {a : ι → 𝒜} {c : ι → ι → ι → ℂ}

theorem Asym.rot (hc : Asym c) (i j k : ι) : c i j k = c j k i := by
  rw [hc.h12, hc.h23, neg_neg]
theorem Asym.h13 (hc : Asym c) (i j k : ι) : c i j k = - c k j i := by
  rw [hc.h12, hc.h23 j i k, neg_neg, hc.h12 j k i]

theorem CAR.swap (h : CAR a) (i j : ι) : a i * a j = - (a j * a i) :=
  eq_neg_of_add_eq_zero_left (h.anti i j)
theorem CAR.swap' (h : CAR a) (i j : ι) :
    a i * star (a j) = (if i = j then 1 else 0) - star (a j) * a i :=
  eq_sub_of_add_eq (h.car i j)

theorem opB_neg (hc : Asym c) (i j : ι) : opB c a i j = - opB c a j i := by
  simp only [opB, ← Finset.sum_neg_distrib, ← neg_smul]
  exact Finset.sum_congr rfl fun k _ => by rw [hc.h12 i j k]

theorem star_opB (i j : ι) : star (opB c a i j) = ∑ k, (starRingEnd ℂ) (c i j k) • star (a k) := by
  simp [opB, star_sum, star_smul]

theorem star_opA (i : ι) :
    star (opA c a i) = (1 / 2 : ℂ) • ∑ j, star (opB c a i j) * star (a j) := by
  simp [opA, star_sum, star_smul, star_mul]

theorem star_opT : star (opT c a) = (1 / 3 : ℂ) • ∑ i, star (opA c a i) * star (a i) := by
  simp [opT, star_sum, star_smul, star_mul]

/-! ### annihilators among themselves -/

theorem a_opB (h : CAR a) (l i j : ι) : a l * opB c a i j = - (opB c a i j * a l) := by
  simp only [opB, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib, mul_smul_comm,
    smul_mul_assoc, ← smul_neg]
  exact Finset.sum_congr rfl fun k _ => by rw [h.swap l k]

theorem a_opA (h : CAR a) (l i : ι) : a l * opA c a i = opA c a i * a l := by
  simp only [opA, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h.swap l j, neg_mul, mul_assoc, a_opB h, mul_neg, neg_neg, mul_assoc]

theorem a_opT (h : CAR a) (l : ι) : a l * opT c a = - (opT c a * a l) := by
  simp only [opT, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, h.swap l j, neg_mul, mul_assoc, a_opA h, mul_assoc]

theorem opT_opB (h : CAR a) (i j : ι) : opT c a * opB c a i j = - (opB c a i j * opT c a) := by
  conv_lhs => rw [opB]
  conv_rhs => rw [opB]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← smul_neg]
  exact Finset.sum_congr rfl fun k _ => by rw [a_opT h, neg_neg]

theorem opT_opA (h : CAR a) (i : ι) : opT c a * opA c a i = opA c a i * opT c a := by
  conv_lhs => rw [opA]
  conv_rhs => rw [opA]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : opT c a * a j = - (a j * opT c a) := by rw [a_opT h, neg_neg]
  rw [← mul_assoc, h1, neg_mul, mul_assoc, opT_opB h, mul_neg, neg_neg, mul_assoc]

theorem opT_sq (h : CAR a) : opT c a * opT c a = 0 := by
  have h1 : opT c a * opT c a = - (opT c a * opT c a) := by
    conv_lhs => rw [show opT c a * opT c a = opT c a * ((1 / 3 : ℂ) • ∑ i, a i * opA c a i) from rfl]
    conv_rhs => rw [show opT c a * opT c a = ((1 / 3 : ℂ) • ∑ i, a i * opA c a i) * opT c a from rfl]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, ← smul_neg,
      ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : opT c a * a j = - (a j * opT c a) := by rw [a_opT h, neg_neg]
    rw [← mul_assoc, h1, neg_mul, mul_assoc, opT_opA h, mul_assoc]
  have h2 : (2 : ℂ) • (opT c a * opT c a) = 0 := by
    rw [two_smul]; nth_rewrite 1 [h1]; exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### one creation operator -/

theorem opB_star (h : CAR a) (i j l : ι) :
    opB c a i j * star (a l) = c i j l • (1 : 𝒜) - star (a l) * opB c a i j := by
  simp only [opB, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, h.swap', smul_sub,
    Finset.sum_sub_distrib]
  congr 1
  simp

theorem opA_star (h : CAR a) (hc : Asym c) (i l : ι) :
    opA c a i * star (a l) = star (a l) * opA c a i - opB c a i l := by
  have key : ∀ j, a j * opB c a i j * star (a l)
      = c i j l • a j - (if j = l then 1 else 0) * opB c a i j + star (a l) * (a j * opB c a i j) := by
    intro j
    rw [mul_assoc, opB_star h, mul_sub, ← mul_assoc (a j), h.swap' j l, sub_mul]
    simp only [mul_smul_comm, mul_one, mul_assoc]
    abel
  have e1 : ∑ j, c i j l • a j = - opB c a i l := by
    simp only [opB, ← Finset.sum_neg_distrib, ← neg_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [hc.h23 i k l]
  have e2 : ∑ j, (if j = l then (1 : 𝒜) else 0) * opB c a i j = opB c a i l := by
    simp [ite_mul]
  simp only [opA, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, key, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, e1, e2, ← Finset.mul_sum]
  rw [smul_add, add_comm, sub_eq_add_neg, sub_eq_add_neg]
  congr 1
  rw [← two_smul ℂ, smul_smul]
  norm_num

theorem opT_star (h : CAR a) (hc : Asym c) (l : ι) :
    opT c a * star (a l) = opA c a l - star (a l) * opT c a := by
  have key : ∀ i, a i * opA c a i * star (a l)
      = (if i = l then 1 else 0) * opA c a i - star (a l) * (a i * opA c a i) - a i * opB c a i l := by
    intro i
    rw [mul_assoc, opA_star h hc, mul_sub, ← mul_assoc (a i), h.swap' i l, sub_mul]
    simp only [mul_assoc]
  have e1 : ∑ i, a i * opB c a i l = - ((2 : ℂ) • opA c a l) := by
    rw [opA, smul_smul]
    norm_num
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [opB_neg hc k l, mul_neg]
  have e2 : ∑ i, (if i = l then (1 : 𝒜) else 0) * opA c a i = opA c a l := by simp [ite_mul]
  simp only [opT, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, key, Finset.sum_sub_distrib, e1, e2,
    ← Finset.mul_sum]
  rw [sub_neg_eq_add, sub_add_eq_add_sub, smul_sub]
  congr 1
  rw [show opA c a l + (2 : ℂ) • opA c a l = (3 : ℂ) • opA c a l by
    rw [show (3 : ℂ) = 1 + 2 by norm_num, add_smul, one_smul], smul_smul]
  norm_num

/-! ### the two quadratic identities -/

theorem opT_star_opB (h : CAR a) (hc : Asym c) (i j : ι) :
    opT c a * star (opB c a i j)
      = (∑ k, (starRingEnd ℂ) (c i j k) • opA c a k) - star (opB c a i j) * opT c a := by
  rw [star_opB]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, opT_star h hc, smul_sub,
    Finset.sum_sub_distrib]

theorem sum_star_opB (hc : Asym c) (j : ι) :
    ∑ i, star (opB c a i j) * star (a i) = - ((2 : ℂ) • star (opA c a j)) := by
  rw [star_opA, smul_smul]
  norm_num
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by rw [opB_neg hc k j, star_neg, neg_mul]

theorem opT_star_opA (h : CAR a) (hc : Asym c) (i : ι) :
    opT c a * star (opA c a i) = star (opA c a i) * opT c a
      - (∑ j, star (opB c a i j) * opA c a j)
      - (1 / 2 : ℂ) • ∑ j, ∑ k, (starRingEnd ℂ) (c i j k) • opB c a k j := by
  have key : ∀ j, opT c a * (star (opB c a i j) * star (a j))
      = (∑ k, (starRingEnd ℂ) (c i j k) • (star (a j) * opA c a k))
        - (∑ k, (starRingEnd ℂ) (c i j k) • opB c a k j)
        - star (opB c a i j) * opA c a j + star (opB c a i j) * star (a j) * opT c a := by
    intro j
    rw [← mul_assoc, opT_star_opB h hc, sub_mul, mul_assoc (star _), opT_star h hc, mul_sub]
    simp only [Finset.sum_mul, smul_mul_assoc, opA_star h hc, smul_sub, Finset.sum_sub_distrib,
      mul_assoc]
    abel
  have e1 : ∑ j, ∑ k, (starRingEnd ℂ) (c i j k) • (star (a j) * opA c a k)
      = - ∑ j, star (opB c a i j) * opA c a j := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_opB, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hc.h23 i j k, map_neg, neg_smul, smul_mul_assoc]
  conv_lhs => rw [star_opA]
  conv_rhs => rw [star_opA]
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, key,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, e1]
  have : ∀ X Y Z : 𝒜, (1 / 2 : ℂ) • (-X - Y - X + Z) = (1 / 2 : ℂ) • Z - X - (1 / 2 : ℂ) • Y := by
    intro X Y Z
    have h2 : X = (1 / 2 : ℂ) • X + (1 / 2 : ℂ) • X := by rw [← add_smul]; norm_num
    conv_rhs => rw [h2]
    simp only [smul_add, smul_sub, smul_neg]
    abel
  exact this _ _ _

/-- squared norm of the three-form: `(1/6) ∑ |c i j k|²`, as a complex number -/
noncomputable def nsqC (c : ι → ι → ι → ℂ) : ℂ :=
  (1 / 6 : ℂ) * ∑ i, ∑ j, ∑ k, (starRingEnd ℂ) (c i j k) * c i j k

theorem opB_star_opB (hc : Asym c) :
    ∑ i, ∑ j, star (opB c a i j) * opB c a j i = - ∑ i, ∑ j, star (opB c a i j) * opB c a i j := by
  simp only [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [opB_neg hc j i, mul_neg]

/-- `T T* + T* T = |c|² - (1/2) ∑ B* B + ∑ A* A`. -/
theorem anticomm_opT (h : CAR a) (hc : Asym c) :
    opT c a * star (opT c a) + star (opT c a) * opT c a
      = nsqC c • (1 : 𝒜) - (1 / 2 : ℂ) • (∑ i, ∑ j, star (opB c a i j) * opB c a i j)
        + ∑ i, star (opA c a i) * opA c a i := by
  have key : ∀ i, opT c a * (star (opA c a i) * star (a i)) + star (opA c a i) * star (a i) * opT c a
      = star (opA c a i) * opA c a i
        - (∑ j, star (opB c a i j) * star (a i) * opA c a j) + (∑ j, star (opB c a i j) * opB c a j i)
        - (1 / 2 : ℂ) • (∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) * c k j i) • (1 : 𝒜))
        + (1 / 2 : ℂ) • ∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) • star (a i)) * opB c a k j := by
    intro i
    have h1 : opT c a * (star (opA c a i) * star (a i))
        = star (opA c a i) * (opA c a i - star (a i) * opT c a)
          - (∑ j, star (opB c a i j) * (star (a i) * opA c a j - opB c a j i))
          - (1 / 2 : ℂ) • ∑ j, ∑ k, (starRingEnd ℂ) (c i j k) •
              (c k j i • (1 : 𝒜) - star (a i) * opB c a k j) := by
      rw [← mul_assoc, opT_star_opA h hc, sub_mul, sub_mul, mul_assoc, opT_star h hc]
      simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc, opA_star h hc, opB_star h]
    rw [h1]
    simp only [mul_sub, smul_sub, Finset.sum_sub_distrib, smul_smul, smul_mul_assoc, mul_assoc]
    abel
  have e1 : ∑ i, ∑ j, star (opB c a i j) * star (a i) * opA c a j
      = - ((2 : ℂ) • ∑ j, star (opA c a j) * opA c a j) := by
    rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, sum_star_opB hc, neg_mul, smul_mul_assoc]
  have e2 : ∑ i, ∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) • star (a i)) * opB c a k j
      = - ∑ i, ∑ j, star (opB c a i j) * opB c a i j := by
    rw [← opB_star_opB hc]
    have : ∀ j k, ∑ i, ((starRingEnd ℂ) (c i j k) • star (a i)) * opB c a k j
        = star (opB c a j k) * opB c a k j := by
      intro j k
      rw [← Finset.sum_mul, star_opB]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [hc.rot i j k]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => this j k
  have e3 : ∑ i, ∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) * c k j i) • (1 : 𝒜)
      = - ((6 : ℂ) • (nsqC c • (1 : 𝒜))) := by
    rw [nsqC, smul_smul, ← mul_assoc]
    norm_num
    simp only [Finset.sum_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hc.h13 k j i, mul_neg]
  have e4 : opT c a * star (opT c a) + star (opT c a) * opT c a
      = (1 / 3 : ℂ) • ∑ i, (opT c a * (star (opA c a i) * star (a i))
          + star (opA c a i) * star (a i) * opT c a) := by
    rw [star_opT]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib,
      smul_add]
  rw [e4]
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, e1, e2, e3,
    opB_star_opB hc]
  have : ∀ X Y Z : 𝒜, (1 / 3 : ℂ) • (X - -((2 : ℂ) • X) + -Y - (1 / 2 : ℂ) • -((6 : ℂ) • Z)
      + (1 / 2 : ℂ) • -Y) = Z - (1 / 2 : ℂ) • Y + X := by
    intro X Y Z
    module
  exact this _ _ _

theorem opA_star_opB (h : CAR a) (hc : Asym c) (i j : ι) :
    opA c a i * star (opB c a i j) = star (opB c a i j) * opA c a i
      - ∑ k, (starRingEnd ℂ) (c i j k) • opB c a i k := by
  rw [star_opB]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, opA_star h hc, smul_sub,
    Finset.sum_sub_distrib]

/-- `∑ (A A* - A* A) = 3 |c|² - ∑ B* B`. -/
theorem comm_opA (h : CAR a) (hc : Asym c) :
    ∑ i, opA c a i * star (opA c a i)
      = (∑ i, star (opA c a i) * opA c a i) + (3 * nsqC c) • (1 : 𝒜)
        - ∑ i, ∑ j, star (opB c a i j) * opB c a i j := by
  have key : ∀ i j, opA c a i * (star (opB c a i j) * star (a j))
      = star (opB c a i j) * star (a j) * opA c a i - star (opB c a i j) * opB c a i j
        - (∑ k, ((starRingEnd ℂ) (c i j k) * c i k j) • (1 : 𝒜))
        + ∑ k, ((starRingEnd ℂ) (c i j k) • star (a j)) * opB c a i k := by
    intro i j
    rw [← mul_assoc, opA_star_opB h hc, sub_mul, mul_assoc, opA_star h hc, mul_sub]
    simp only [Finset.sum_mul, smul_mul_assoc, opB_star h, smul_sub, Finset.sum_sub_distrib, smul_smul,
      mul_assoc]
    abel
  have e1 : ∀ i, ∑ j, ∑ k, (starRingEnd ℂ) (c i j k) • (star (a j) * opB c a i k)
      = - ∑ j, star (opB c a i j) * opB c a i j := by
    intro i
    simp only [← smul_mul_assoc]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, star_opB, ← neg_mul, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by rw [hc.h23 i j k, map_neg, neg_smul]
  have e3 : ∑ i, ∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) * c i k j) • (1 : 𝒜)
      = - ((6 : ℂ) • (nsqC c • (1 : 𝒜))) := by
    rw [nsqC, smul_smul, ← mul_assoc]
    norm_num
    simp only [Finset.sum_smul, ← Finset.sum_neg_distrib, ← neg_smul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hc.h23 i k j, mul_neg]
  have e4 : ∀ i, opA c a i * star (opA c a i)
      = star (opA c a i) * opA c a i - ∑ j, star (opB c a i j) * opB c a i j
        - (1 / 2 : ℂ) • ∑ j, ∑ k, ((starRingEnd ℂ) (c i j k) * c i k j) • (1 : 𝒜) := by
    intro i
    conv_lhs => rw [star_opA]
    conv_rhs => rw [star_opA]
    simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, key,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, e1]
    have : ∀ X Y Z : 𝒜, (1 / 2 : ℂ) • (X - Y - Z + -Y) = (1 / 2 : ℂ) • X - Y - (1 / 2 : ℂ) • Z := by
      intro X Y Z; module
    exact this _ _ _
  simp only [e4, Finset.sum_sub_distrib, ← Finset.smul_sum, e3]
  rw [mul_smul]
  module

end YangRDM
