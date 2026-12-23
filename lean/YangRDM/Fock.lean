import YangRDM.Induct
import YangRDM.Defs

/-!
# The concrete Fock space

Vectors are functions on the finite sets of occupied orbitals. The annihilator of orbital `i` is
`(a_i f)(S) = ± f(S ∪ {i})` for `i ∉ S` and `0` otherwise, with the sign `(-1)^#{j ∈ S : j < i}`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

namespace YangRDM
open Finset

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

theorem sg_mul_self (i : ι) (S : Finset ι) : sg i S * sg i S = 1 := by
  unfold sg; rw [← mul_pow]; norm_num

theorem conj_sg (i : ι) (S : Finset ι) : (starRingEnd ℂ) (sg i S) = sg i S := by
  unfold sg; simp

theorem sg_insert {i j : ι} {S : Finset ι} (hj : j ∉ S) :
    sg i (insert j S) = (if j < i then -1 else 1) * sg i S := by
  unfold sg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp [hj]), pow_succ]; ring
  · ring

/-- creator of orbital `i` -/
noncomputable def cre (i : ι) : Fk ι →ₗ[ℂ] Fk ι where
  toFun f := WithLp.toLp 2 fun S => if i ∈ S then sg i (S.erase i) * f (S.erase i) else 0
  map_add' f g := by
    ext S; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' z f := by
    ext S; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem ann_apply (i : ι) (f : Fk ι) (S : Finset ι) :
    ann i f S = if i ∈ S then 0 else sg i S * f (insert i S) := rfl

theorem cre_apply (i : ι) (f : Fk ι) (S : Finset ι) :
    cre i f S = if i ∈ S then sg i (S.erase i) * f (S.erase i) else 0 := rfl

theorem star_ann (i : ι) : star (ann i) = (cre i : Fk ι →ₗ[ℂ] Fk ι) := by
  rw [LinearMap.star_eq_adjoint]
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  simp only [PiLp.inner_apply, RCLike.inner_apply, ann_apply, cre_apply]
  have e1 : ∑ S, y S * (starRingEnd ℂ) (if i ∈ S then sg i (S.erase i) * x (S.erase i) else 0)
      = ∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), y S * (starRingEnd ℂ) (sg i (S.erase i) * x (S.erase i)) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have e2 : ∑ S, (if i ∈ S then 0 else sg i S * y (insert i S)) * (starRingEnd ℂ) (x S)
      = ∑ S ∈ univ.filter (fun S : Finset ι => i ∉ S), (sg i S * y (insert i S)) * (starRingEnd ℂ) (x S) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  rw [e1, e2]
  refine Finset.sum_nbij' (fun S => S.erase i) (fun S => insert i S) ?_ ?_ ?_ ?_ ?_
  · intro S _; simp
  · intro S _; simp
  · intro S hS; exact Finset.insert_erase (by simpa using hS)
  · intro S hS; exact Finset.erase_insert (by simpa using hS)
  · intro S hS
    have : insert i (S.erase i) = S := Finset.insert_erase (by simpa using hS)
    simp only [this, map_mul, conj_sg]; ring

theorem ann_ann (i j : ι) (f : Fk ι) (S : Finset ι) :
    ann i (ann j f) S = if i ∈ S ∨ j ∈ insert i S then 0
      else sg i S * (sg j (insert i S) * f (insert j (insert i S))) := by
  rw [ann_apply, ann_apply]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ insert i S <;> simp [h1, h2]

theorem car_ann : CAR (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) where
  anti i j := by
    ext f S
    simp only [LinearMap.add_apply, mul_apply_eq_comp, PiLp.add_apply, ann_ann, LinearMap.zero_apply,
      PiLp.zero_apply]
    by_cases hij : i = j
    · subst hij; simp
    by_cases h1 : i ∈ S
    · simp [h1]
    by_cases h2 : j ∈ S
    · simp [h2]
    have h3 : j ∉ insert i S := by simp [h2, Ne.symm hij]
    have h4 : i ∉ insert j S := by simp [h1, hij]
    rw [ite_eq_right (by simp [h1, h3]), ite_eq_right (by simp [h2, h4]), sg_insert h1, sg_insert h2,
      Finset.insert_comm i j]
    rcases lt_or_gt_of_ne hij with h | h
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
  car i j := by
    rw [star_ann]
    ext f S
    simp only [LinearMap.add_apply, mul_apply_eq_comp, PiLp.add_apply, ann_apply, cre_apply]
    by_cases hij : i = j
    · subst hij
      by_cases h1 : i ∈ S
      · simp only [h1, ite_true, Finset.notMem_erase, ite_false, Finset.insert_erase h1, one_apply_eq_self]
        rw [zero_add, ← mul_assoc, sg_mul_self, one_mul]
      · simp only [h1, ite_true, ite_false, Finset.mem_insert_self, Finset.erase_insert h1, one_apply_eq_self]
        rw [add_zero, ← mul_assoc, sg_mul_self, one_mul]
    · simp only [hij, ite_false, LinearMap.zero_apply, PiLp.zero_apply]
      by_cases h1 : i ∈ S
      · have : i ∈ S.erase j := Finset.mem_erase.mpr ⟨hij, h1⟩
        simp [h1, this]
      by_cases h2 : j ∈ S
      · have h3 : i ∉ S.erase j := fun h => h1 (Finset.mem_of_mem_erase h)
        have h4 : j ∉ S.erase j := Finset.notMem_erase j S
        have h5 : j ∈ insert i S := Finset.mem_insert_of_mem h2
        have h6 : (insert i S).erase j = insert i (S.erase j) := by
          rw [Finset.erase_insert_of_ne hij]
        simp only [h1, h2, h3, h5, ite_true, ite_false, h6]
        have h7 : sg i S = (if j < i then -1 else 1) * sg i (S.erase j) := by
          conv_lhs => rw [← Finset.insert_erase h2]
          exact sg_insert h4
        rw [h7, sg_insert h3]
        rcases lt_or_gt_of_ne hij with h | h
        · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]; ring
        · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]; ring
      · have h5 : j ∉ insert i S := by simp [h2, Ne.symm hij]
        simp [h2, h5]

theorem num_ann (f : Fk ι) (S : Finset ι) : num (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) f S = (S.card : ℂ) * f S := by
  have h1 : ∀ i, (star (ann i : Fk ι →ₗ[ℂ] Fk ι) * ann i) f S = if i ∈ S then f S else 0 := by
    intro i
    rw [star_ann, mul_apply_eq_comp, cre_apply]
    split_ifs with h
    · rw [ann_apply, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase h, ← mul_assoc, sg_mul_self, one_mul]
    · rfl
  have h2 : num (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) f S = ∑ i, (star (ann i : Fk ι →ₗ[ℂ] Fk ι) * ann i) f S := by
    simp only [num, LinearMap.sum_apply]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
  rw [h2]
  simp only [h1, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

theorem sec_iff (N : ℕ) (f : Fk ι) : Sec (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) N f ↔ IsN N f := by
  constructor
  · intro h S hS
    have h1 := congrArg (fun g : Fk ι => g S) h
    simp only [num_ann, PiLp.smul_apply, smul_eq_mul] at h1
    have h2 : ((S.card : ℂ) - (N : ℂ)) * f S = 0 := by
      rw [sub_mul, h1]; push_cast; ring
    refine (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr ?_)
    exact_mod_cast hS
  · intro h
    unfold Sec
    ext S
    rw [num_ann, PiLp.smul_apply, smul_eq_mul]
    by_cases hS : S.card = N
    · rw [hS]; push_cast; rfl
    · rw [h S hS, mul_zero, mul_zero]

/-- the empty state -/
noncomputable def vacuum : Fk ι := EuclideanSpace.single ∅ 1

theorem vac_ann : Vac (ann : ι → (Fk ι →ₗ[ℂ] Fk ι)) vacuum where
  norm := by simp [vacuum]
  sec := by
    have h := (sec_iff (ι := ι) 0 vacuum).mpr (by
      intro S hS
      have : S ≠ ∅ := by rintro rfl; simp at hS
      simp [vacuum, this])
    simpa using h
  span x hx := by
    have h := (sec_iff (ι := ι) 0 x).mp (by simpa using hx)
    refine ⟨x ∅, ?_⟩
    ext S
    by_cases hS : S = ∅
    · subst hS; simp [vacuum]
    · rw [h S (by simpa using hS)]; simp [vacuum, hS]

/-- The three-particle bound on the concrete Fock space. -/
theorem bd_fock {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    Bd (ann : Fin (2 * m) → (Fk (Fin (2 * m)) →ₗ[ℂ] Fk (Fin (2 * m)))) (2 * n) (Y3 n m) :=
  bd_main (Fintype.card_fin _) n hn hnm ann vacuum car_ann vac_ann

end YangRDM
