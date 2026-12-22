import Mathlib

/-!
# Random unimodular sums

The random signs are independent and uniformly distributed on the unit circle; they are realised
as the characters of the torus `(ℝ/ℤ)^ι`.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

instance circleProbability : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-- The basic character of the circle `ℝ/ℤ`. -/
noncomputable def ph (t : UnitAddCircle) : ℂ := fourier 1 t

theorem ph_add (s t : UnitAddCircle) : ph (s + t) = ph s * ph t := by
  simp [ph, AddCircle.toCircle_add]

theorem ph_zero : ph 0 = 1 := by simp [ph]

theorem norm_ph (t : UnitAddCircle) : ‖ph t‖ = 1 := by simp [ph]

theorem fourier_eq_ph (n : ℤ) (t : UnitAddCircle) : fourier n t = ph (n • t) := by simp [ph]

theorem ph_ne_zero (t : UnitAddCircle) : ph t ≠ 0 := by
  intro h; have := norm_ph t; rw [h, norm_zero] at this; exact zero_ne_one this

theorem ph_neg_mul (t : UnitAddCircle) : ph (-t) * ph t = 1 := by
  rw [← ph_add, neg_add_cancel, ph_zero]

@[fun_prop]
theorem continuous_ph : Continuous ph := (fourier 1).continuous

/-- The half turn. -/
theorem exists_ph_eq_neg_one : ∃ t, ph t = -1 := by
  refine ⟨((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
  rw [ph, fourier_coe_apply]
  have : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 2 : ℝ) : ℂ) / ((1 : ℝ) : ℂ) =
      Real.pi * Complex.I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

section fubini

variable {α β E F : Type*} [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
  [NormedAddCommGroup F] {μ : Measure α} {ν : Measure β}

theorem eLpNorm_rpow_eq {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  have h : p.toReal ≠ 0 := (ENNReal.toReal_pos hp hp').ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp' hf, ← ENNReal.rpow_mul, one_div_mul_cancel h,
    ENNReal.rpow_one]

/-- A family of estimates in the second variable integrates to the product space. -/
theorem eLpNorm_prod_mono [SFinite ν] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) {f : α × β → E}
    {g : α × β → F} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) {C : ℝ≥0∞}
    (h : ∀ x, eLpNorm (fun y => f (x, y)) p ν ≤ C * eLpNorm (fun y => g (x, y)) p ν) :
    eLpNorm f p (μ.prod ν) ≤ C * eLpNorm g p (μ.prod ν) := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp hp'
  have hf' : Measurable fun z => ‖f z‖ₑ ^ p.toReal := hf.eNorm.pow_const _
  have hg' : Measurable fun z => ‖g z‖ₑ ^ p.toReal := hg.eNorm.pow_const _
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    eLpNorm_rpow_eq hp hp' hf.aestronglyMeasurable, eLpNorm_rpow_eq hp hp' hg.aestronglyMeasurable,
    lintegral_prod _ hf'.aemeasurable, lintegral_prod _ hg'.aemeasurable,
    ← lintegral_const_mul _ hg'.lintegral_prod_right']
  refine lintegral_mono fun x => ?_
  have := ENNReal.rpow_le_rpow (h x) hr.le
  rwa [ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    eLpNorm_rpow_eq (f := fun y => f (x, y)) hp hp'
      (hf.comp_measurable measurable_prodMk_left).aestronglyMeasurable,
    eLpNorm_rpow_eq (f := fun y => g (x, y)) hp hp'
      (hg.comp_measurable measurable_prodMk_left).aestronglyMeasurable] at this

/-- The same in the first variable. -/
theorem eLpNorm_prod_mono_left [SFinite μ] [SFinite ν] {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤)
    {f : α × β → E} {g : α × β → F} (hf : StronglyMeasurable f) (hg : StronglyMeasurable g) {C : ℝ≥0∞}
    (h : ∀ y, eLpNorm (fun x => f (x, y)) p μ ≤ C * eLpNorm (fun x => g (x, y)) p μ) :
    eLpNorm f p (μ.prod ν) ≤ C * eLpNorm g p (μ.prod ν) := by
  have hs := Measure.measurePreserving_swap (μ := ν) (ν := μ)
  rw [← eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hs,
    ← eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hs]
  exact eLpNorm_prod_mono hp hp' (hf.comp_measurable measurable_swap)
    (hg.comp_measurable measurable_swap) h

end fubini

variable {ι κ X Y : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- The random sum `∑ ε_i x_i`. -/
noncomputable def randSum (x : ι → X) (ω : ι → UnitAddCircle) : X := ∑ i, ph (ω i) • x i

/-- The norm of the random sum in `L^p`. -/
noncomputable def randNorm (p : ℝ≥0∞) (x : ι → X) : ℝ≥0∞ := eLpNorm (randSum x) p volume

@[fun_prop]
theorem continuous_randSum (x : ι → X) : Continuous (randSum x) := by
  unfold randSum; fun_prop

theorem randSum_add (x y : ι → X) : randSum (x + y) = randSum x + randSum y := by
  funext ω; simp [randSum, Finset.sum_add_distrib]

theorem randSum_smul (c : ℂ) (x : ι → X) : randSum (c • x) = c • randSum x := by
  funext ω; simp [randSum, Finset.smul_sum, smul_comm c]

theorem randNorm_rpow {p : ℝ≥0∞} (hp : p ≠ 0) (hp' : p ≠ ⊤) (x : ι → X) :
    randNorm p x ^ p.toReal = ∫⁻ ω, ‖randSum x ω‖ₑ ^ p.toReal :=
  eLpNorm_rpow_eq hp hp' (continuous_randSum x).aestronglyMeasurable

theorem randNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (x y : ι → X) :
    randNorm p (x + y) ≤ randNorm p x + randNorm p y := by
  unfold randNorm
  rw [randSum_add]
  exact eLpNorm_add_le hp

theorem randNorm_smul (p : ℝ≥0∞) (c : ℂ) (x : ι → X) :
    randNorm p (c • x) = ‖c‖ₑ * randNorm p x := by
  unfold randNorm
  rw [randSum_smul, eLpNorm_const_smul]

theorem randNorm_zero (p : ℝ≥0∞) : randNorm p (0 : ι → X) = 0 := by
  have : randSum (0 : ι → X) = 0 := by funext ω; simp [randSum]
  rw [randNorm, this, eLpNorm_zero]

/-- Independent rotations do not change the norm of a random sum. -/
theorem randNorm_phase (p : ℝ≥0∞) (a : ι → UnitAddCircle) (x : ι → X) :
    randNorm p (fun i => ph (a i) • x i) = randNorm p x := by
  have h : randSum (fun i => ph (a i) • x i) = randSum x ∘ (· + a) := by
    funext ω
    simp [randSum, ph_add, smul_smul]
  rw [randNorm, h, eLpNorm_comp_measurePreserving (continuous_randSum x).aestronglyMeasurable
    (measurePreserving_add_right volume a), randNorm]

/-- Restriction to a set of indices is contractive. -/
theorem randNorm_select_le {p : ℝ≥0∞} (hp : 1 ≤ p) (s : ι → Prop) [DecidablePred s] (x : ι → X) :
    randNorm p (fun i => if s i then x i else 0) ≤ randNorm p x := by
  obtain ⟨t, ht⟩ := exists_ph_eq_neg_one
  have h1 := randNorm_phase p (fun i => if s i then 0 else t) x
  have h2 : (fun i => if s i then x i else 0) =
      (1 / 2 : ℂ) • (x + fun i => ph (if s i then 0 else t) • x i) := by
    funext i
    by_cases hi : s i
    · simp only [hi, ite_true, Pi.smul_apply, Pi.add_apply, ph_zero, one_smul, ← two_smul ℂ (x i),
        smul_smul]
      norm_num
    · simp [hi, ht]
  have h3 : ‖(1 / 2 : ℂ)‖ₑ * (2 : ℝ≥0∞) = 1 := by
    have e : (2 : ℝ≥0∞) = ‖(2 : ℂ)‖ₑ := by
      rw [← ofReal_norm]; simp
    rw [e, ← eNorm_mul]; norm_num
  rw [h2, randNorm_smul]
  calc ‖(1 / 2 : ℂ)‖ₑ * randNorm p (x + fun i => ph (if s i then 0 else t) • x i)
      ≤ ‖(1 / 2 : ℂ)‖ₑ * (randNorm p x + randNorm p x) := by
        gcongr
        exact (randNorm_add_le hp _ _).trans (by rw [h1])
    _ = ‖(1 / 2 : ℂ)‖ₑ * 2 * randNorm p x := by rw [← two_mul, mul_assoc]
    _ = randNorm p x := by rw [h3, one_mul]

theorem eNorm_ph_smul (t : UnitAddCircle) (x : X) : ‖ph t • x‖ₑ = ‖x‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm, norm_smul, norm_ph, one_mul]

/-- Each term is dominated by the random sum. -/
theorem eNorm_le_randNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (x : ι → X) (j : ι) :
    ‖x j‖ₑ ≤ randNorm p x := by
  classical
  refine le_trans (le_of_eq ?_) (randNorm_select_le hp (fun i => i = j) x)
  have h : ∀ ω : ι → UnitAddCircle,
      ‖randSum (fun i => if i = j then x i else 0) ω‖ₑ = ‖x j‖ₑ := by
    intro ω
    rw [← eNorm_ph_smul (ω j) (x j)]
    simp [randSum]
  rw [randNorm, eLpNorm_congr_eNorm_ae (g := fun _ => x j)
    (continuous_randSum _).aestronglyMeasurable aestronglyMeasurable_const (Eventually.of_forall h),
    eLpNorm_const _ (zero_lt_one.trans_le hp).ne' (IsProbabilityMeasure.ne_zero _)]
  simp

theorem randNorm_ne_top (p : ℝ≥0∞) (x : ι → X) : randNorm p x ≠ ⊤ := by
  have h : ∀ ω, ‖randSum x ω‖ ≤ ∑ i, ‖x i‖ := fun ω =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => by rw [norm_smul, norm_ph, one_mul])
  exact (MemLp.of_bound (continuous_randSum x).aestronglyMeasurable _
    (Eventually.of_forall h)).eLpNorm_lt_top.ne

theorem randNorm_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p) {x : ι → X} (h : randNorm p x = 0) : x = 0 := by
  funext j
  have := eNorm_le_randNorm hp x j
  rw [h] at this
  simpa using this

theorem randNorm_mono_exponent {p q : ℝ≥0∞} (hpq : p ≤ q) (x : ι → X) :
    randNorm p x ≤ randNorm q x :=
  eLpNorm_le_eLpNorm_of_exponent_le hpq

/-- The norm of a random sum does not depend on the enumeration. -/
theorem randNorm_reindex (p : ℝ≥0∞) (e : ι ≃ κ) (x : κ → X) :
    randNorm p (fun i => x (e i)) = randNorm p x := by
  have hm := volume_measurePreserving_piCongrLeft (fun _ : κ => UnitAddCircle) e
  have h : randSum (fun i => x (e i)) =
      randSum x ∘ (MeasurableEquiv.piCongrLeft (fun _ : κ => UnitAddCircle) e) := by
    funext ω
    simp only [randSum, Function.comp_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    exact (Equiv.piCongrLeft_apply_apply (fun _ : κ => UnitAddCircle) e ω i).symm
  rw [randNorm, h, eLpNorm_comp_measurePreserving (continuous_randSum x).aestronglyMeasurable hm,
    randNorm]

/-- Orthogonality of the random signs. -/
theorem integral_ph_mul [DecidableEq ι] (i j : ι) :
    ∫ ω : ι → UnitAddCircle, ph (ω i) * ph (-ω j) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp [mul_comm (ph _) (ph (-_)), ph_neg_mul]
  · rw [ite_eq_right h]
    obtain ⟨t, ht⟩ := exists_ph_eq_neg_one
    refine integral_eq_zero_of_add_right_eq_neg (g := Pi.single i t) fun ω => ?_
    simp [ph_add, ht, Pi.single_eq_of_ne (Ne.symm h)]

end RBoundAndMihlin
