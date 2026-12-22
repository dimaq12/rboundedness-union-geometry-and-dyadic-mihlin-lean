import Mathlib

/-!
# Gaussian sums

Sums `∑ g_i x_i` with independent standard real Gaussian variables; the law of such a sum depends
only on the Gram matrix of the coefficients.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

/-- The standard Gaussian measure on `ℝ^ι`. -/
noncomputable def stdG (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

instance stdGProbability (ι : Type*) [Fintype ι] : IsProbabilityMeasure (stdG ι) := by
  unfold stdG; infer_instance

variable {ι ι' κ : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The Gaussian sum `∑ g_i x_i`. -/
noncomputable def gaussSum (x : ι → X) (g : ι → ℝ) : X := ∑ i, g i • x i

/-- The norm of a Gaussian sum in `L²`. -/
noncomputable def gaussNorm (x : ι → X) : ℝ≥0∞ := eLpNorm (gaussSum x) 2 (stdG ι)

@[fun_prop]
theorem continuous_gaussSum (x : ι → X) : Continuous (gaussSum x) := by
  unfold gaussSum; fun_prop

theorem gaussNorm_sq (x : ι → X) : gaussNorm x ^ 2 = ∫⁻ g, ‖gaussSum x g‖ₑ ^ 2 ∂stdG ι := by
  have h := eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := stdG ι) (f := gaussSum x)
    two_ne_zero ENNReal.ofNat_ne_top (continuous_gaussSum x).aestronglyMeasurable
  rw [gaussNorm, h, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem charFunDual_stdG [DecidableEq ι] (L : StrongDual ℝ (ι → ℝ)) :
    charFunDual (stdG ι) L = Complex.exp (((-(∑ i, L (Pi.single i 1) ^ 2) / 2 : ℝ)) : ℂ) := by
  rw [stdG, charFunDual_pi]
  have h : ∀ i, charFunDual (gaussianReal 0 1) (L.comp (.single ℝ (fun _ : ι => ℝ) i)) =
      Complex.exp (((-(L (Pi.single i 1) ^ 2) / 2 : ℝ)) : ℂ) := by
    intro i
    have h1 : ∀ v : ℝ, (L.comp (.single ℝ (fun _ : ι => ℝ) i)) v = L (Pi.single i 1) * v := by
      intro v
      have : (Pi.single i v : ι → ℝ) = v • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply, this, map_smul,
        smul_eq_mul, mul_comm]
    have h2 := charFun_gaussianReal (μ := 0) (v := 1) (L (Pi.single i 1))
    rw [charFun_apply_real] at h2
    rw [charFunDual_apply]
    simp only [h1]
    push_cast at h2 ⊢
    rw [h2]
    congr 1; ring
  simp only [h]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [← Finset.sum_div, Finset.sum_neg_distrib]

/-- The linear map with matrix `A`. -/
noncomputable def matMap (A : κ → ι → ℝ) : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
  ContinuousLinearMap.pi fun k => ∑ i, A k i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i

omit [Fintype κ] in
theorem matMap_apply (A : κ → ι → ℝ) (g : ι → ℝ) (k : κ) : matMap A g k = ∑ i, A k i * g i := by
  simp [matMap, _root_.sum_apply]

theorem dual_pi_apply [DecidableEq κ] (L : StrongDual ℝ (κ → ℝ)) (v : κ → ℝ) :
    L v = ∑ k, v k * L (Pi.single k 1) := by
  conv_lhs => rw [show v = ∑ k, v k • (Pi.single k 1 : κ → ℝ) by
    funext j; simp [Finset.sum_apply, Pi.single_apply]]
  simp [map_sum]

/-- Two linear images of standard Gaussian measures with the same Gram matrix coincide. -/
theorem map_stdG_eq (A : κ → ι → ℝ) (B : κ → ι' → ℝ)
    (h : ∀ k l, ∑ i, A k i * A l i = ∑ i, B k i * B l i) :
    (stdG ι).map (matMap A) = (stdG ι').map (matMap B) := by
  classical
  refine Measure.ext_of_charFunDual ?_
  funext L
  have hA : ∀ i, (L.comp (matMap A)) (Pi.single i 1) = ∑ k, A k i * L (Pi.single k 1) := by
    intro i
    rw [ContinuousLinearMap.comp_apply, dual_pi_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matMap_apply]; simp [Pi.single_apply]
  have hB : ∀ i, (L.comp (matMap B)) (Pi.single i 1) = ∑ k, B k i * L (Pi.single k 1) := by
    intro i
    rw [ContinuousLinearMap.comp_apply, dual_pi_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [matMap_apply]; simp [Pi.single_apply]
  rw [charFunDual_map, charFunDual_map, charFunDual_stdG, charFunDual_stdG]
  simp only [hA, hB]
  have e : ∑ i, (∑ k, A k i * L (Pi.single k 1)) ^ 2 =
      ∑ i, (∑ k, B k i * L (Pi.single k 1)) ^ 2 := by
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι'))]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h' := congrArg (fun z => z * (L (Pi.single k 1) * L (Pi.single l 1))) (h k l)
    simp only [Finset.sum_mul] at h'
    refine Eq.trans (Finset.sum_congr rfl fun i _ => by ring) (h'.trans
      (Finset.sum_congr rfl fun i _ => by ring))
  rw [e]

/-- **Invariance of Gaussian sums**: only the Gram matrix of the coefficients matters. -/
theorem gaussNorm_eq_of_gram (A : κ → ι → ℝ) (B : κ → ι' → ℝ)
    (h : ∀ k l, ∑ i, A k i * A l i = ∑ i, B k i * B l i) (y : κ → X) :
    gaussNorm (fun i => ∑ k, A k i • y k) = gaussNorm fun i => ∑ k, B k i • y k := by
  have hA : gaussSum (fun i => ∑ k, A k i • y k) = gaussSum y ∘ matMap A := by
    funext g
    simp only [gaussSum, Function.comp_apply, matMap_apply, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [smul_smul, mul_comm]
  have hB : gaussSum (fun i => ∑ k, B k i • y k) = gaussSum y ∘ matMap B := by
    funext g
    simp only [gaussSum, Function.comp_apply, matMap_apply, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by
      rw [smul_smul, mul_comm]
  rw [gaussNorm, gaussNorm, hA, hB,
    ← eLpNorm_map_measure (continuous_gaussSum y).aestronglyMeasurable
      (matMap A).continuous.aemeasurable,
    ← eLpNorm_map_measure (continuous_gaussSum y).aestronglyMeasurable
      (matMap B).continuous.aemeasurable, map_stdG_eq A B h]

theorem gaussNorm_add_le (x y : ι → X) : gaussNorm (x + y) ≤ gaussNorm x + gaussNorm y := by
  have : gaussSum (x + y) = gaussSum x + gaussSum y := by
    funext g; simp [gaussSum, Finset.sum_add_distrib]
  rw [gaussNorm, this]
  exact eLpNorm_add_le (by norm_num)

theorem gaussNorm_smul (c : ℝ) (x : ι → X) : gaussNorm (c • x) = ‖c‖ₑ * gaussNorm x := by
  have : gaussSum (c • x) = c • gaussSum x := by
    funext g; simp [gaussSum, Finset.smul_sum, smul_comm c]
  rw [gaussNorm, this, eLpNorm_const_smul, gaussNorm]

theorem gaussNorm_zero : gaussNorm (0 : ι → X) = 0 := by
  have : gaussSum (0 : ι → X) = 0 := by funext g; simp [gaussSum]
  rw [gaussNorm, this, eLpNorm_zero]

theorem gaussNorm_signs (ε : ι → ℝ) (hε : ∀ i, ε i * ε i = 1) (x : ι → X) :
    gaussNorm (fun i => ε i • x i) = gaussNorm x := by
  classical
  have h := gaussNorm_eq_of_gram (fun k i : ι => if k = i then ε i else 0)
    (fun k i : ι => if k = i then 1 else 0) (by
      intro k l
      by_cases hkl : k = l
      · subst hkl; simp [hε]
      · simp [hkl]) x
  simpa using h

theorem gaussNorm_reindex (e : ι ≃ κ) (x : κ → X) : gaussNorm (fun i => x (e i)) = gaussNorm x := by
  classical
  have h := gaussNorm_eq_of_gram (fun (k : κ) (i : ι) => if k = e i then (1 : ℝ) else 0)
    (fun k i : κ => if k = i then 1 else 0) (by
      intro k l
      rw [← e.sum_comp fun i => (if k = i then (1 : ℝ) else 0) * if l = i then 1 else 0]) x
  simpa using h

/-- The second moment of the standard Gaussian variable. -/
theorem lintegral_sq_gaussian : ∫⁻ x : ℝ, ‖x‖ₑ ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h1 : ∫ x, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id' (by simp)] at hv
    simpa using hv
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h3 : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  simp only [h3]
  rw [← ofReal_integral_eq_lintegral_ofReal h2 (Eventually.of_forall fun x => sq_nonneg x), h1,
    ENNReal.ofReal_one]

/-- The Gaussian norm of a single term. -/
theorem gaussNorm_single [DecidableEq ι] (j : ι) (x : X) :
    gaussNorm (fun i => if i = j then x else 0) = ‖x‖ₑ := by
  have h : gaussNorm (fun i => if i = j then x else 0) ^ 2 = ‖x‖ₑ ^ 2 := by
    rw [gaussNorm_sq]
    have h1 : ∀ g : ι → ℝ, ‖gaussSum (fun i => if i = j then x else 0) g‖ₑ ^ 2 =
        ‖g j‖ₑ ^ 2 * ‖x‖ₑ ^ 2 := by
      intro g; simp [gaussSum, eNorm_smul, mul_pow]
    simp only [h1]
    rw [lintegral_mul_const _ (by fun_prop)]
    have hm : MeasurePreserving (Function.eval j) (stdG ι) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => gaussianReal 0 1) j
    have := hm.lintegral_comp (f := fun t : ℝ => ‖t‖ₑ ^ 2) (by fun_prop)
    simp only [Function.eval] at this
    rw [this, lintegral_sq_gaussian, one_mul]
  exact (ENNReal.pow_right_strictMono two_ne_zero).injective h

theorem half_eNorm : ‖(1 / 2 : ℝ)‖ₑ * (2 : ℝ≥0∞) = 1 := by
  have e : (2 : ℝ≥0∞) = ‖(2 : ℝ)‖ₑ := by rw [← ofReal_norm]; simp
  rw [e, ← eNorm_mul]; norm_num

/-- An average of two sums of the same size is not larger. -/
theorem gaussNorm_average_le {x y : ι → X} (h : gaussNorm y = gaussNorm x) :
    gaussNorm ((1 / 2 : ℝ) • (x + y)) ≤ gaussNorm x := by
  rw [gaussNorm_smul]
  calc _ ≤ ‖(1 / 2 : ℝ)‖ₑ * (gaussNorm x + gaussNorm x) := by
        gcongr; exact (gaussNorm_add_le _ _).trans (by rw [h])
    _ = ‖(1 / 2 : ℝ)‖ₑ * 2 * gaussNorm x := by rw [← two_mul, mul_assoc]
    _ = _ := by rw [half_eNorm, one_mul]

theorem eNorm_le_gaussNorm (x : ι → X) (j : ι) : ‖x j‖ₑ ≤ gaussNorm x := by
  classical
  rw [← gaussNorm_single j (x j)]
  have h := gaussNorm_average_le (gaussNorm_signs (fun i => if i = j then 1 else -1)
    (by intro i; split_ifs <;> norm_num) x)
  refine le_trans (le_of_eq ?_) h
  congr 1; funext i
  by_cases hi : i = j
  · subst hi
    simp only [Pi.smul_apply, Pi.add_apply, ite_true, one_smul, ← two_smul ℝ (x i), smul_smul]
    norm_num
  · simp [hi]

theorem gaussNorm_eq_zero {x : ι → X} (h : gaussNorm x = 0) : x = 0 := by
  funext j
  have := eNorm_le_gaussNorm x j
  rw [h] at this; simpa using this

theorem gaussNorm_ne_top (x : ι → X) : gaussNorm x ≠ ⊤ := by
  classical
  have h : ∀ s : Finset ι, gaussNorm (fun i => if i ∈ s then x i else 0) ≠ ⊤ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun i => if i ∈ (∅ : Finset ι) then x i else 0) = 0 := by funext i; simp
      rw [this, gaussNorm_zero]; exact ENNReal.zero_ne_top
    | insert a s ha ih =>
      have : (fun i => if i ∈ insert a s then x i else 0) =
          (fun i => if i = a then x a else 0) + fun i => if i ∈ s then x i else 0 := by
        funext i
        by_cases hi : i = a
        · subst hi; simp [ha]
        · simp [hi]
      rw [this]
      refine ne_top_of_le_ne_top ?_ (gaussNorm_add_le _ _)
      rw [gaussNorm_single]
      exact ENNReal.add_ne_top.2 ⟨eNorm_ne_top, ih⟩
  simpa using h Finset.univ

/-- The `ℓ²` norm of a finite sequence of vectors. -/
noncomputable def sqNorm (x : ι → X) : ℝ≥0∞ := (∑ i, ‖x i‖ₑ ^ 2) ^ (1 / 2 : ℝ)

omit [NormedSpace ℝ X] in
theorem sqNorm_sq (x : ι → X) : sqNorm x ^ 2 = ∑ i, ‖x i‖ₑ ^ 2 := by
  rw [sqNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

omit [NormedSpace ℝ X] in
theorem sqNorm_eq_zero {x : ι → X} (h : sqNorm x = 0) : x = 0 := by
  have h1 := sqNorm_sq x
  rw [h] at h1
  funext i
  have := (Finset.sum_eq_zero_iff.1 (h1.symm.trans (by norm_num))) i (Finset.mem_univ i)
  simpa using this

omit [NormedSpace ℝ X] in
theorem sqNorm_ne_top (x : ι → X) : sqNorm x ≠ ⊤ :=
  ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.sum_ne_top.2 fun i _ => ENNReal.pow_ne_top eNorm_ne_top)

theorem eNorm_sqrt_sum (a : ι → ℝ) : ‖Real.sqrt (∑ i, a i ^ 2)‖ₑ = sqNorm a := by
  have h0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  simp only [sqNorm_sq]
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt h0, ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- Tensorisation with a scalar sequence. -/
theorem gaussNorm_array (a : ι → ℝ) (y : κ → X) :
    gaussNorm (fun q : ι × κ => a q.1 • y q.2) = sqNorm a * gaussNorm y := by
  classical
  have h0 : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h := gaussNorm_eq_of_gram (fun (k : κ) (q : ι × κ) => if k = q.2 then a q.1 else 0)
    (fun k l : κ => if k = l then Real.sqrt (∑ i, a i ^ 2) else 0) (by
      intro k l
      rw [Fintype.sum_prod_type]
      by_cases hkl : k = l
      · subst hkl
        have h1 : 0 ≤ ∑ i, a i * a i := by simpa only [sq] using h0
        simp only [sq, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        exact (Real.mul_self_sqrt h1).symm
      · simp [hkl]) y
  have e1 : (fun q : ι × κ => ∑ k, (if k = q.2 then a q.1 else 0) • y k) =
      fun q => a q.1 • y q.2 := by funext q; simp [ite_smul]
  have e2 : (fun l : κ => ∑ k, (if k = l then Real.sqrt (∑ i, a i ^ 2) else 0) • y k) =
      Real.sqrt (∑ i, a i ^ 2) • y := by funext l; simp [ite_smul]
  rw [e1, e2, gaussNorm_smul, eNorm_sqrt_sum] at h
  exact h

/-- Scalar Gaussian sums. -/
theorem gaussNorm_scalar (a : ι → ℝ) : gaussNorm a = sqNorm a := by
  have h := gaussNorm_array a (fun _ : Unit => (1 : ℝ))
  have h1 : gaussNorm (fun _ : Unit => (1 : ℝ)) = 1 := by
    have := gaussNorm_single (ι := Unit) () (1 : ℝ)
    simpa using this
  rw [h1, mul_one] at h
  rw [← h, ← gaussNorm_reindex (Equiv.prodPUnit ι).symm fun q : ι × Unit => a q.1 • (1 : ℝ)]
  simp

end RBoundAndMihlin
