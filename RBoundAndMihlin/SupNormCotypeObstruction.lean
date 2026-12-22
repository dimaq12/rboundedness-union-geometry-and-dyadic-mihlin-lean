import RBoundAndMihlin.FamilyAlgebraAndHulls
import RBoundAndMihlin.RankOneFactorization

/-!
# Coordinate functionals on `ℓ^∞_n`

The unimodular random bound is the `ℓ²` norm of the weights; the Gaussian bound is smaller by a
factor of order `√(log n)`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

/-! ### Unimodular signs -/

theorem eNorm_coord_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] (z : Fin n → E) (l : Fin n) :
    ‖z l‖ₑ ≤ ‖z‖ₑ := by
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_le_pi_norm z l)

theorem randNorm_scalar_sq {ι : Type*} [Fintype ι] (c : ι → ℂ) :
    randNorm 2 c ^ 2 = ∑ i, ‖c i‖ₑ ^ 2 := by
  classical
  have h1 : randNorm 2 c ^ 2 = ∫⁻ ω, ‖randSum c ω‖ₑ ^ 2 := by
    have h := eLpNorm_rpow_eq (μ := (volume : Measure (ι → UnitAddCircle))) (p := 2) two_ne_zero
      ENNReal.ofNat_ne_top (continuous_randSum c).aestronglyMeasurable
    simpa [randNorm] using h
  have hint : Integrable fun ω : ι → UnitAddCircle => ‖randSum c ω‖ ^ 2 :=
    ((continuous_randSum c).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : ∫ ω : ι → UnitAddCircle, ‖randSum c ω‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
    have h3 : ∀ ω : ι → UnitAddCircle, ((‖randSum c ω‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, ph (ω i) * ph (-ω j) * (c i * (starRingEnd ℂ) (c j)) := by
      intro ω
      have hneg : ∀ t, ph (-t) = (starRingEnd ℂ) (ph t) := by
        intro t
        have h := ph_neg_mul t
        have h2 : (starRingEnd ℂ) (ph t) * ph t = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ph]; norm_num
        exact mul_right_cancel₀ (ph_ne_zero t) (h.trans h2.symm)
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [randSum, smul_eq_mul, map_sum, map_mul, Finset.sum_mul_sum, hneg]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hci : ∀ i j, Integrable (fun ω : ι → UnitAddCircle =>
        ph (ω i) * ph (-ω j) * (c i * (starRingEnd ℂ) (c j))) := fun i j =>
      Continuous.integrable_of_hasCompactSupport (((continuous_ph.comp (continuous_apply i)).mul
        (continuous_ph.comp (continuous_apply j).neg)).mul continuous_const)
        (HasCompactSupport.of_compactSpace _)
    have h4 : ((∫ ω : ι → UnitAddCircle, ‖randSum c ω‖ ^ 2 : ℝ) : ℂ) =
        ((∑ i, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp only [h3]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hci i j]
      push_cast
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hci i j]
      simp only [integral_mul_const, integral_ph_mul, ite_mul, one_mul, zero_mul]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact_mod_cast h4
  have h5 : ∀ (z : ℂ), ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := fun z => by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [h1]
  simp only [h5]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => sq_nonneg _), h2,
    ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]

/-- The weighted coordinate functionals on complex `ℓ^∞_n`. -/
noncomputable def coordFamily {n : ℕ} (a : Fin n → ℂ) : Set ((Fin n → ℂ) →L[ℂ] ℂ) :=
  range fun k => a k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k

/-- **Exact random bound of the weighted coordinate functionals**: `R₂({a_k e_k^*}) = ‖a‖₂`. -/
theorem rBound_coordFamily {n : ℕ} (a : Fin n → ℂ) :
    rBound 2 2 (coordFamily a) = (∑ k, ‖a k‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
  classical
  set A := (∑ k, ‖a k‖ₑ ^ 2) ^ (1 / 2 : ℝ) with hA
  have hA2 : A ^ 2 = ∑ k, ‖a k‖ₑ ^ 2 := by
    rw [hA, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have sq_le : ∀ {s t : ℝ≥0∞}, s ^ 2 ≤ t ^ 2 → s ≤ t := fun h =>
    (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h
  refine le_antisymm (rBound_le fun N T x hT => ?_) ?_
  · choose k hk using hT
    refine sq_le ?_
    have hTx : (fun i => T i (x i)) = fun i => a (k i) * x i (k i) := by
      funext i; rw [← hk i]; simp
    have hcoord : ∀ l, ∑ i, ‖x i l‖ₑ ^ 2 ≤ randNorm 2 x ^ 2 := by
      intro l
      rw [← randNorm_scalar_sq fun i => x i l]
      gcongr
      refine eLpNorm_mono_eNorm (continuous_randSum _).aestronglyMeasurable fun ω => ?_
      have : randSum (fun i => x i l) ω = randSum x ω l := by
        simp [randSum, Finset.sum_apply]
      rw [this]
      exact eNorm_coord_le (randSum x ω) l
    rw [hTx, randNorm_scalar_sq, mul_pow, hA2, Finset.sum_mul]
    calc ∑ i, ‖a (k i) * x i (k i)‖ₑ ^ 2
        = ∑ l, ∑ i, if k i = l then ‖a l‖ₑ ^ 2 * ‖x i l‖ₑ ^ 2 else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), eNorm_mul, mul_pow]
      _ ≤ ∑ l, ∑ i, ‖a l‖ₑ ^ 2 * ‖x i l‖ₑ ^ 2 := by
          gcongr with l _ i _
          split_ifs
          · exact le_rfl
          · exact zero_le
      _ ≤ _ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_right (hcoord l) _
  · have h := rBoundBy_rBound (p := 2) (q := 2) (by norm_num) (coordFamily a) n
      (fun k => a k • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) k)
      (fun k => Pi.single k 1) fun k => ⟨k, rfl⟩
    have h1 : randNorm 2 (fun k : Fin n => (Pi.single k 1 : Fin n → ℂ)) ≤ 1 := by
      have : ∀ ω : Fin n → UnitAddCircle,
          ‖randSum (fun k : Fin n => (Pi.single k 1 : Fin n → ℂ)) ω‖ ≤ 1 := by
        intro ω
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => ?_
        simp [randSum, Finset.sum_apply, Pi.single_apply, norm_ph]
      refine (eLpNorm_le_of_ae_bound (continuous_randSum _).aestronglyMeasurable (Eventually.of_forall this)).trans ?_
      simp
    have e : (fun k : Fin n => (a k • ContinuousLinearMap.proj (R := ℂ)
        (φ := fun _ : Fin n => ℂ) k) (Pi.single k 1)) = a := by funext k; simp
    rw [e] at h
    refine sq_le ?_
    rw [hA2, ← randNorm_scalar_sq]
    gcongr
    exact h.trans (mul_le_of_le_one_right (zero_le) h1)

/-! ### Gaussian signs -/

/-- The coordinate functionals on real `ℓ^∞_n`. -/
noncomputable def gaussCoordFamily (n : ℕ) : Set ((Fin n → ℝ) →L[ℝ] ℝ) :=
  range fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k

/-- The `L²` norm of the maximum of `n` independent standard Gaussian variables. -/
noncomputable def gaussMax (n : ℕ) : ℝ≥0∞ :=
  gaussNorm fun k : Fin n => (Pi.single k 1 : Fin n → ℝ)

theorem gaussSum_basis {n : ℕ} (a g : Fin n → ℝ) :
    gaussSum (fun k : Fin n => (Pi.single k (a k) : Fin n → ℝ)) g = fun k => g k * a k := by
  funext l; simp [gaussSum, Finset.sum_apply, Pi.single_apply]

/-- `gaussMax n ^ 2 = E max_k g_k²`. -/
theorem gaussMax_sq (n : ℕ) : gaussMax n ^ 2 = ∫⁻ g, ‖g‖ₑ ^ 2 ∂stdG (Fin n) := by
  rw [gaussMax, gaussNorm_sq]
  have : ∀ g : Fin n → ℝ, gaussSum (fun k : Fin n => (Pi.single k 1 : Fin n → ℝ)) g = g := by
    intro g; rw [gaussSum_basis (fun _ => 1) g]; simp
  simp only [this]

/-- Pinching to the diagonal does not increase the norm. -/
theorem gaussNorm_pinch_le {n N : ℕ} (k : Fin N → Fin n) (x : Fin N → Fin n → ℝ) :
    gaussNorm (fun i => (Pi.single (k i) (x i (k i)) : Fin n → ℝ)) ≤ gaussNorm x := by
  classical
  have hdiag : ∀ (s : Fin n → ℝ), (∀ l, s l * s l = 1) → ∀ y : Fin N → Fin n → ℝ,
      gaussNorm (fun i l => s l * y i l) = gaussNorm y := by
    intro s hs y
    refine eLpNorm_congr_norm_ae (continuous_gaussSum _).aestronglyMeasurable
      (continuous_gaussSum _).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    have h1 : gaussSum (fun i l => s l * y i l) g = fun l => s l * gaussSum y g l := by
      funext l
      simp only [gaussSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : ∀ l, ‖s l‖₊ = 1 := by
      intro l
      have h3 : ‖s l‖ = 1 := by
        rcases mul_self_eq_one_iff.1 (hs l) with h | h <;> rw [h] <;> simp
      exact NNReal.eq h3
    rw [h1, Pi.norm_def, Pi.norm_def]
    simp [nnNorm_mul, h2]
  have key : ∀ s : Finset (Fin n), gaussNorm (fun i l =>
      if l = k i ∨ (l ∉ s ∧ k i ∉ s) then x i l else 0) ≤ gaussNorm x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert c s hc ih =>
      refine le_trans ?_ ih
      set y : Fin N → Fin n → ℝ := fun i l =>
        if l = k i ∨ (l ∉ s ∧ k i ∉ s) then x i l else 0 with hy
      have hs : ∀ l : Fin n, (if l = c then (-1 : ℝ) else 1) * (if l = c then -1 else 1) = 1 := by
        intro l; split_ifs <;> norm_num
      have h1 : gaussNorm (fun i => (if k i = c then (-1 : ℝ) else 1) •
          fun l => (if l = c then (-1 : ℝ) else 1) * y i l) = gaussNorm y := by
        rw [gaussNorm_signs (fun i => if k i = c then (-1 : ℝ) else 1) fun i => hs (k i)]
        exact hdiag _ hs y
      refine le_trans (le_of_eq ?_) (gaussNorm_average_le h1)
      congr 1; funext i l
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hy, Finset.mem_insert, not_or]
      by_cases h2 : l = k i
      · subst h2
        by_cases h3 : k i = c <;> simp [h3] <;> ring
      · by_cases h3 : k i = c
        · by_cases h4 : l = c
          · exact absurd (h4.trans h3.symm) h2
          · simp only [h3, h4, false_or, ite_true, ite_false, not_true, false_and, and_false]
            ring
        · by_cases h4 : l = c
          · have h2' : ¬c = k i := fun h => h2 (h4.trans h)
            simp [h2', h3, h4]
            split_ifs <;> simp
          · by_cases h5 : l ∉ s ∧ k i ∉ s
            · simp [h2, h3, h4, h5]; ring
            · have h6 : ¬((¬l = c ∧ l ∉ s) ∧ ¬k i = c ∧ k i ∉ s) := fun h => h5 ⟨h.1.2, h.2.2⟩
              simp only [h2, h5, h6, or_self, ite_false, mul_zero, add_zero]
  refine le_trans (le_of_eq ?_) (key Finset.univ)
  congr 1; funext i l
  by_cases h : l = k i
  · subst h; simp
  · simp [h]

/-- Among the weights of given `ℓ²` norm, the constant ones minimise the Gaussian maximum. -/
theorem sum_mul_gaussMax_sq_le {n : ℕ} (a : Fin n → ℝ) :
    (∑ k, ‖a k‖ₑ ^ 2) * gaussMax n ^ 2 ≤
      n * gaussNorm (fun k => (Pi.single k (a k) : Fin n → ℝ)) ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have : NeZero n := ⟨hn.ne'⟩
  have hperm : ∀ c : Fin n, gaussNorm (fun k => (Pi.single k (a (k + c)) : Fin n → ℝ)) =
      gaussNorm fun k => (Pi.single k (a k) : Fin n → ℝ) := by
    intro c
    rw [← gaussNorm_reindex (Equiv.addRight c) fun k => (Pi.single k (a k) : Fin n → ℝ)]
    refine eLpNorm_congr_norm_ae (continuous_gaussSum _).aestronglyMeasurable
      (continuous_gaussSum _).aestronglyMeasurable (Eventually.of_forall fun g => ?_)
    rw [gaussSum_basis (fun k => a (k + c)) g]
    have h1 : gaussSum (fun i => (Pi.single (Equiv.addRight c i) (a (Equiv.addRight c i)) :
        Fin n → ℝ)) g = (fun k => g k * a (k + c)) ∘ (Equiv.addRight c).symm := by
      funext l
      simp only [gaussSum, Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ((Equiv.addRight c).symm l)]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne, mul_zero]
        rintro rfl; simp at hi
      · simp
    rw [h1, Pi.norm_def, Pi.norm_def]
    congr 1
    refine le_antisymm (Finset.sup_le fun k _ => ?_) (Finset.sup_le fun k _ => ?_)
    · have := Finset.le_sup (f := fun l => ‖((fun k => g k * a (k + c)) ∘
        (Equiv.addRight c).symm) l‖₊) (Finset.mem_univ (Equiv.addRight c k))
      simpa using this
    · exact Finset.le_sup (f := fun k => ‖g k * a (k + c)‖₊)
        (Finset.mem_univ ((Equiv.addRight c).symm k))
  have hpt : ∀ g : Fin n → ℝ, (∑ k, ‖a k‖ₑ ^ 2) * ‖g‖ₑ ^ 2 ≤
      ∑ c, ‖gaussSum (fun k => (Pi.single k (a (k + c)) : Fin n → ℝ)) g‖ₑ ^ 2 := by
    intro g
    obtain ⟨l, hl⟩ : ∃ l, ‖g‖ₑ = ‖g l‖ₑ := by
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ _⟩
        fun k => ‖g k‖₊
      refine ⟨l, ?_⟩
      rw [eNorm_eq_nnNorm, eNorm_eq_nnNorm, Pi.nnNorm_def, hl]
    rw [← Equiv.sum_comp (Equiv.addLeft l) fun k => ‖a k‖ₑ ^ 2, Finset.sum_mul]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [hl, ← mul_pow, ← eNorm_mul]
    gcongr
    have h2 := eNorm_coord_le
      (gaussSum (fun k => (Pi.single k (a (k + c)) : Fin n → ℝ)) g) l
    rw [gaussSum_basis (fun k => a (k + c)) g] at h2 ⊢
    simpa [mul_comm] using h2
  rw [gaussMax_sq, ← lintegral_const_mul _ (by fun_prop)]
  calc _ ≤ ∫⁻ g, ∑ c, ‖gaussSum (fun k => (Pi.single k (a (k + c)) : Fin n → ℝ)) g‖ₑ ^ 2
          ∂stdG (Fin n) := lintegral_mono hpt
    _ = ∑ c, gaussNorm (fun k => (Pi.single k (a (k + c)) : Fin n → ℝ)) ^ 2 := by
        rw [lintegral_finsetSum _ fun c _ =>
          ((continuous_gaussSum _).eNorm.measurable.pow_const 2)]
        simp only [gaussNorm_sq]
    _ = _ := by simp only [hperm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]

theorem gaussMax_ne_top (n : ℕ) : gaussMax n ≠ ⊤ := gaussNorm_ne_top _

theorem one_le_gaussMax {n : ℕ} (hn : 0 < n) : 1 ≤ gaussMax n := by
  have h := eNorm_le_gaussNorm (fun k : Fin n => (Pi.single k 1 : Fin n → ℝ)) ⟨0, hn⟩
  refine le_trans (le_of_eq ?_) h
  rw [← ofReal_norm, Pi.norm_single]; simp

/-- **Exact Gaussian bound of the coordinate functionals**:
`γ₂({e_k^*}) = √n / (E max_k g_k²)^{1/2}`. -/
theorem gBound_gaussCoordFamily {n : ℕ} (hn : 0 < n) :
    gBound (gaussCoordFamily n) = (n : ℝ≥0∞) ^ (1 / 2 : ℝ) / gaussMax n := by
  classical
  have hm0 : gaussMax n ≠ 0 := (zero_lt_one.trans_le (one_le_gaussMax hn)).ne'
  have hmt := gaussMax_ne_top n
  have hsq : ((n : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = n := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have sq_le : ∀ {s t : ℝ≥0∞}, s ^ 2 ≤ t ^ 2 → s ≤ t := fun h =>
    (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 h
  refine le_antisymm (sInf_le fun N T x hT => ?_) ?_
  · choose k hk using hT
    have hTx : (fun i => T i (x i)) = fun i => x i (k i) := by
      funext i; rw [← hk i]; simp
    rw [hTx, ← ENNReal.mul_div_right_comm, ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt),
      gaussNorm_scalar]
    refine sq_le ?_
    set a : Fin n → ℝ := fun l => Real.sqrt (∑ i, if k i = l then x i l ^ 2 else 0) with ha
    have hnn : ∀ l, 0 ≤ ∑ i, if k i = l then x i l ^ 2 else 0 := fun l =>
      Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
    have hlaw : gaussNorm (fun i => (Pi.single (k i) (x i (k i)) : Fin n → ℝ)) =
        gaussNorm fun l => (Pi.single l (a l) : Fin n → ℝ) := by
      have h := gaussNorm_eq_of_gram (fun (l : Fin n) (i : Fin N) => if k i = l then x i l else 0)
        (fun l l' : Fin n => if l' = l then a l else 0) (by
          intro l l'
          by_cases hl : l = l'
          · subst hl
            have e1 : ∀ i, (if k i = l then x i l else 0) * (if k i = l then x i l else 0) =
                if k i = l then x i l ^ 2 else 0 := fun i => by split_ifs <;> ring
            have e2 : ∀ i : Fin n, (if i = l then a l else 0) * (if i = l then a l else 0) =
                if i = l then a l * a l else 0 := fun i => by split_ifs <;> ring
            simp only [e1, e2, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
            exact (Real.mul_self_sqrt (hnn l)).symm
          · have h1 : ∀ i, (if k i = l then x i l else 0) * (if k i = l' then x i l' else 0) = 0 := by
              intro i
              by_cases h2 : k i = l
              · rw [ite_eq_right (show ¬k i = l' from fun h3 => hl (h2.symm.trans h3)), mul_zero]
              · rw [ite_eq_right h2, zero_mul]
            have h2 : ∀ i : Fin n, (if i = l then a l else 0) * (if i = l' then a l' else 0) = 0 := by
              intro i
              by_cases h2 : i = l
              · rw [ite_eq_right (show ¬i = l' from fun h3 => hl (h2.symm.trans h3)), mul_zero]
              · rw [ite_eq_right h2, zero_mul]
            simp only [h1, h2, Finset.sum_const_zero])
        (fun l => (Pi.single l 1 : Fin n → ℝ))
      convert h using 2
      · funext i
        rw [Finset.sum_eq_single (k i) (fun c _ hc => by rw [ite_eq_right (Ne.symm hc), zero_smul])
          (by simp), ite_eq_left rfl, ← Pi.single_smul, smul_eq_mul, mul_one]
      · funext i
        rw [Finset.sum_eq_single i (fun c _ hc => by rw [ite_eq_right (Ne.symm hc), zero_smul])
          (by simp), ite_eq_left rfl, ← Pi.single_smul, smul_eq_mul, mul_one]
    have hsum : ∑ l, ‖a l‖ₑ ^ 2 = ∑ i, ‖x i (k i)‖ₑ ^ 2 := by
      have h1 : ∀ l, ‖a l‖ₑ ^ 2 = ∑ i, if k i = l then ‖x i l‖ₑ ^ 2 else 0 := by
        intro l
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs,
          ha, Real.sq_sqrt (hnn l), ENNReal.ofReal_sum_of_nonneg fun i _ => by
            split_ifs <;> positivity]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs
        · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
            sq_abs]
        · simp
      simp only [h1]
      rw [Finset.sum_comm]
      simp
    calc _ = (∑ l, ‖a l‖ₑ ^ 2) * gaussMax n ^ 2 := by rw [mul_pow, sqNorm_sq, hsum]
      _ ≤ n * gaussNorm (fun l => (Pi.single l (a l) : Fin n → ℝ)) ^ 2 := sum_mul_gaussMax_sq_le a
      _ ≤ n * gaussNorm x ^ 2 := by
          rw [← hlaw]; gcongr; exact gaussNorm_pinch_le k x
      _ = _ := by rw [mul_pow, hsq]
  · rw [ENNReal.div_le_iff hm0 hmt]
    have h := gBoundBy_gBound (gaussCoordFamily n) n
      (fun k => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
      (fun k => Pi.single k 1) fun k => ⟨k, rfl⟩
    refine le_trans (le_of_eq ?_) h
    have e : (fun k : Fin n => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) k)
        (Pi.single k 1 : Fin n → ℝ)) = fun _ => 1 := by funext k; simp
    rw [e, gaussNorm_scalar, sqNorm]
    simp

/-! ### Logarithmic size of the maximum -/

/-- `E exp(3g²/8) = 2`. -/
theorem lintegral_exp_gaussian :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (3 / 8 * x ^ 2)) ∂gaussianReal 0 1 = 2 := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) (by fun_prop)]
  have h1 : ∀ x : ℝ, (gaussianPDF 0 1 * fun x : ℝ => ENNReal.ofReal (Real.exp (3 / 8 * x ^ 2))) x =
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 8) * x ^ 2)) := by
    intro x
    rw [Pi.mul_apply, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2
    · simp
    · congr 1; simp; ring
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 8)).const_mul _)
    (Eventually.of_forall fun x => by positivity), integral_const_mul, integral_gaussian]
  have : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / (1 / 8)) = 2 := by
    have h2 : Real.sqrt (Real.pi / (1 / 8)) = 2 * Real.sqrt (2 * Real.pi) := by
      rw [show Real.pi / (1 / 8) = 2 ^ 2 * (2 * Real.pi) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2), Real.sqrt_sq (by norm_num)]
    have h3 : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    rw [h2, mul_left_comm, inv_mul_cancel₀ h3, mul_one]
  rw [this]; simp

theorem ofReal_norm_sq {E : Type*} [NormedAddCommGroup E] (z : E) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Upper estimate `E max_k g_k² ≤ (8/3) log (2n)`. -/
theorem gaussMax_sq_le {n : ℕ} (hn : 0 < n) :
    gaussMax n ^ 2 ≤ ENNReal.ofReal (8 / 3 * Real.log (2 * n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have hK : (0 : ℝ) < 2 * n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.log (2 * n) := Real.log_nonneg (by linarith)
  -- pointwise estimate
  have hpt : ∀ g : Fin n → ℝ, ‖g‖ₑ ^ 2 + ENNReal.ofReal (8 / 3) ≤
      ENNReal.ofReal (8 / 3 * Real.log (2 * n)) +
        ∑ k, ENNReal.ofReal (8 / 3 / (2 * n)) * ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2)) := by
    intro g
    obtain ⟨l, hl⟩ : ∃ l, ‖g‖ = ‖g l‖ := by
      obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨0, Finset.mem_univ _⟩
        fun k => ‖g k‖₊
      exact ⟨l, by rw [Pi.norm_def, hl, coe_nnNorm]⟩
    have h1 : g l ^ 2 + 8 / 3 ≤ 8 / 3 * Real.log (2 * n) +
        8 / 3 / (2 * n) * Real.exp (3 / 8 * g l ^ 2) := by
      have h2 := Real.log_le_sub_one_of_pos
        (show 0 < Real.exp (3 / 8 * g l ^ 2) / (2 * n) by positivity)
      rw [Real.log_div (Real.exp_pos _).ne' hK.ne', Real.log_exp] at h2
      have h3 : 8 / 3 / (2 * (n : ℝ)) * Real.exp (3 / 8 * g l ^ 2) =
          8 / 3 * (Real.exp (3 / 8 * g l ^ 2) / (2 * n)) := by ring
      rw [h3]; linarith
    calc _ = ENNReal.ofReal (g l ^ 2 + 8 / 3) := by
          rw [ofReal_norm_sq, hl, Real.norm_eq_abs, sq_abs, ENNReal.ofReal_add (sq_nonneg _)
            (by norm_num)]
      _ ≤ ENNReal.ofReal (8 / 3 * Real.log (2 * n)) +
          ENNReal.ofReal (8 / 3 / (2 * n)) * ENNReal.ofReal (Real.exp (3 / 8 * g l ^ 2)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          exact ENNReal.ofReal_le_ofReal h1
      _ ≤ _ := by
          gcongr
          exact Finset.single_le_sum (f := fun k => ENNReal.ofReal (8 / 3 / (2 * n)) *
            ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2))) (fun _ _ => zero_le) (Finset.mem_univ l)
  have hint := lintegral_mono (μ := stdG (Fin n)) hpt
  have hmk : ∀ k : Fin n, Measurable fun g : Fin n → ℝ =>
      ENNReal.ofReal (8 / 3 / (2 * n)) * ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2)) := by
    intro k; fun_prop
  have hone : ∀ k : Fin n, ∫⁻ g, ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2)) ∂stdG (Fin n) = 2 := by
    intro k
    have hm : MeasurePreserving (Function.eval k) (stdG (Fin n)) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : Fin n => gaussianReal 0 1) k
    rw [← lintegral_exp_gaussian]
    exact hm.lintegral_comp (f := fun t : ℝ => ENNReal.ofReal (Real.exp (3 / 8 * t ^ 2)))
      (by fun_prop)
  rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_finsetSum _ fun k _ => hmk k, ← gaussMax_sq] at hint
  have hsum : ∑ k : Fin n, ∫⁻ g, ENNReal.ofReal (8 / 3 / (2 * n)) *
      ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2)) ∂stdG (Fin n) = ENNReal.ofReal (8 / 3) := by
    have : ∀ k : Fin n, ∫⁻ g, ENNReal.ofReal (8 / 3 / (2 * n)) *
        ENNReal.ofReal (Real.exp (3 / 8 * g k ^ 2)) ∂stdG (Fin n) =
          ENNReal.ofReal (8 / 3 / (2 * n)) * 2 := by
      intro k; rw [lintegral_const_mul _ (by fun_prop), hone k]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  rw [hsum] at hint
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hint

/-- A lower bound for the Gaussian measure of a unit interval. -/
theorem gaussian_interval_ge {t : ℝ} (ht : 0 ≤ t) :
    ENNReal.ofReal (Real.exp (-t ^ 2) / 7) ≤ gaussianReal 0 1 (Ioc t (t + 1)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  have hvol : (volume (Ioc t (t + 1)) : ℝ≥0∞) = 1 := by rw [Real.volume_Ioc]; simp
  calc _ = ∫⁻ _ in Ioc t (t + 1), ENNReal.ofReal (Real.exp (-t ^ 2) / 7) := by
        rw [setLIntegral_const, hvol, mul_one]
    _ ≤ _ := by
        refine setLIntegral_mono (measurable_gaussianPDF 0 1) fun x hx => ?_
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        have h1 : x ^ 2 ≤ 2 * t ^ 2 + 2 := by nlinarith [hx.1, hx.2, sq_nonneg (t - 1)]
        have h2 : Real.exp (-t ^ 2 - 1) ≤ Real.exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) := by
          refine Real.exp_le_exp.2 ?_
          simp only [NNReal.coe_one, sub_zero, mul_one]; linarith
        have h3 : Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) * Real.exp 1 ≤ 7 := by
          have h4 : Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) ≤ 2.507 := by
            rw [Real.sqrt_le_left (by norm_num)]
            simp only [NNReal.coe_one, mul_one]
            nlinarith [Real.pi_lt_d4]
          calc _ ≤ 2.507 * 2.7182818286 :=
                mul_le_mul h4 Real.exp_one_lt_d9.le (Real.exp_pos _).le (by norm_num)
            _ ≤ 7 := by norm_num
        have h5 : 0 < Real.sqrt (2 * Real.pi * ((1 : NNReal) : ℝ)) := by
          simp only [NNReal.coe_one, mul_one]; positivity
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 h5.le))
        rw [Real.exp_sub, div_le_iff₀ (by norm_num : (0 : ℝ) < 7), ← div_eq_inv_mul, div_div,
          div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        have h6 := Real.exp_pos (-t ^ 2)
        nlinarith

/-- Lower estimate `E max_k g_k² ≥ (log n) / 4`. -/
theorem le_gaussMax_sq {n : ℕ} (hn : 0 < n) :
    ENNReal.ofReal (Real.log n / 4) ≤ gaussMax n ^ 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (Real.log n) 4 with hlog | hlog
  · calc _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 1 ^ 2 := by simp
      _ ≤ _ := by gcongr; exact one_le_gaussMax hn
  -- large `n`
  set t := Real.sqrt (Real.log n / 2) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = Real.log n / 2 := Real.sq_sqrt (by linarith)
  set s := Real.sqrt n with hs
  have hs2 : s ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hn0
  have hs7 : 7 ≤ s := by
    have h1 : (49 : ℝ) ≤ n := by
      have h2 : Real.exp 4 < n := (Real.lt_log_iff_exp_lt hn0).1 hlog
      have h3 : (2.7 : ℝ) ^ 4 ≤ Real.exp 4 := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 4
      norm_num at h3; linarith
    nlinarith
  have hexp : Real.exp (-t ^ 2) = s⁻¹ := by
    rw [ht2, Real.exp_neg, hs, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]; congr 2; ring
  set δ := (gaussianReal 0 1).real (Ioc t (t + 1)) with hδ
  have hδ1 : s⁻¹ / 7 ≤ δ := by
    have := gaussian_interval_ge ht0
    rw [hexp] at this
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 this
  set A : Set (Fin n → ℝ) := univ.pi fun _ => (Ioc t (t + 1))ᶜ with hA
  have hAm : MeasurableSet A := MeasurableSet.univ_pi fun _ => measurableSet_Ioc.compl
  have hAv : (stdG (Fin n)).real A ≤ 1 / 2 := by
    have h1 : (stdG (Fin n)).real A = (1 - δ) ^ n := by
      rw [measureReal_def, hA, stdG, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow, ← measureReal_def,
        probReal_compl_eq_one_sub measurableSet_Ioc]
    have hδ2 : δ ≤ 1 := measureReal_le_one
    rw [h1]
    calc (1 - δ) ^ n ≤ Real.exp (-δ) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-δ)]) n
      _ = Real.exp (-(n * δ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-1) := by
          refine Real.exp_le_exp.2 (neg_le_neg ?_)
          have h2 : (n : ℝ) * (s⁻¹ / 7) = s / 7 := by rw [← hs2]; field_simp
          calc (1 : ℝ) ≤ s / 7 := by linarith
            _ = n * (s⁻¹ / 7) := h2.symm
            _ ≤ n * δ := by gcongr
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
  have hAc : ENNReal.ofReal (1 / 2) ≤ stdG (Fin n) Aᶜ := by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ← measureReal_def,
      probReal_compl_eq_one_sub hAm]
    linarith
  rw [gaussMax_sq]
  calc _ = ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (1 / 2) := by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), ht2]; congr 1; ring
    _ ≤ ENNReal.ofReal (t ^ 2) * stdG (Fin n) Aᶜ := by gcongr
    _ = ∫⁻ _ in Aᶜ, ENNReal.ofReal (t ^ 2) ∂stdG (Fin n) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ g in Aᶜ, ‖g‖ₑ ^ 2 ∂stdG (Fin n) := by
        refine setLIntegral_mono (by fun_prop) fun g hg => ?_
        obtain ⟨k, hk⟩ : ∃ k, g k ∈ Ioc t (t + 1) := by
          by_contra hcon
          push Not at hcon
          exact hg fun k _ => hcon k
        rw [ofReal_norm_sq]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht0 ?_ 2)
        calc t ≤ g k := hk.1.le
          _ ≤ ‖g k‖ := Real.le_norm_self _
          _ ≤ ‖g‖ := norm_le_pi_norm g k
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Two-sided logarithmic estimate**: `(3/8) n / log (2n) ≤ γ₂({e_k^*})² ≤ 4 n / log n`. -/
theorem gBound_gaussCoordFamily_two_sided {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (3 / 8 * (n / Real.log (2 * n))) ≤ gBound (gaussCoordFamily n) ^ 2 ∧
      gBound (gaussCoordFamily n) ^ 2 ≤ ENNReal.ofReal (4 * (n / Real.log n)) := by
  have hn0 : 0 < n := by omega
  have hnr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hl1 : 0 < Real.log n := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2 * n) := Real.log_pos (by linarith)
  have hsq : gBound (gaussCoordFamily n) ^ 2 = n / gaussMax n ^ 2 := by
    have h1 : ((n : ℝ≥0∞) ^ (1 / 2 : ℝ)) ^ 2 = n := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [gBound_gaussCoordFamily hn0, ENNReal.div_eq_inv_mul, mul_pow, h1, ENNReal.div_eq_inv_mul,
      ENNReal.inv_pow]
  rw [hsq]
  constructor
  · calc _ = (n : ℝ≥0∞) / ENNReal.ofReal (8 / 3 * Real.log (2 * n)) := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1; field_simp
      _ ≤ _ := ENNReal.div_le_div_left (gaussMax_sq_le hn0) _
  · calc _ ≤ (n : ℝ≥0∞) / ENNReal.ofReal (Real.log n / 4) :=
          ENNReal.div_le_div_left (le_gaussMax_sq hn0) _
      _ = _ := by
          rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_div_of_pos (by positivity)]
          congr 1; field_simp

end RBoundAndMihlin
