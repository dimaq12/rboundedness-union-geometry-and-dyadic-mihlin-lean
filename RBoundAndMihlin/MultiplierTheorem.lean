import RBoundAndMihlin.PeriodicMultipliers

/-!
# The multiplier theorems in operator form

The norm in `L^p(𝕋; Y)` of a continuous function is attained by testing against `Y*`-valued
trigonometric polynomials; this turns the bilinear estimate into a bound for the operator.
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace RBoundAndMihlin

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
  [NormedSpace ℂ Y] {κ : Type*} [Fintype κ]

theorem continuous_integrable {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The `L^r` norm of a continuous function. -/
theorem eLpNorm_continuous {E : Type*} [NormedAddCommGroup E] {f : UnitAddCircle → E}
    (hf : Continuous f) {r : ℝ} (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) volume = ENNReal.ofReal ((∫ x, ‖f x‖ ^ r) ^ (1 / r)) := by
  have h1 : Continuous fun x => ‖f x‖ ^ r := hf.norm.rpow_const fun _ => Or.inr hr.le
  have h2 : ∀ x, ‖f x‖ₑ ^ r = ENNReal.ofReal (‖f x‖ ^ r) := fun x => by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
  simp only [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal (continuous_integrable h1)
    (Eventually.of_forall fun x => by positivity),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => by positivity) (by positivity)]

/-- The elementary exponential `x ↦ e_n(x) y` as a continuous function. -/
noncomputable def charMap (q : ℤ × StrongDual ℂ Y) : C(UnitAddCircle, StrongDual ℂ Y) :=
  ⟨fun x => ph (q.1 • x) • q.2, (continuous_char q.1).smul continuous_const⟩

/-- Trigonometric polynomials are uniformly dense among the finite sums `∑ φ_i y_i`. -/
theorem smul_mem_closure (φ : C(UnitAddCircle, ℂ)) (y : StrongDual ℂ Y) :
    (⟨fun x => φ x • y, φ.continuous.smul continuous_const⟩ : C(UnitAddCircle, StrongDual ℂ Y)) ∈
      (Submodule.span ℂ (range (charMap (Y := Y)))).topologicalClosure := by
  let Φ : C(UnitAddCircle, ℂ) →ₗ[ℂ] C(UnitAddCircle, StrongDual ℂ Y) :=
    { toFun := fun φ => ⟨fun x => φ x • y, φ.continuous.smul continuous_const⟩
      map_add' := fun a b => by ext1 x; exact add_smul _ _ _
      map_smul' := fun c a => by ext1 x; exact mul_smul _ _ _ }
  have hΦ : Continuous Φ := by
    refine (LinearMap.mkContinuous Φ ‖y‖ fun φ => ?_).continuous
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    change ‖φ x • y‖ ≤ _
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg y)
  have hφ : φ ∈ closure ((Submodule.span ℂ (range (fourier (T := 1))) :
      Submodule ℂ C(UnitAddCircle, ℂ)) : Set C(UnitAddCircle, ℂ)) := by
    have := span_fourier_closure_eq_top (T := (1 : ℝ))
    rw [← Submodule.topologicalClosure_coe, this]; trivial
  have himg : Φ φ ∈ closure (Φ '' (Submodule.span ℂ (range (fourier (T := 1))) :
      Submodule ℂ C(UnitAddCircle, ℂ))) := image_closure_subset_closure_image hΦ ⟨φ, hφ, rfl⟩
  refine closure_mono ?_ himg
  rintro _ ⟨a, ha, rfl⟩
  have hle : Submodule.span ℂ (range (fourier (T := 1))) ≤
      (Submodule.span ℂ (range (charMap (Y := Y)))).comap Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    refine Submodule.subset_span ⟨(n, y), ?_⟩
    ext1 x
    change ph (n • x) • y = fourier n x • y
    rw [fourier_eq_ph]
  exact hle ha

/-- **Norming by trigonometric polynomials.** -/
theorem eLpNorm_le_of_pairing {p q : ℝ} (hpq : p.HolderConjugate q) {F : UnitAddCircle → Y}
    (hF : Continuous F) {C : ℝ≥0∞} (h : ∀ (n : ℕ) (μ : Fin n → ℤ) (w : Fin n → StrongDual ℂ Y),
      ‖∫ x, (trig μ w x) (F x)‖ₑ ≤ C * eLpNorm (trig μ w) (ENNReal.ofReal q) volume) :
    eLpNorm F (ENNReal.ofReal p) volume ≤ C := by
  classical
  by_cases hC : C = ⊤
  · rw [hC]; exact le_top
  have hp := hpq.pos
  have hq := hpq.symm.pos
  set c := C.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  have hQ1 : 1 ≤ ENNReal.ofReal q := by simpa using hpq.symm.lt.le
  -- the real form of the hypothesis on the span of the exponentials
  have hspan : ∀ g ∈ Submodule.span ℂ (range (charMap (Y := Y))),
      ‖∫ x, (g x) (F x)‖ ≤ c * (eLpNorm g (ENNReal.ofReal q) volume).toReal := by
    intro g hg
    obtain ⟨a, ha⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg
    have hgt : (g : UnitAddCircle → StrongDual ℂ Y) =
        trig (fun s : a.support => s.1.1) fun s => a s.1 • s.1.2 := by
      funext x
      rw [← ha, Finsupp.sum, ContinuousMap.sum_apply, trig,
        ← Finset.sum_coe_sort a.support fun s => (a s • charMap s) x]
      refine Finset.sum_congr rfl fun s _ => ?_
      change a s.1 • (ph (s.1.1 • x) • s.1.2) = ph (s.1.1 • x) • (a s.1 • s.1.2)
      exact smul_comm _ _ _
    have e := (Fintype.equivFin a.support).symm
    have h1 := h _ (fun i => (e i).1.1) fun i => a (e i).1 • (e i).1.2
    rw [trig_reindex e (fun s : a.support => s.1.1) fun s => a s.1 • s.1.2, ← hgt] at h1
    have hfin : eLpNorm g (ENNReal.ofReal q) volume ≠ ⊤ := by
      rw [eLpNorm_continuous g.continuous hq]; exact ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top hC hfin) h1
    rwa [ENNReal.toReal_mul, toReal_eNorm] at h2
  obtain ⟨K, hK⟩ : ∃ K, ∀ x, ‖F x‖ ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_range hF).isBounded.exists_norm_le
    exact ⟨K, fun x => hK _ ⟨x, rfl⟩⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  -- extension to the closure
  have hclos : ∀ g ∈ (Submodule.span ℂ (range (charMap (Y := Y)))).topologicalClosure,
      ‖∫ x, (g x) (F x)‖ ≤ c * (eLpNorm g (ENNReal.ofReal q) volume).toReal := by
    intro g hg
    refine le_of_forall_pos_le_add fun ε hε => ?_
    set δ := ε / (c + K + 1) with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨g', hg', hdist⟩ := Metric.mem_closure_iff.1 hg δ hδ0
    have hd : ∀ x, ‖g x - g' x‖ ≤ δ := fun x => by
      rw [← dist_eq_norm]; exact (ContinuousMap.dist_apply_le_dist x).trans hdist.le
    have hci : ∀ u : C(UnitAddCircle, StrongDual ℂ Y), Integrable fun x => (u x) (F x) :=
      fun u => continuous_integrable (u.continuous.clm_apply hF)
    have h1 : ‖∫ x, (g x) (F x)‖ ≤ ‖∫ x, (g' x) (F x)‖ + δ * K := by
      have h2 : ∫ x, (g x) (F x) = (∫ x, (g' x) (F x)) + ∫ x, (g x - g' x) (F x) := by
        have hdiff : Integrable fun x => (g x - g' x) (F x) := continuous_integrable
          ((g.continuous.sub g'.continuous).clm_apply hF)
        rw [← integral_add (hci g') hdiff]
        exact integral_congr_ae (Eventually.of_forall fun x => by simp)
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      refine (norm_integral_le_of_norm_le_const (C := δ * K) (Eventually.of_forall fun x =>
        ((g x - g' x).le_opNorm _).trans
          (mul_le_mul (hd x) (hK x) (norm_nonneg _) hδ0.le))).trans ?_
      simp
    have h3 : (eLpNorm g' (ENNReal.ofReal q) volume).toReal ≤
        (eLpNorm g (ENNReal.ofReal q) volume).toReal + δ := by
      have h4 : eLpNorm g' (ENNReal.ofReal q) volume ≤
          eLpNorm g (ENNReal.ofReal q) volume + ENNReal.ofReal δ := by
        have h5 : (g' : UnitAddCircle → StrongDual ℂ Y) = ⇑g + fun x => g' x - g x := by
          funext x; simp
        rw [h5]
        refine (eLpNorm_add_le hQ1).trans (add_le_add le_rfl ?_)
        have hd' : ∀ x, ‖g' x - g x‖ ≤ δ := fun x => by rw [norm_sub_rev]; exact hd x
        refine (eLpNorm_le_of_ae_bound (C := δ) (f := fun x => g' x - g x)
          (g'.continuous.sub g.continuous).aestronglyMeasurable
          (Eventually.of_forall hd')).trans ?_
        simp
      have hfin : eLpNorm g (ENNReal.ofReal q) volume ≠ ⊤ := by
        rw [eLpNorm_continuous g.continuous hq]; exact ENNReal.ofReal_ne_top
      have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, ENNReal.ofReal_ne_top⟩) h4
      rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hδ0.le] at h6
    have h7 : δ * (c + K) ≤ ε := by
      rw [hδ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    calc _ ≤ c * (eLpNorm g' (ENNReal.ofReal q) volume).toReal + δ * K :=
          h1.trans (add_le_add (hspan g' hg') le_rfl)
      _ ≤ c * ((eLpNorm g (ENNReal.ofReal q) volume).toReal + δ) + δ * K := by gcongr
      _ ≤ _ := by linarith
  -- the main estimate
  set I := ∫ x, ‖F x‖ ^ p with hI
  have hI0 : 0 ≤ I := integral_nonneg fun x => by positivity
  have hp1 : 0 < p - 1 := by linarith [hpq.lt]
  have hρc : Continuous fun x => ‖F x‖ ^ (p - 1) := hF.norm.rpow_const fun _ => Or.inr hp1.le
  have hFp : Continuous fun x => ‖F x‖ ^ p := hF.norm.rpow_const fun _ => Or.inr hp.le
  set A := ∫ x, ‖F x‖ ^ (p - 1) with hA
  have hA0 : 0 ≤ A := integral_nonneg fun x => by positivity
  have main : ∀ ε : ℝ, 0 < ε → I - 2 * ε * A ≤ c * I ^ (1 / q) := by
    intro ε hε
    have hopen : ∀ x, IsOpen {y | ‖F y - F x‖ < ε} := fun x =>
      isOpen_lt (hF.sub continuous_const).norm continuous_const
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x => {y | ‖F y - F x‖ < ε}) hopen
      fun x _ => mem_iUnion.2 ⟨x, by simpa using hε⟩
    have e := (Fintype.equivFin t).symm
    obtain ⟨f, hf1, hf2, hf3, -⟩ := exists_continuous_sum_one_of_isOpen_isCompact
      (s := fun i => {y | ‖F y - F (e i).1‖ < ε}) (fun i => hopen _) isCompact_univ (by
        intro x hx
        obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (ht hx)
        exact mem_iUnion.2 ⟨e.symm ⟨z, hz⟩, by simpa using hxz⟩)
    choose y hy1 hy2 using fun i => exists_dual_vector'' ℂ (F (e i).1)
    have hsum : ∀ x, ∑ i, f i x = 1 := fun x => by
      have := hf2 (mem_univ x); simpa [ContinuousMap.sum_apply] using this
    let φ : Fin (Fintype.card t) → C(UnitAddCircle, ℂ) := fun i =>
      ⟨fun x => ((‖F x‖ ^ (p - 1) * f i x : ℝ) : ℂ),
        Complex.continuous_ofReal.comp (hρc.mul (f i).continuous)⟩
    let g : C(UnitAddCircle, StrongDual ℂ Y) := ∑ i,
      ⟨fun x => φ i x • y i, (φ i).continuous.smul continuous_const⟩
    have hgx : ∀ x, g x = ∑ i, ((‖F x‖ ^ (p - 1) * f i x : ℝ) : ℂ) • y i := fun x => by
      simp only [g, ContinuousMap.sum_apply]; rfl
    have hgcl : g ∈ (Submodule.span ℂ (range (charMap (Y := Y)))).topologicalClosure :=
      Submodule.sum_mem _ fun i _ => smul_mem_closure (φ i) (y i)
    have hρ0 : ∀ x, 0 ≤ ‖F x‖ ^ (p - 1) := fun x => by positivity
    have hgn : ∀ x, ‖g x‖ ≤ ‖F x‖ ^ (p - 1) := by
      intro x
      rw [hgx]
      calc _ ≤ ∑ i, ‖F x‖ ^ (p - 1) * f i x := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            have h0 : 0 ≤ ‖F x‖ ^ (p - 1) * f i x := mul_nonneg (hρ0 x) (hf3 i x).1
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h0]
            exact mul_le_of_le_one_right h0 (hy1 i)
        _ = _ := by rw [← Finset.mul_sum, hsum, mul_one]
    have hre : ∀ x, ‖F x‖ ^ p - 2 * ε * ‖F x‖ ^ (p - 1) ≤ ((g x) (F x)).re := by
      intro x
      have hterm : ∀ i, f i x * (‖F x‖ - 2 * ε) ≤ f i x * ((y i) (F x)).re := by
        intro i
        by_cases hfi : f i x = 0
        · simp [hfi]
        refine mul_le_mul_of_nonneg_left ?_ (hf3 i x).1
        have hx : ‖F x - F (e i).1‖ < ε := hf1 i (subset_tsupport _ hfi)
        have h1 : (y i) (F x) = (‖F (e i).1‖ : ℂ) + (y i) (F x - F (e i).1) := by
          rw [map_sub, hy2]; simp
        have h2 : -‖F x - F (e i).1‖ ≤ ((y i) (F x - F (e i).1)).re := by
          have h3 := (Complex.abs_re_le_norm ((y i) (F x - F (e i).1))).trans
            (((y i).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hy1 i)))
          exact (abs_le.1 h3).1
        have h4 : ‖F x‖ ≤ ‖F (e i).1‖ + ‖F x - F (e i).1‖ := by
          have := norm_add_le (F (e i).1) (F x - F (e i).1); simpa using this
        rw [h1, Complex.add_re, Complex.ofReal_re]; linarith
      have hval : ((g x) (F x)).re = ‖F x‖ ^ (p - 1) * ∑ i, f i x * ((y i) (F x)).re := by
        rw [hgx, _root_.sum_apply, Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [_root_.smul_apply, smul_eq_mul, Complex.re_ofReal_mul]; ring
      have hpow : ‖F x‖ ^ p = ‖F x‖ ^ (p - 1) * ‖F x‖ := by
        rcases (norm_nonneg (F x)).eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow hp.ne', mul_zero]
        · rw [← Real.rpow_add_one h0.ne']; congr 1; ring
      rw [hval, hpow]
      calc _ = ‖F x‖ ^ (p - 1) * ∑ i, f i x * (‖F x‖ - 2 * ε) := by
            rw [← Finset.sum_mul, hsum]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (hρ0 x)
    have hgi : Integrable fun x => (g x) (F x) := continuous_integrable (g.continuous.clm_apply hF)
    have hlow : I - 2 * ε * A ≤ ‖∫ x, (g x) (F x)‖ := by
      calc _ = ∫ x, (‖F x‖ ^ p - 2 * ε * ‖F x‖ ^ (p - 1)) := by
            rw [integral_sub (continuous_integrable hFp)
              ((continuous_integrable hρc).const_mul _), integral_const_mul]
        _ ≤ ∫ x, ((g x) (F x)).re := integral_mono ((continuous_integrable hFp).sub
            ((continuous_integrable hρc).const_mul _)) hgi.re hre
        _ = (∫ x, (g x) (F x)).re := integral_re hgi
        _ ≤ _ := Complex.re_le_norm _
    have hup : (eLpNorm g (ENNReal.ofReal q) volume).toReal ≤ I ^ (1 / q) := by
      rw [eLpNorm_continuous g.continuous hq, ENNReal.toReal_ofReal (by positivity)]
      refine Real.rpow_le_rpow (integral_nonneg fun x => by positivity) ?_ (by positivity)
      refine integral_mono (continuous_integrable
        (g.continuous.norm.rpow_const fun _ => Or.inr hq.le)) (continuous_integrable hFp) fun x => ?_
      calc ‖g x‖ ^ q ≤ (‖F x‖ ^ (p - 1)) ^ q :=
            Real.rpow_le_rpow (norm_nonneg _) (hgn x) hq.le
        _ = ‖F x‖ ^ p := by
            rw [← Real.rpow_mul (norm_nonneg _), hpq.sub_one_mul_conj]
    exact hlow.trans ((hclos g hgcl).trans (mul_le_mul_of_nonneg_left hup hc0))
  have hfinal : I ≤ c * I ^ (1 / q) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := main (η / (2 * (A + 1))) (by positivity)
    have h2 : 2 * (η / (2 * (A + 1))) * A ≤ η := by
      rw [show 2 * (η / (2 * (A + 1))) * A = η * A / (A + 1) by field_simp,
        div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  rw [eLpNorm_continuous hF hp, ← ENNReal.ofReal_toReal hC]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases hI0.eq_or_lt with h0 | h0
  · rw [← hI, ← h0, Real.zero_rpow (by positivity)]; exact hc0
  · have h1 : I ^ (1 / p) * I ^ (1 / q) = I := by
      rw [← Real.rpow_add h0, one_div, one_div, hpq.inv_add_inv_eq_one, Real.rpow_one]
    have h2 : 0 < I ^ (1 / q) := Real.rpow_pos_of_pos h0 _
    refine le_of_mul_le_mul_right ?_ h2
    rw [← hI, h1]; exact hfinal

/-- **Operator-valued Marcinkiewicz theorem on the circle.** Let `1 < p < ∞`. If on every signed
dyadic block the multiplier is `S` times a convex average of step functions with values in a
family of random bound `M`, then
`‖T_m f‖_p ≤ (22.2 S h B B' M + ‖m₀‖) ‖f‖_p` for all trigonometric polynomials `f`. -/
theorem marcinkiewicz {p q : ℝ} (hpq : p.HolderConjugate q) {h B B' M : ℝ≥0∞}
    (hXY : SignBound (ENNReal.ofReal p) X h ∨ SignBound (ENNReal.ofReal p) Y h)
    (hB : HaarBound (ENNReal.ofReal p) X B)
    (hB' : HaarBound (ENNReal.ofReal q) (StrongDual ℂ Y) B') {𝒯 : Set (X →L[ℂ] Y)}
    (h𝒯 : RBoundBy (ENNReal.ofReal p) (ENNReal.ofReal p) 𝒯 M) {S : ℝ} (hS : 0 ≤ S)
    {m : ℤ → X →L[ℂ] Y} (hm : BlockStep 𝒯 S m) (hm' : BlockStep 𝒯 S fun k => m (-k))
    (ν : κ → ℤ) (v : κ → X) :
    eLpNorm (trig ν fun a => m (ν a) (v a)) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (22.2 * S) * (h * B * B' * M) + ‖m 0‖ₑ) *
        eLpNorm (trig ν v) (ENNReal.ofReal p) volume := by
  refine eLpNorm_le_of_pairing hpq (continuous_trig _ _) fun n μ w => ?_
  rw [mul_assoc]
  exact marcinkiewicz_bilinear hpq hXY hB hB' h𝒯 hS hm hm' ν v μ w

/-- **Operator-valued Mihlin theorem on the circle**, with `S = 1 + log 2`. -/
theorem mihlin {p q : ℝ} (hpq : p.HolderConjugate q) {h B B' M : ℝ≥0∞}
    (hXY : SignBound (ENNReal.ofReal p) X h ∨ SignBound (ENNReal.ofReal p) Y h)
    (hB : HaarBound (ENNReal.ofReal p) X B)
    (hB' : HaarBound (ENNReal.ofReal q) (StrongDual ℂ Y) B') {m : ℤ → X →L[ℂ] Y}
    (hm : RBoundBy (ENNReal.ofReal p) (ENNReal.ofReal p)
      {R | ∃ k : ℤ, 0 < k ∧ (R = m k ∨ R = m (-k) ∨ R = (k : ℝ) • (m (k + 1) - m k) ∨
        R = (k : ℝ) • (m (-(k + 1)) - m (-k)))} M) (ν : κ → ℤ) (v : κ → X) :
    eLpNorm (trig ν fun a => m (ν a) (v a)) (ENNReal.ofReal p) volume ≤
      (ENNReal.ofReal (22.2 * (1 + Real.log 2)) * (h * B * B' * M) + ‖m 0‖ₑ) *
        eLpNorm (trig ν v) (ENNReal.ofReal p) volume := by
  refine marcinkiewicz hpq hXY hB hB' hm
    (add_nonneg zero_le_one (Real.log_nonneg (by norm_num))) ?_ ?_ ν v
  · exact blockStep_of_mihlin (fun k hk => ⟨k, hk, Or.inl rfl⟩)
      fun k hk => ⟨k, hk, Or.inr (Or.inr (Or.inl rfl))⟩
  · exact blockStep_of_mihlin (m := fun k => m (-k)) (fun k hk => ⟨k, hk, Or.inr (Or.inl rfl)⟩)
      fun k hk => ⟨k, hk, Or.inr (Or.inr (Or.inr rfl))⟩

end RBoundAndMihlin
